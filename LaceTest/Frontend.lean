module

import Lace
meta import Lace

/-! # Connecting a frontend to Lace

A model checker for a small language, to show what a frontend writes when Lace does the search:

- a function from models to a `System`, which Lace searches,
- a function from the `Result` of the search to an answer of the frontend's own,
- if the language has a formal semantics, a proof that the answer is right about the model.

docs/integration-guide.md has the setup and general advice. -/

open Lace

namespace Frontend

/-! ### The language

A model has guarded commands and invariants. Nothing in this part depends on Lace. -/

/-- A guarded command. It gives the next state, `none` where it is not enabled, or an error. -/
structure Action (σ : Type) where
  name : String
  run : σ → Except String (Option σ)

/-- What a user of the language writes. Lace never sees it. -/
structure Model (σ : Type) where
  init : List σ
  actions : List (Action σ)
  invariants : List (String × (σ → Bool))

/-! ### From a model to a `System`

A `System σ κ ν` has a list of initial states and a function `expand`, which gives the successors of
a state and lists what is wrong with it. A `Model` is already close to that, since its actions are
Lean functions. In a frontend whose models are syntax trees, `expand` calls the evaluator.

The types are up to the frontend: `σ` for states, `κ` for the labels of steps, here the names of the
actions, and `ν` for what can be wrong, here a `Problem`. The successors are a `List` by default. In
`System σ κ ν ρ` they are a `ρ`, any type with an `Enumerable` instance, such as `Array (κ × σ)`.

Lace reports what is in the list of violations, and nothing else. It accepts a state without
successors, so a deadlock is in the list only because `toSystem` puts it there. An evaluation error
has to be in the list too. Otherwise a model that cannot be evaluated would look correct. -/

/-- What can be wrong with a state. -/
inductive Problem where
  | invariant (name : String)
  | error (message : String)
  | deadlock

instance : ToString Problem where
  toString
    | .invariant x => s!"{x} is false"
    | .error e => e
    | .deadlock => "deadlock"

/-- The enabled actions with their next states, or the first error. -/
def Model.next (m : Model σ) (s : σ) : Except String (List (String × σ)) :=
  m.actions.filterMapM fun a => return (← a.run s).map (a.name, ·)

def Model.toSystem (m : Model σ) : System σ String Problem where
  initStates := m.init
  expand s :=
    let broken := m.invariants.filterMap fun (x, p) => if p s then none else some (.invariant x)
    match m.next s with
    | .error e => { succs := [], violations := broken ++ [.error e] }
    | .ok succs => { succs, violations := broken ++ if succs.isEmpty then [.deadlock] else [] }

/-! ### What the results mean for the model

Lace proves its results about the `System`. This part says what a *model* means, and carries the
results over to it with two theorems:

- `has_problem`: a violation that the search finds is real. This takes a proof that the steps and
  violations of the `System` are steps and problems of the model.
- `no_problem`: a search that finds nothing has missed nothing. This takes the converse, but only for
  states without violations. That is why `toSystem` can drop the successors of a state with an error,
  but not the error itself.

A frontend without a formal semantics leaves this part out. Its answers are then only about what the
evaluator computes. -/

def Model.Step (m : Model σ) (s t : σ) : Prop :=
  ∃ a ∈ m.actions, a.run s = .ok (some t)

inductive Model.Reachable (m : Model σ) : σ → Prop
  | init : s ∈ m.init → m.Reachable s
  | step : m.Reachable s → m.Step s t → m.Reachable t

/-- The state `s` has the problem. -/
def Model.Has (m : Model σ) (s : σ) : Problem → Prop
  | .invariant x => ∃ p, (x, p) ∈ m.invariants ∧ p s = false
  | .error e => ∃ a ∈ m.actions, a.run s = .error e
  | .deadlock => ∀ t, ¬ m.Step s t

theorem Model.next_spec (m : Model σ) (s : σ) :
    match m.next s with
    | .ok succs => (∀ x t, (x, t) ∈ succs → m.Step s t) ∧ ∀ a ∈ m.actions,
        (∀ e, a.run s ≠ .error e) ∧ ∀ t, a.run s = .ok (some t) → (a.name, t) ∈ succs
    | .error e => ∃ a ∈ m.actions, a.run s = .error e := by
  unfold next Step
  induction m.actions with
  | nil => simp [pure, Except.pure]
  | cons a as ih =>
    simp only [List.filterMapM_cons, bind, Except.bind, pure, Except.pure] at *
    rcases h : a.run s with e | _ | t <;> simp only [Option.map] <;> grind

theorem Model.reachable_of_toSystem {m : Model σ} (h : m.toSystem.reachable s) : m.Reachable s := by
  induction h with
  | init s hs => exact .init hs
  | step s t _ hst ih =>
    have := m.next_spec s
    simp only [toSystem] at hst
    grind [Model.Reachable]

/-- A violation that the search finds is a problem of the model. -/
theorem Model.has_problem {m : Model σ} {t : Trace σ String} {v : Problem}
    (ht : t.isValid m.toSystem) (hv : v ∈ (m.toSystem.expand t.lastState).violations) :
    m.Reachable t.lastState ∧ m.Has t.lastState v := by
  refine ⟨reachable_of_toSystem ht.reachable, ?_⟩
  have := m.next_spec t.lastState
  simp only [toSystem] at hv
  cases v <;> grind [Has, Step]

/-- If no state of the `System` has a violation, no state of the model has a problem. -/
theorem Model.no_problem {m : Model σ}
    (ok : ∀ s, m.toSystem.reachable s → (m.toSystem.expand s).violations = [])
    (h : m.Reachable s) : ∀ v, ¬ m.Has s v := by
  have step (s) (hs : m.toSystem.reachable s) :
      (∀ t, m.Step s t → m.toSystem.reachable t) ∧ ∀ v, ¬ m.Has s v := by
    have spec := m.next_spec s
    have ok := ok s hs
    rcases h : m.next s with e | succs <;> simp [toSystem, h] at spec ok
    refine ⟨fun t ⟨a, ha, hr⟩ => .step (l := a.name) _ _ hs ?_, fun v => ?_⟩
    · simpa [toSystem, h] using (spec.2 a ha).2 t hr
    · rcases succs with _ | ⟨⟨x, t⟩, _⟩ <;> cases v <;> grind [Has]
  suffices m.toSystem.reachable s from (step s this).2
  induction h with
  | init hs => exact .init _ hs
  | step _ hst ih => exact (step _ ih).1 _ hst

/-! ### From a result to an answer

`findReachableThen` calls its last argument with the result of the search and a proof of
`ResultSound`, which is `sound` below. Its other arguments are

- `σₕ`, the type of the fingerprints by which the search tells states apart, here the states
  themselves,
- `ShardOf`, the type of map in which a parallel search keeps what it has seen;
  docs/performance-hints.md says how to choose it,
- `monitor`, which shows the progress and can stop the search, or `{}` to do neither,
- the `System`,
- `none` for the sequential search, or `some { numSubTasks := n }` for `n` workers.

The result is one of these:

- `.normal`: nothing is left to explore, and no violation was found. `sound` proves that there is
  none, provided that no two reachable states have the same fingerprint. For the states themselves
  `.of_injectiveOn fun _ _ _ _ h => h` proves this; if the search used a hash by mistake, it would
  not compile.
- `.foundViolation`: the last state of the trace has the violation. Under the same condition,
  `sound` also proves that no shorter trace leads to one.
- `.cancelled`: the monitor stopped the search. This says nothing about the model, so the user must
  not see it as the absence of problems.
- `.reachedDepthBound`: only a search with a `maxDepth` in its `opts` returns this. -/

/-- The answer for a model, with its proof. -/
inductive Verdict (m : Model σ) where
  | safe (proof : ∀ s, m.Reachable s → ∀ v, ¬ m.Has s v)
  | violated (v : Problem) (trace : Trace σ String)
      (proof : m.Reachable trace.lastState ∧ m.Has trace.lastState v)
  | cancelled

/-- The fingerprint of a state is the state itself. -/
instance : StateView σ σ := ⟨id⟩

def Model.check [BEq σ] [LawfulBEq σ] [Hashable σ] [LawfulHashable σ] (m : Model σ)
    (cfg : Option ParallelConfig) (monitor : Monitor String IO (ReportSound σ m.toSystem) := {}) :
    IO (Verdict m) :=
  findReachableThen (σₕ := σ) (ShardOf := HAMTMapShard σ) (monitor := monitor)
    m.toSystem cfg fun
    | .normal _, sound =>
      return .safe fun _ => m.no_problem (sound.violations_eq_nil (.of_injectiveOn fun _ _ _ _ h => h))
    | .foundViolation _ v trace, sound => return .violated v trace (m.has_problem sound.1 sound.2.1)
    | .cancelled, _ | .reachedDepthBound .., _ => return .cancelled

/-! A trace is the initial state with the steps around it, the last one outermost. The number that
`showTrace` skips is the position of the state in `initStates` or `succs`. With it a frontend can
find the step again, for example to show the arguments of an action, which the label leaves out. -/

/-- The initial state, and then a line for each step. -/
def showTrace [Repr σ] : Trace σ String → String
  | .init _ s => s!"{repr s}"
  | .step pre _ action s => s!"{showTrace pre}\n{action}: {repr s}"

def Verdict.report [Repr σ] {m : Model σ} : Verdict m → String
  | .safe _ => "no problem"
  | .violated v trace _ => s!"{v}\n{showTrace trace}"
  | .cancelled => "cancelled"

/-! The search calls `onProgress` after each layer, that is, after all states at the same depth, and
once more at the end. An answer with statistics can keep the last values in an `IO.Ref`. The monitor
below does not use the proofs that come with the reports, so it leaves `Sound` open.

The sequential search polls `shouldStop` at most once a minute. The parallel search polls it between
layers, at most once a second. If a request to stop arrives in the same step as a violation, the
result is still `.foundViolation`. -/

/-- Shows the progress on stderr, and stops the search once `token` is set. -/
@[instance_reducible]
def monitor {Sound} (token : IO.CancelToken) : Monitor String IO Sound where
  onProgress stats _ := IO.eprintln s!"depth {stats.depth}: {stats.distinctStates} states"
  shouldStop := token.isSet

/-! ### Tests -/

/-- A state with one variable. A bare `Nat` would do, but its hash is a poor one, which can make a
search slow: see docs/about-fingerprint.md. -/
structure State where
  x : Nat
deriving DecidableEq, Hashable, Repr

/-- Count to 2, and then do `last`. The states up to `max` satisfy the invariant. -/
def counter (last : Except String (Option State)) (max : Nat := 2) : Model State where
  init := [⟨0⟩]
  actions := [⟨"next", fun s => if s.x < 2 then .ok (some ⟨s.x + 1⟩) else last⟩]
  invariants := [("small", (·.x ≤ max))]

/-- The sequential search, and the parallel one with two workers from the first round on. -/
def configs : List (Option ParallelConfig) :=
  [none, some { numSubTasks := 2, thresholdToParallel := 1 }]

#eval show IO Unit from do
  for cfg in configs do
    for (model, expected) in [
        (counter (.ok (some ⟨0⟩)), "no problem"),
        (counter (.ok none), "deadlock\n{ x := 0 }\nnext: { x := 1 }\nnext: { x := 2 }"),
        (counter (.error "overflow"), "overflow\n{ x := 0 }\nnext: { x := 1 }\nnext: { x := 2 }"),
        (counter (.ok (some ⟨0⟩)) (max := 0), "small is false\n{ x := 0 }\nnext: { x := 1 }")] do
      let report := (← model.check cfg).report
      unless report == expected do
        throw (IO.userError s!"{repr cfg}: expected\n{expected}\nbut got\n{report}")

-- The progress goes to stderr, which `#eval` turns into a message.
#guard_msgs (drop info) in
#eval show IO Unit from do
  let token ← IO.CancelToken.new
  token.set
  for cfg in configs do
    -- With this clock, the search polls the token after its first step.
    let monitor := { monitor token with now := pure 60000 }
    unless (← (counter (.ok (some ⟨0⟩))).check cfg monitor) matches .cancelled do
      throw (IO.userError s!"{repr cfg}: the token did not stop the search")

end Frontend
