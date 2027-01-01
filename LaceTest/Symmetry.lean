module

public import LaceTest.ViewCongruent

public section

/-! # Symmetric processes

If the names of the processes do not matter, a search needs only one of the states that differ in
them. A frontend can give these states the same view, and then has to prove `System.ViewWithin`.
This file does so for two processes that compete for a lock:

- `State.swap` renames the processes in a state.
- `State.step_swap` and `exclusive_swap` prove that the steps and the property do not depend on the names.
- `State.sorted`, the view, renames the processes so that their phases are in order.
- `symmetric` proves the condition. Of the view, it needs only that it is a renaming.

No proof goes through the states one by one, so a frontend can do the same for a large system. The
last section shows what a search misses if the property names a process. -/

open Lace ModelCheckNormalResult ViewCongruent

namespace Symmetry

/-! ### The system -/

inductive Phase where
  | idle | waiting | critical
deriving DecidableEq, Hashable, Repr

instance [Hashable α] : Hashable (Vector α n) where
  hash v := hash v.toArray

@[ext]
structure State where
  /-- What each process is doing. -/
  phase : Vector Phase 2
  /-- The process that has the lock. -/
  owner : Option (Fin 2)
deriving DecidableEq, Hashable, Repr

/-- The next step of process `i`, if it can take one. A process asks for the lock, takes it, enters
the critical section, and gives the lock back when it leaves. With `steal`, it takes the lock even if
the other process has it. -/
def State.step (steal : Bool) (s : State) (i : Fin 2) : Option State :=
  match s.phase[i] with
  | .idle => some { s with phase := s.phase.set i .waiting }
  | .waiting =>
    if s.owner = some i then some { s with phase := s.phase.set i .critical }
    else if s.owner = none ∨ steal then some { s with owner := some i }
    else none
  | .critical => some { phase := s.phase.set i .idle, owner := none }

/-- A label says which process moves, and `check` finds the violations. -/
def sys (steal : Bool) (check : State → List String) : System State (Fin 2) String where
  initStates := [⟨.replicate 2 .idle, none⟩]
  expand s := {
    succs := (List.finRange 2).filterMap fun i => (s.step steal i).map (i, ·)
    violations := check s }

def exclusive (s : State) : List String :=
  if ∀ i : Fin 2, s.phase[i] = .critical then ["both processes are in the critical section"] else []

/-! ### Renaming the processes -/

def other : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

theorem other_other : ∀ i, other (other i) = i := by decide

theorem other_inj : ∀ {i j}, other i = other j ↔ i = j := by decide

/-- Swap the names of the two processes. This moves what is stored for each of them, and it also
changes the name in `owner`. -/
def State.swap (s : State) : State where
  phase := .ofFn fun i => s.phase[other i]
  owner := s.owner.map other

/-- There are two renamings: `true` swaps the names, and `false` keeps them. -/
def State.act (g : Bool) (s : State) : State := if g then s.swap else s

theorem State.swap_swap (s : State) : s.swap.swap = s := by
  rcases s with ⟨p, _ | i⟩ <;> simp [swap, other_other]

/-! Everything that a step reads or writes for `i` is there for `other i` in the renamed state, -/

theorem State.phase_swap (s : State) (i : Fin 2) : s.swap.phase[other i] = s.phase[i] := by
  simp [swap, other_other]

theorem State.set_swap (s : State) (i : Fin 2) (p : Phase) :
    s.swap.phase.set (other i) p = .ofFn fun j => (s.phase.set i p)[other j] := by
  have := @other_inj ; have := other_other
  ext j ; grind [swap]

theorem State.owner_swap (s : State) (i : Fin 2) :
    s.swap.owner = some (other i) ↔ s.owner = some i := by
  simp [swap, other_inj]

theorem State.owner_swap_none (s : State) : s.swap.owner = none ↔ s.owner = none := by
  simp [swap]

/-! so what `i` does in a state, `other i` does in the renamed state. -/

theorem State.step_swap (steal : Bool) (s : State) (i : Fin 2) :
    s.swap.step steal (other i) = (s.step steal i).map swap := by
  simp only [step, phase_swap, set_swap, owner_swap, owner_swap_none]
  cases s.phase[i] <;> dsimp only <;> (repeat' split) <;> rfl

theorem exclusive_swap (s : State) (h : exclusive s.swap = []) : exclusive s = [] := by
  have (i : Fin 2) : s.swap.phase[i] = s.phase[other i] := by simp [State.swap]
  grind [exclusive, other_other]

/-! ### The view -/

/-- The state renamed so that the phases are in order. -/
def State.sorted (s : State) : State := s.act (s.phase[1].ctorIdx < s.phase[0].ctorIdx)

theorem State.act_act (s : State) (a b : Bool) : (s.act a).act b = s.act (a ^^ b) := by
  cases a <;> cases b <;> simp [act, swap_swap]

theorem State.exists_act {s t : State} (h : s.sorted = t.sorted) : ∃ g, t = s.act g := by
  simp only [sorted, act, Bool.exists_bool] at h ⊢
  grind [swap_swap]

instance : StateView State State := ⟨State.sorted⟩

/-! ### The search -/

/-- The condition of `ResultSound`, for every property that does not depend on the names. -/
theorem symmetric (steal : Bool) {check : State → List String}
    (h_check : ∀ s, check s.swap = [] → check s = []) :
    (sys steal check).ViewWithin State fun s t => ∃ g, t = s.act g where
  of_view _ _ := State.exists_act
  trans := by
    rintro s _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, s.act_act a b⟩
  viol := by
    rintro s _ _ _ ⟨_ | _, rfl⟩ h
    · exact h
    · exact h_check s h
  step := by
    rintro s _ _ _ ⟨_ | _, rfl⟩ i t h
    · exact ⟨i, t, h, false, rfl⟩
    · exact ⟨other i, t.swap, by simp_all [sys, State.act, State.step_swap], true, rfl⟩

/-- Each process can take the lock while the other one is idle. -/
theorem reachable_owner (check : State → List String) (i : Fin 2) :
    (sys false check).reachable ⟨(Vector.replicate 2 .idle).set i .waiting, some i⟩ := by
  have h0 : (sys false check).reachable ⟨.replicate 2 .idle, none⟩ := .init _ (by simp [sys])
  have h1 : (sys false check).reachable ⟨(Vector.replicate 2 .idle).set i .waiting, none⟩ :=
    .step (l := i) _ _ h0 (by simp [sys, State.step])
  exact .step (l := i) _ _ h1 (by simp [sys, State.step])

-- `State.sorted` does not look at who has the lock. So if both processes wait, the two states that
-- differ only in that are symmetric, but have different views. The states before them have the same
-- view, so the stronger `System.ViewCongruent` does not hold.
example : ¬ (sys false exclusive).ViewCongruent State := by
  intro h
  obtain ⟨_, _, hv, heq⟩ := h.step (reachable_owner _ 0) (reachable_owner _ 1) (by decide)
    (l := 1) (v := ⟨.replicate 2 .waiting, some 0⟩) (by decide)
  have h : ∀ x ∈ ((sys false exclusive).expand ⟨(Vector.replicate 2 .idle).set 1 .waiting, some 1⟩).succs,
      State.sorted ⟨.replicate 2 .waiting, some 0⟩ ≠ x.2.sorted := by decide
  exact h _ hv heq

/-- The view that merges no states. -/
@[instance_reducible]
def plain : StateFingerprint State State :=
  { (inferInstance : StateFingerprint State State) with view := id }

theorem plain_congruent (sys : System State κ ν) : sys.ViewCongruent (fp := plain) State :=
  .of_injectiveOn (fp := plain) fun _ _ _ _ h => h

#eval do
  for cfg in configs do
    let .inl ⟨12, _⟩ ← search (fp := plain) (sys false exclusive) (plain_congruent _) cfg
      | throw (IO.userError s!"{repr cfg}: expected no violation and 12 states")
    -- The search keeps 8 of the 12 reachable states, and proves that none of the 12 has a violation.
    let .inl ⟨8, _⟩ ← search (sys false exclusive) (symmetric false exclusive_swap) cfg
      | throw (IO.userError s!"{repr cfg}: expected no violation and 8 states")
    -- With `steal`, three steps of each process lead to a violation. The search proves that no trace
    -- to a violation is shorter.
    let .inr ⟨t, _⟩ ← search (sys true exclusive) (symmetric true exclusive_swap) cfg
      | throw (IO.userError s!"{repr cfg}: expected a violation")
    unless t.length == 6 do
      throw (IO.userError s!"{repr cfg}: expected a trace with 6 steps, but got {repr t}")

/-! ### A property that names a process -/

/-- Only process 0 enters the critical section. -/
def onlyZero (s : State) : List String :=
  if s.phase[(1 : Fin 2)] = .critical then ["process 1 is in the critical section"] else []

/-- Each process can enter the critical section while the other one is idle. -/
theorem reachable_critical (i : Fin 2) :
    (sys false onlyZero).reachable ⟨(Vector.replicate 2 .idle).set i .critical, some i⟩ :=
  .step (l := i) _ _ (reachable_owner _ i) (by simp [sys, State.step])

-- A violation can go away with renaming, so `symmetric` does not apply,
example : ¬ ∀ s, onlyZero s.swap = [] → onlyZero s = [] :=
  fun h => absurd (h ⟨#v[.idle, .critical], some 1⟩ (by decide)) (by decide)

-- and `System.ViewWithin` does not hold for any `R`.
example : ¬ (sys false onlyZero).ViewWithin State R := fun h =>
  have h_rel := h.of_view (reachable_critical 1) (reachable_critical 0) (by decide)
  absurd (h.viol (reachable_critical 1) (reachable_critical 0) h_rel (by decide)) (by decide)

-- So a search can miss a violation. Whether it does depends on which of two symmetric states it finds
-- first, and the sequential search misses all. With the plain view, it finds one after three steps.
#eval do
  let result ← findReachableThen (m := IO) (σₕ := State) (ShardOf := HAMTMapShard State)
    (monitor := {}) (opts := {}) (sys false onlyZero) none fun result _ => pure result
  unless result matches .normal { distinctStates := 8, .. } do
    throw (IO.userError s!"expected a normal result, but got {repr result}")
  let .inr ⟨t, _⟩ ← search (fp := plain) (sys false onlyZero) (plain_congruent _) none
    | throw (IO.userError "expected a violation")
  unless t.length == 3 do
    throw (IO.userError s!"expected a trace with 3 steps, but got {repr t}")

/-! ### The axioms -/

/-- info: 'Symmetry.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms symmetric

end Symmetry
