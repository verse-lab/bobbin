module

public import Lace
public meta import Lace
public import LaceTest.ModelCheckNormalResult
public meta import LaceTest.ModelCheckNormalResult

public meta section

/-! What a search guarantees if its view satisfies `System.ViewWithin`. A normal result rules out
all violations, and no trace to a violation is shorter than the reported one. The callback of the
search can return both proofs. An injective view satisfies the condition, and so does one that merges
symmetric states. If a view does not, a collision can hide a shorter trace. -/

open Lace ModelCheckNormalResult

namespace ViewCongruent

/-- Search `sys`, and return the number of states it kept with the proof that `sys` has no violation,
or a trace to a violation with the proof that no other is shorter. -/
def search [BEq κ] [Hashable κ] [fp : StateFingerprint σ σₕ] (sys : System σ κ ν)
    (h : sys.ViewWithin σₕ R) (cfg : Option ParallelConfig) :
    IO ({ _n : Nat // ∀ s, sys.reachable s → (sys.expand s).violations = [] } ⊕
      { t : Trace σ κ // ∀ t' : Trace σ κ, t'.isValid sys →
        (sys.expand t'.lastState).violations ≠ [] → t.length ≤ t'.length }) :=
  findReachableThen (ShardOf := HAMTMapShard σₕ) (monitor := {}) (opts := {}) sys cfg fun
    | .normal stats, sound => return .inl ⟨stats.distinctStates, sound.violations_eq_nil h⟩
    | .foundViolation _ _ t, sound => return .inr ⟨t, sound.2.2.1 h⟩
    | .cancelled, _ | .reachedDepthBound .., _ => throw (IO.userError "the search did not finish")

/-! ### Traces of different lengths -/

namespace Lengths

/-- The executions `0 → 1 → 2 → 3` and `4 → 5`. Both end with a violation. -/
def sys : System Exact.Count Unit String where
  initStates := [⟨0⟩, ⟨4⟩]
  expand s := if s.val = 3 ∨ s.val = 5 then ⟨[], ["end"]⟩ else ⟨[((), ⟨s.val + 1⟩)], []⟩

#eval do
  for cfg in configs do
    let result ← search (fp := Exact.fingerprint) sys (.of_injectiveOn fun _ _ _ _ h => h) cfg
    unless result matches .inr ⟨.step (.init 1 ⟨4⟩) 0 () ⟨5⟩, _⟩ do
      throw (IO.userError s!"{repr cfg}: expected the trace from 4 to 5")

/-- With this view, `4` collides with `0`, and `5` with `1`. -/
@[instance_reducible]
def collision : StateFingerprint Exact.Count Exact.Count :=
  { Exact.fingerprint with view s := ⟨s.val % 4⟩ }

theorem reachable_1 : sys.reachable ⟨1⟩ :=
  .step (sys := sys) (l := ()) ⟨0⟩ ⟨1⟩ (.init _ (by simp [sys])) (by simp [sys])

theorem reachable_5 : sys.reachable ⟨5⟩ :=
  .step (sys := sys) (l := ()) ⟨4⟩ ⟨5⟩ (.init _ (by simp [sys])) (by simp [sys])

-- So the premise of the guarantee fails,
example : ¬ sys.ViewWithin (fp := collision) Exact.Count R := by
  rintro ⟨of_view, -, viol, -⟩
  simpa [sys] using viol reachable_5 reachable_1 (of_view reachable_5 reachable_1 rfl)

-- and so does its conclusion: the search drops `4`, and finds only the longer trace.
#eval do
  for cfg in configs do
    let result ← findReachableThen (m := IO) (fp := collision) (ShardOf := HAMTMapShard Exact.Count)
      (monitor := {}) (opts := {}) sys cfg fun result _ => pure result
    unless result matches .foundViolation ⟨3⟩ _
        (.step (.step (.step (.init 0 ⟨0⟩) 0 () ⟨1⟩) 0 () ⟨2⟩) 0 () ⟨3⟩) do
      throw (IO.userError s!"{repr cfg}: expected the trace from 0 to 3, but got {repr result}")

end Lengths

/-! ### Symmetric states -/

namespace Symmetric

/-- Two processes, each idle (`0`), waiting (`1`) or in the critical section (`2`). With `lock`, a
process waits until the other one is out. A label says which process moves. -/
def sys (lock : Bool) : System (Fin 3 × Fin 3) (Fin 2) String where
  initStates := [(0, 0)]
  expand | (p, q) => {
    succs :=
      (if lock ∧ p = 1 ∧ q = 2 then [] else [(0, (p + 1, q))]) ++
      (if lock ∧ q = 1 ∧ p = 2 then [] else [(1, (p, q + 1))])
    violations := if p = 2 ∧ q = 2 then ["both processes are in the critical section"] else [] }

/-- The two processes in order. This forgets which is which. -/
def sorted : Fin 3 × Fin 3 → Fin 3 × Fin 3
  | (p, q) => if p ≤ q then (p, q) else (q, p)

instance : StateView (Fin 3 × Fin 3) (Fin 3 × Fin 3) := ⟨sorted⟩

theorem congruent (lock : Bool) : (sys lock).ViewCongruent (Fin 3 × Fin 3) := by
  have h : ∀ (lock : Bool) (p q p' q' : Fin 3), sorted (p, q) = sorted (p', q') →
      (((sys lock).expand (p', q')).violations = [] → ((sys lock).expand (p, q)).violations = []) ∧
      ∀ x ∈ ((sys lock).expand (p, q)).succs, ∃ y ∈ ((sys lock).expand (p', q')).succs,
        sorted x.2 = sorted y.2 := by
    decide
  exact {
    of_view _ _ := id
    trans := Eq.trans
    viol _ _ heq := (h lock _ _ _ _ heq).1
    step _ _ heq _ _ hv := have ⟨y, hy, heq⟩ := (h lock _ _ _ _ heq).2 _ hv ; ⟨y.1, y.2, hy, heq⟩ }

-- `(1, 0)` and `(0, 1)` have the same view, so it is not injective on the reachable states.
example (lock : Bool) : ¬ Lace.Function.InjectiveOn sorted (sys lock).reachable := by
  have h : (sys lock).reachable (0, 0) := .init _ (by simp [sys])
  have h1 : (sys lock).reachable (1, 0) := .step (l := 0) _ _ h (by simp [sys])
  have h2 : (sys lock).reachable (0, 1) := .step (l := 1) _ _ h (by simp [sys])
  exact fun h => absurd (h h1 h2 rfl) (by decide)

/-- One of each pair of symmetric states. -/
theorem explored : Explored (Fin 3 × Fin 3) (sys true) [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2)] [] where
  distinct := by decide
  reachable := by
    have h : (sys true).reachable (0, 0) := .init _ (by simp [sys])
    have h1 : (sys true).reachable (0, 1) := .step (l := 1) _ _ h (by simp [sys])
    have h2 : (sys true).reachable (0, 2) := .step (l := 1) _ _ h1 (by simp [sys])
    have h3 : (sys true).reachable (1, 1) := .step (l := 0) _ _ h1 (by simp [sys])
    have h4 : (sys true).reachable (1, 2) := .step (l := 0) _ _ h2 (by simp [sys])
    simp [*]
  init := by decide
  closed := by simp +decide [sys, StateView.view, sorted]

-- So the number in a normal result is 5, whichever search it comes from.
example (h : ResultSound (σₕ := Fin 3 × Fin 3) (sys true) (.normal stats)) : stats.distinctStates = 5 := by
  obtain ⟨-, _, h⟩ := h
  exact h.distinctStates.trans (h.length_unique explored (congruent true))

#eval do
  for cfg in configs do
    -- The search keeps 5 of the 8 reachable states, and proves that none of the 8 has a violation.
    unless (← search (sys true) (congruent true) cfg) matches .inl ⟨5, _⟩ do
      throw (IO.userError s!"{repr cfg}: expected no violation and 5 states")
    -- Without the lock, two steps of each process lead to a violation.
    let .inr ⟨t, _⟩ ← search (sys false) (congruent false) cfg
      | throw (IO.userError s!"{repr cfg}: expected a violation")
    unless t.length == 4 do
      throw (IO.userError s!"{repr cfg}: expected a trace with 4 steps, but got {repr t}")
    -- A search with a smaller bound proves that three steps lead to none, in all of the merged states.
    let _ : PLift (∀ s, (sys false).reachableIn (· ≤ 3) s → ((sys false).expand s).violations = []) ←
      findReachableThen (ShardOf := HAMTMapShard (Fin 3 × Fin 3)) (monitor := {})
        (opts := { maxDepth := some 3 }) (sys false) cfg fun
        | .reachedDepthBound 3 _, sound => return ⟨sound.1 ((congruent false).mono fun _ h => h.reachable)⟩
        | _, _ => throw (IO.userError s!"{repr cfg}: expected to reach the bound")

end Symmetric

end ViewCongruent
