module

public import Lace
public meta import Lace

public meta section

/-! What a normal result guarantees. If the view is injective on the reachable states, no reachable
state has a violation, the result has their number, and the callback of the search can return the
proof. If it is not, a collision can hide a reachable violation. -/

open Lace

namespace ModelCheckNormalResult

/-- The sequential search, and the parallel one with several workers from the first round on. -/
def configs : List (Option ParallelConfig) :=
  [none, some { numSubTasks := 3, thresholdToParallel := 1 }]

/-! ### An injective view -/

namespace Exact

/-- A number in a structure, since the hash of a bare `Nat` is a poor one: see
docs/about-fingerprint.md. -/
structure Count where
  val : Nat
deriving DecidableEq, Hashable, Repr

/-- The view is the state itself. -/
instance fingerprint : StateFingerprint Count Count where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view s := s

/-- A counter modulo `n`. Only the state `7` has a violation, and it is reachable iff `7 < n`. -/
def counter (n : Nat) : System Count Unit String where
  initStates := [⟨0⟩]
  expand s := ⟨[((), ⟨(s.val + 1) % n⟩)], if s.val = 7 then ["seven"] else []⟩

/-- `sys` has `n` reachable states, and none of them has a violation. -/
def Safe (sys : System Count Unit String) (n : Nat) : Prop :=
  (∃ states : List Count, states.Nodup ∧ states.length = n ∧ ∀ s, s ∈ states ↔ sys.reachable s) ∧
  ∀ s, sys.reachable s → (sys.expand s).violations = []

theorem Safe.of_normal {sys : System Count Unit String} {stats : SearchStats Unit}
    (sound : ResultSound (fp := fingerprint) sys (.normal stats)) : Safe sys stats.distinctStates := by
  have h_inj : Lace.Function.InjectiveOn fingerprint.view sys.reachable := fun _ _ _ _ h => h
  refine ⟨?_, sound.violations_eq_nil (.of_injectiveOn h_inj)⟩
  obtain ⟨-, states, h⟩ := sound
  exact ⟨states, by simpa using h.nodup, h.distinctStates.symm, fun _ => h.mem_iff h_inj⟩

/-- Search `sys`, and return what a normal result proves, or else the state with a violation. -/
def search (sys : System Count Unit String) (cfg : Option ParallelConfig) :
    IO (Except (Option Count) { n // Safe sys n }) :=
  findReachableThen (σₕ := Count) (ShardOf := HAMTMapShard Count) (monitor := {}) (opts := {}) sys cfg fun
    | .normal stats, sound => pure (.ok ⟨stats.distinctStates, .of_normal sound⟩)
    | .foundViolation _ _ t, _ => pure (.error (some t.lastState))
    | _, _ => pure (.error none)

#eval do
  for cfg in configs do
    unless (← search (counter 5) cfg) matches .ok ⟨5, _⟩ do
      throw (IO.userError s!"{repr cfg}: no proof for the counter modulo 5")
    unless (← search (counter 9) cfg) matches .error (some ⟨7⟩) do
      throw (IO.userError s!"{repr cfg}: the counter modulo 9 has a violation at 7")

end Exact

/-! ### A collision that hides a violation -/

namespace Collision

inductive State where
  | initial | good | bad
deriving DecidableEq

/-- `good` and `bad` collide. -/
instance fingerprint : StateFingerprint State Bool where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view
    | .initial => false
    | _ => true

def sys : System State Unit String where
  initStates := [.initial]
  expand
    | .initial => ⟨[((), .good), ((), .bad)], []⟩
    | .good => ⟨[], []⟩
    | .bad => ⟨[], ["bad"]⟩

theorem good_reachable : sys.reachable .good :=
  .step (sys := sys) (l := ()) .initial .good (.init _ (by simp [sys])) (by simp [sys])

theorem bad_reachable : sys.reachable .bad :=
  .step (sys := sys) (l := ()) .initial .bad (.init _ (by simp [sys])) (by simp [sys])

-- So the premise of the guarantee fails, and so does its conclusion.
example : ¬ sys.ViewWithin Bool R := by
  rintro ⟨of_view, -, viol, -⟩
  simpa [sys] using viol bad_reachable good_reachable (of_view bad_reachable good_reachable rfl) rfl

example : ¬ ∀ s, sys.reachable s → (sys.expand s).violations = [] :=
  fun h => absurd (h _ bad_reachable) (by simp [sys])

-- The search drops `bad`, the second state with its fingerprint, and ends normally.
#eval do
  for cfg in configs do
    let result ← findReachableThen (m := IO) (σₕ := Bool) (ShardOf := TreeMapShard Bool)
      (monitor := {}) (opts := {}) sys cfg fun result _ => pure result
    unless result matches .normal { distinctStates := 2, .. } do
      throw (IO.userError s!"{repr cfg}: expected a normal result with 2 states")

-- The number is too small, as `sys` has 3 states. It is never too large, whatever the view.
example (h : ResultSound (σₕ := Bool) sys (.normal stats)) : stats.distinctStates ≤ 3 := by
  obtain ⟨-, _, h⟩ := h
  exact h.distinctStates ▸ h.length_le (all := [.initial, .good, .bad]) fun s _ => by cases s <;> simp

end Collision

end ModelCheckNormalResult
