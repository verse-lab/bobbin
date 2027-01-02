module

public meta import Lace

public meta section

/-!
A system can give the successors of a state as anything that is `Enumerable`. The search then has the
same result, with the same trace or statistics, as with a list of the same successors.
-/

open Lace

namespace SuccessorStream

instance fingerprint : StateFingerprint Nat Nat where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view s := s

/-- The transitions from the state `s` of the counter, in a type of its own: label `l < 3` adds
`l + 1`, unless that passes `n`. -/
structure Steps (n : Nat) where
  s : Nat

/-- The transition with label `l`, if there is one. -/
def step (n s l : Nat) : Option (Nat × Nat) :=
  if s + l + 1 ≤ n then some (l, s + l + 1) else none

/-- An instance of Lace's own class. -/
instance (n : Nat) : Enumerable (Steps n) (Nat × Nat) where
  loop c b f finish := List.loop f finish ((List.range 3).filterMap (step n c.s)) 0 b
  toList c := (List.range 3).filterMap (step n c.s)
  loop_eq _ _ _ _ := rfl

/-- The counter from `0`. The state `n` has a violation. -/
def counter {ρ : Type} (n : Nat) (succs : Nat → ρ) : System Nat Nat String ρ where
  initStates := [0]
  expand s := ⟨succs s, if s = n then ["end"] else []⟩

def viaList (n : Nat) := counter n fun s => (List.range 3).filterMap (step n s)

/-- An array is `Enumerable` through its lawful `ForIn` instance. -/
def viaArray (n : Nat) := counter n fun s => ((List.range 3).filterMap (step n s)).toArray

def viaSteps (n : Nat) := counter n fun s => (⟨s⟩ : Steps n)

def search {ρ : Type} [Enumerable ρ (Nat × Nat)] (sys : System Nat Nat String ρ)
    (cfg : Option ParallelConfig) (opts : SearchOptions) : IO (Result Nat Nat Nat String) :=
  findReachableThen (ShardOf := fun V => Std.HashMap Nat V) (opts := opts) (monitor := {}) sys cfg
    fun result _ => pure result

#eval do
  let configs : List (Option ParallelConfig) := [none, some { numSubTasks := 3, thresholdToParallel := 1 }]
  for cfg in configs do
    for n in [1, 2, 10, 50] do
      let depth := (n + 2) / 3    -- how far away the state `n` is
      for maxDepth in [none, some depth, some (depth - 1)] do
        let expected ← search (viaList n) cfg { maxDepth }
        let found := match expected with | .foundViolation _ _ t => t.lastState == n | _ => false
        unless found == (maxDepth != some (depth - 1)) do
          throw (IO.userError s!"{repr cfg}, {maxDepth}, {n}: {repr expected} with a list")
        for (type, result) in [("an array", ← search (viaArray n) cfg { maxDepth }),
            ("steps", ← search (viaSteps n) cfg { maxDepth })] do
          unless s!"{repr result}" == s!"{repr expected}" do
            throw (IO.userError s!"{repr cfg}, {maxDepth}, {n}: another result with {type}")

/-- The theorems that a search ends hold for these systems too. -/
example (n : Nat) (cfg : Option ParallelConfig) {α : Type} {opts : SearchOptions}
    (finish : (result : Result Nat Nat UInt64 String) → ResultSound (viaSteps n) result opts → Option α) :
    ∃ result sound, result.isConclusive opts ∧
      findReachableThen (ShardOf := fun V => Std.HashMap UInt64 V) (monitor := {}) (viaSteps n) cfg finish =
        finish result sound :=
  findReachableThen_eq_finish _ cfg (StateFingerprint.ofHash_finite _) finish

end SuccessorStream
