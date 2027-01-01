module

public import Lace
meta import Lace
import all Lace.MapReduce.Search

public section

/-! # A safety proof from a search

In the monad `Option` a search is a pure function, so `native_decide` can run it in a proof, with
several workers too. In this file the interpreter runs the search. In `Compiled.lean`, which imports
this file, the same search runs as machine code. -/

open Lace

namespace FilterLock

/-! ### The system

The filter lock is Peterson's lock for `n` processes. On its way to the critical section a process
goes through the gates `1` to `n - 1`. It signs at each gate as it arrives, and waits there while it
is the last that signed and another process is at the same gate or further. -/

instance [Hashable α] : Hashable (Vector α n) where
  hash v := hash v.toArray

structure State (n : Nat) where
  /-- The gate that each process is at: `0` before the first one, `n` in the critical section. -/
  gate : Vector Nat n
  /-- The process that signed last at each gate. -/
  last : Vector Nat n
deriving DecidableEq, Hashable

/-- No two processes are in the critical section. -/
def State.Exclusive (s : State n) : Prop :=
  ∀ i j : Fin n, s.gate[i] = n → s.gate[j] = n → i = j
deriving Decidable

def lock (n : Nat) : System (State n) (Fin n) String where
  initStates := [⟨.replicate n 0, .replicate n 0⟩]
  expand s := {
    succs := (List.finRange n).filterMap fun i =>
      let g := s.gate[i]
      if g = n then
        -- leave the critical section
        some (i, { s with gate := s.gate.set i 0 })
      else if g = 0 ∨ s.last[g]! ≠ i ∨ ∀ j : Fin n, j ≠ i → s.gate[j] < g then
        -- go to the next gate and sign there, or after the last one enter the critical section
        some (i, ⟨s.gate.set i (g + 1), s.last.setIfInBounds (g + 1) i⟩)
      else none
    violations := if s.Exclusive then [] else ["two processes are in the critical section"] }

/-! ### The proof -/

/-- The fingerprint of a state is the state itself, so no two states share one. -/
instance : StateView (State n) (State n) where
  view := id

/-- Search `lock n`, and return the proof that it is safe if there is no violation.

Keep such a search a function. A constant, such as `def proof := prove none 6`, would be computed
each time Lean loads the machine code of this file. -/
def prove (cfg : Option ParallelConfig) (n : Nat) :
    Option (PLift (∀ s, (lock n).reachable s → s.Exclusive)) :=
  findReachableThen (σₕ := State n) (ShardOf := HAMTMapShard (State n)) (monitor := {})
    (opts := {}) (lock n) cfg fun
    | .normal _, sound => some ⟨fun s h => by
        simpa [lock] using sound.violations_eq_nil (.of_injectiveOn fun _ _ _ _ h => h) s h⟩
    | _, _ => none

theorem exclusive_5 : ∀ s, (lock 5).reachable s → s.Exclusive :=
  ((prove (some { numSubTasks := 4 }) 5).get (by native_decide)).down

-- Besides Lean's standard axioms, there is only the one for running the search.
/--
info: 'FilterLock.exclusive_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 exclusive_5._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms exclusive_5

-- NOTE: At present `native_decide` above cannot be replaced by `decide +kernel` or `rfl`, for
-- which the kernel would have to compute `(prove …).isSome`. The definition of the search loops by
-- `partial_fixpoint` does not prevent that: rewriting with the equation of a loop unfolds one
-- round, as in the first example below, where the context is already marked as cancelled and one
-- round returns it. These prevent it:
-- * The kernel cannot compute with hashes. `mixHash`, which the hashes of structures, lists and
--   arrays go through, is opaque to it, and so is the size of `USize`, in which a `Std.HashMap`
--   computes the position of a key. Both searches find fingerprints by their hashes. See the
--   second example.
-- * The kernel is slow, keeps what it has computed, and has no threads: for it, `Task.spawn fn`
--   is `⟨fn ()⟩`. With a tree as its seen set, a search of `lock 4`, which has 876 states, took
--   it 8 s and 4 GB; `lock 5` has 11365 states.
example (cfg : ParallelConfig)
    (ctx : LawfulMapReduceSearchContextMain (T := LabelHashMap (Fin 5))
      (Shard := HAMTMapShard (State 5) (LogEntry (State 5))) (numShards := cfg.numShards) (lock 5) {})
    (h_not_finished : ctx.val.base.finished = none) :
    (breadthFirstSearchParallel.loop (m := Option) (monitor := {}) (lock 5) {} cfg
      ⟨{ ctx.val with base := { ctx.val.base with finished := some .cancelled } },
        ctx.property.imp fun _ h => h.imp fun _ h => h.setCancelled h_not_finished⟩ 0).isSome = true := by
  fail_if_success rfl
  rw [breadthFirstSearchParallel.loop.eq_def]
  rfl

example : True := by
  -- a hash that goes through `mixHash`
  fail_if_success (have : hash (lock 2).initStates = hash (lock 2).initStates := by decide +kernel)
  -- a `Nat` is its own hash, but the position of the key is computed in `USize`
  fail_if_success (have : ((∅ : Std.HashMap Nat Nat).insert 1 2).contains 1 := by decide +kernel)
  -- a tree needs no hash
  have : ((∅ : Std.TreeMap Nat Nat).insert 1 2).contains 1 := by decide +kernel
  trivial

end FilterLock
