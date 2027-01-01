module

public import Lace
public meta import Lace
public import LaceTest.ModelCheckNormalResult
public meta import LaceTest.ModelCheckNormalResult

public meta section

/-! The searches run in any monad that has the order that `partial_fixpoint` needs and can start tasks.
In `Option` a search is a pure function, so what it finds can become a theorem. The monitor runs in
the same monad. -/

open Lace ModelCheckNormalResult

namespace PureSearch

/-- Search `sys` in `m`, and return the result with its proof. -/
def search {m : Type → Type} [Monad m] [MonadTaskSpawn m]
    [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    (monitor : ∀ {Sound}, Monitor Unit m Sound) (sys : System Exact.Count Unit String)
    (cfg : Option ParallelConfig) :
    m { result : Result Exact.Count Unit Exact.Count String // ResultSound sys result } :=
  findReachableThen (fp := Exact.fingerprint) (ShardOf := HAMTMapShard Exact.Count)
    (monitor := monitor) (opts := {}) sys cfg fun result sound => pure ⟨result, sound⟩

/-! ### From a result to a theorem -/

theorem safe_of_normal {sys : System Exact.Count Unit String} {cfg : Option ParallelConfig}
    (h : (search (m := Option) {} sys cfg).any (·.val matches .normal _)) :
    ∀ s, sys.reachable s → (sys.expand s).violations = [] := by
  obtain ⟨⟨result, sound⟩, -, h⟩ := (Option.any_eq_true ..).mp h
  cases result <;> simp at h
  exact sound.violations_eq_nil (.of_injectiveOn fun _ _ _ _ h => h)

theorem sequential : ∀ s, (Exact.counter 5).reachable s → ((Exact.counter 5).expand s).violations = [] :=
  safe_of_normal (cfg := none) (by native_decide)

theorem parallel : ∀ s, (Exact.counter 5).reachable s → ((Exact.counter 5).expand s).violations = [] :=
  safe_of_normal (cfg := some { numSubTasks := 3, thresholdToParallel := 1 }) (by native_decide)

-- Besides Lean's standard axioms, there is only the one for running the search.
/--
info: 'PureSearch.parallel' depends on axioms: [propext, Classical.choice, Quot.sound, parallel._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms parallel

/-! ### The monitor -/

/-- Runs every worker at once, one after the other: they all see and change the same state. -/
instance : MonadTaskSpawn (StateT Nat Option) where
  Handle α := α
  spawn act := act ()
  await := pure

/-- Keeps the depth that the search reported last. -/
@[instance_reducible]
def lastDepth {Sound} : Monitor Unit (StateT Nat Option) Sound where
  onProgress stats _ := set stats.depth

/-- Stops the search at the first poll, which this clock makes due after the first step. -/
@[instance_reducible]
def stop {Sound} : Monitor Unit Option Sound where
  shouldStop := pure true
  now := pure 60000

#eval show IO Unit from do
  for cfg in configs do
    let depth := (search lastDepth (Exact.counter 3) cfg).run 0 |>.map (·.2)
    unless depth == some 2 do
      throw (IO.userError s!"{repr cfg}: the last report has the depth {depth}, not 2")
    unless (search stop (Exact.counter 5) cfg).any (·.val matches .cancelled) do
      throw (IO.userError s!"{repr cfg}: the monitor did not stop the search")
    -- The first step can also end the search by itself. Then the request to stop changes nothing.
    unless (search stop { Exact.counter 5 with initStates := [⟨7⟩] } cfg).any (·.val matches .foundViolation ..) do
      throw (IO.userError s!"{repr cfg}: the monitor hid a violation")
    unless (search stop { Exact.counter 5 with initStates := [] } cfg).any (·.val matches .normal _) do
      throw (IO.userError s!"{repr cfg}: the monitor hid a normal end")

-- Where `IO` can run, the default clock is that of `IO`. With another one, a search in a monad that
-- can only lift `IO` would never poll `shouldStop`.
example : ({} : Monitor Unit IO Sound).now = liftM IO.monoMsNow := rfl
example {m : Type → Type} [Monad m] [MonadLiftT IO m] :
    ({} : Monitor Unit m Sound).now = liftM (m := IO) IO.monoMsNow := rfl

/-! ### The workers -/

-- Waiting for a worker that failed fails in the same way.
example : (do MonadTaskSpawn.await (← MonadTaskSpawn.spawn fun () => (none : Option Nat))) = none := rfl

/-- info: a worker failed -/
#guard_msgs in
#eval show IO Unit from do
  let task ← MonadTaskSpawn.spawn (m := IO) (α := Nat) fun () => throw (.otherError 7 "a worker failed")
  try discard (MonadTaskSpawn.await task)
  catch
    | .otherError 7 details => IO.println details
    | e => throw e

end PureSearch
