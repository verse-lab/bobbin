module

public import Lace.Core.Basic

public section

namespace Lace

-- CHECK Maybe eventually change back to a `structure`
/-- How a search in the monad `m` talks to its caller while it runs. The proofs assume nothing about
it. The default fields ignore what the search reports, and never stop the search.

This is a class so that the compiler specializes the searches to it, as it does for their other
instances; the fields of a structure would be called as closures. An instance belongs to one run of a
search, though, not to `κ`, so there is no global one: callers pass theirs as `(monitor := …)`. -/
class Monitor (κ : Type) (m : Type → Type) [Monad m] where
  /-- Called with the progress of the search, and with the statistics of its labels. -/
  onProgress : (diameter statesFound distinctStates queue : Nat) → List (κ × ActionStat) → m Unit :=
    fun _ _ _ _ _ => pure ()
  /-- Called when a violation ends the search, before the search returns. -/
  onViolation : m Unit := pure ()
  /-- Polled by the search, which finishes as cancelled once this gives `true`, unless it has just
  finished by itself. -/
  shouldStop : m Bool := pure false
  /-- The time in milliseconds, by which the search spaces out its polls of `shouldStop`. By default
  it is the clock of `IO`, or always `0` if `m` cannot run `IO`: then the search never polls. -/
  now : m Nat := by
    first | exact liftM IO.monoMsNow | exact liftM (m := IO) IO.monoMsNow | exact pure 0

section Utilities

variable {κ σₕ ν : Type} [LabelTable κ T]
  [Monad m] [monitor : Monitor κ m]

/-- Report the progress of a search, with `actionStats` the statistics of each label. -/
@[inline]
def updateProgressDuringBFS (ctx : BaseSearchContext σₕ ν) (actionStats : T ActionStat) (qSize : Nat)
    (distinctNumState : Nat) : m Unit := do
  monitor.onProgress
    ctx.currentFrontierDepth ctx.statesFound distinctNumState qSize
    (LabelTable.toList (κ := κ) actionStats)

-- NOTE: Any attempt to inline these functions might lead to **significant** performance
-- regression, due to certain reason

/-- Call `Monitor.onViolation` if the search has finished with a violation. -/
def trySetViolationFound (ctx : BaseSearchContext σₕ ν) : m Unit := do
  if let some (.foundViolation ..) := ctx.finished then monitor.onViolation

def tryUpdateProgressWithNewFrontierDepth (oldFrontierDepth : Nat) (ctx : BaseSearchContext σₕ ν)
    (actionStats : T ActionStat) (qSize distinctNumState : Nat) : m Unit := do
  if ctx.currentFrontierDepth > oldFrontierDepth then
    updateProgressDuringBFS (κ := κ) ctx actionStats qSize distinctNumState

inductive SearchPeriodicProgressUpdate where
  | searchCancelled
  | noUpdate
  | updateTime (newtime : Nat)

-- FIXME: Use `Option` to unify the two functions?
def checkCancellationWithPeriodicUpdate (lastUpdateTime updateTimeInterval : Nat)
  (ctx : BaseSearchContext σₕ ν) (actionStats : T ActionStat)
  (qSize distinctNumState : Nat) : m SearchPeriodicProgressUpdate := do
  let now ← monitor.now
  if now - lastUpdateTime ≥ updateTimeInterval then
    if ← monitor.shouldStop then
      return .searchCancelled
    else
      updateProgressDuringBFS (κ := κ) ctx actionStats qSize distinctNumState
      return .updateTime now
  else
    return .noUpdate

def checkCancellationWithoutPeriodicUpdate (lastUpdateTime updateTimeInterval : Nat)
  : m SearchPeriodicProgressUpdate := do
  let now ← monitor.now
  if now - lastUpdateTime ≥ updateTimeInterval then
    if ← monitor.shouldStop then
      return .searchCancelled
    else
      return .updateTime now
  else
    return .noUpdate

end Utilities

end Lace
