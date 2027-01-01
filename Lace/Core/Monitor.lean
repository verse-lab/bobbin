module

public import Lace.Core.Basic
public import Lace.Util.TableStats

public section

namespace Lace

-- CHECK Maybe eventually change back to a `structure`
/-- How a search in the monad `m` talks to its caller while it runs. The proofs assume nothing about
it. The default fields ignore what the search reports, and never stop the search.

`Sound` is what the search proves of each report, `ReportSound σₕ sys` for a search of `sys`, or
`ReportSound σₕ sys opts` if it has the options `opts`. A monitor that does not use the proofs can leave it
open: `def monitor {Sound} : Monitor κ m Sound`.

This is a class so that the compiler specializes the searches to it, as it does for their other
instances; the fields of a structure would be called as closures. An instance belongs to one run of a
search, though, not to `κ`, so there is no global one: callers pass theirs as `(monitor := …)`. -/
class Monitor (κ : Type) (m : Type → Type) [Monad m] (Sound : SearchStats κ → Prop) where
  /-- Called with the statistics of the search so far, and with the proof that they are sound. -/
  onProgress : (stats : SearchStats κ) → Sound stats → m Unit := fun _ _ => pure ()
  /-- Called when a violation ends the search, before the search returns. -/
  onViolation : m Unit := pure ()
  /-- Called *once*, after the search and before `finish`. The function goes through the seen set
  and returns the statistics of its hash tables, one for each shard. -/
  onFinished : (Unit → List TableStats) → m Unit := fun _ => pure ()
  /-- Polled by the search, which finishes as cancelled once this gives `true`, unless it has just
  finished by itself. -/
  shouldStop : m Bool := pure false
  /-- The time in milliseconds, by which the search spaces out its polls of `shouldStop`. By default
  it is the clock of `IO`, or always `0` if `m` cannot run `IO`: then the search never polls. -/
  now : m Nat := by
    first | exact liftM IO.monoMsNow | exact liftM (m := IO) IO.monoMsNow | exact pure 0

section Utilities

variable {κ σₕ ν : Type} [LabelTable κ T]
  [Monad m] {Sound : SearchStats κ → Prop} [monitor : Monitor κ m Sound]

-- NOTE: Any attempt to inline these functions might lead to **significant** performance
-- regression, due to certain reason

/-- Call `Monitor.onViolation` if the search has finished with a violation. -/
def trySetViolationFound (ctx : BaseSearchContext σₕ ν) : m Unit := do
  if let some (.foundViolation ..) := ctx.finished then monitor.onViolation

def tryUpdateProgressWithNewFrontierDepth (oldFrontierDepth : Nat) (ctx : BaseSearchContext σₕ ν)
    (actionStats : T ActionStat) (qSize distinctNumState : Nat)
    (h : Sound (ctx.stats actionStats qSize distinctNumState)) : m Unit := do
  if ctx.currentFrontierDepth > oldFrontierDepth then
    monitor.onProgress (ctx.stats actionStats qSize distinctNumState) h

inductive SearchPeriodicProgressUpdate where
  | searchCancelled
  | noUpdate
  | updateTime (newtime : Nat)

-- FIXME: Use `Option` to unify the two functions?
def checkCancellationWithPeriodicUpdate (lastUpdateTime updateTimeInterval : Nat)
  (ctx : BaseSearchContext σₕ ν) (actionStats : T ActionStat)
  (qSize distinctNumState : Nat) (h : Sound (ctx.stats actionStats qSize distinctNumState)) :
  m SearchPeriodicProgressUpdate := do
  let now ← monitor.now
  if now - lastUpdateTime ≥ updateTimeInterval then
    if ← monitor.shouldStop then
      return .searchCancelled
    else
      monitor.onProgress (ctx.stats actionStats qSize distinctNumState) h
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
