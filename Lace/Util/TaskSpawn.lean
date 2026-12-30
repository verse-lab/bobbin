module

@[expose] public section

namespace Lace

/-- A monad whose actions can run in tasks of their own, which is how the parallel search runs its
workers. There are instances for `IO` and `Option`. -/
class MonadTaskSpawn (m : Type → Type) where
  /-- A started task whose action returns an `α`. Wait for it with `await`. -/
  Handle : Type → Type
  /-- Start a task that runs `act ()`.
  To run in parallel, an instance has to **leave the call `act ()` to the task**, since that call may
  already do all the work. -/
  spawn {α : Type} (act : Unit → m α) : m (Handle α)
  /-- Wait for a task. This returns the same result as its action, or fails in the same way. -/
  await {α : Type} (task : Handle α) : m α

-- NOTE: This hands `act` over without calling it: `>>=` calls it when the action runs, which is in
-- the task. With `IO.asTask (act ())`, the caller could evaluate `act ()` before starting the task.
instance : MonadTaskSpawn IO where
  Handle α := Task (Except IO.Error α)
  spawn act := IO.asTask (pure () >>= act)
  await task := ofExcept task.get

-- NOTE: In principle, this instance can work for arbitrary monad `m` by writing it as
-- `pure (Task.spawn act)`, where the evaluation of `act ()` is indeed left inside the task; however,
-- `Monad m` alone gives us no way to run the resulting action in the task. For example, if
-- `act ()` is `IO.println "hello"`, the task would finish without printing anything. Each
-- `await` would then print `hello` in the caller. The `IO` instance above prints it once
-- in the task. For `Option`, evaluating `act ()` already gives the final result, `some a` or `none`.
instance : MonadTaskSpawn Option where
  Handle α := Task (Option α)
  spawn act := some (Task.spawn act)
  await task := task.get

end Lace
