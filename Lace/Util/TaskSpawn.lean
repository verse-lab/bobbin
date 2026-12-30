module

@[expose] public section

namespace Lace

/-- A monad whose actions can run in tasks of their own, which is how the parallel search runs its
workers. There are instances for `IO` and `Option`. -/
class MonadTaskSpawn (m : Type → Type) where
  /-- Start a task that runs `act ()`. The value of the task is an action with the outcome of
  `act ()`: it returns the same result, or fails in the same way. Wait for it with `← task.get`.
  To run in parallel, an instance has to **leave the call `act ()` to the task**, since that call may
  already do all the work. -/
  spawn {α : Type} (act : Unit → m α) : m (Task (m α))

-- NOTE: Lean has no `BaseIO.spawn : (Unit → BaseIO α) → BaseIO (Task α)`, so we use `BaseIO.mapTask`
-- on the already completed `Task.pure ()`. This schedules the callback in a new task, where it
-- calls `act ()`. With `BaseIO.asTask`, the caller could evaluate `act ()` before starting the task.
instance : MonadTaskSpawn IO where
  spawn act := BaseIO.mapTask (fun () => ofExcept <$> (act ()).toBaseIO) (.pure ())

-- NOTE: In principle, this instance can work for arbitrary monad `m` by writing it as
-- `pure (Task.spawn act)`, where the evaluation of `act ()` is indeed left inside the task; however,
-- `Monad m` alone gives us no way to run the resulting action in the task. For example, if
-- `act ()` is `IO.println "hello"`, the task would finish without printing anything. Each
-- `← task.get` would then print `hello` in the caller. The `IO` instance above prints it once
-- in the task. For `Option`, evaluating `act ()` already gives the final result, `some a` or `none`.
instance : MonadTaskSpawn Option where
  spawn act := some (Task.spawn act)

end Lace
