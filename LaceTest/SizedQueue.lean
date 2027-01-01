module

public import Lace
public meta import Lace

public meta section

/-! A `SizedQueue` that has used up its `front` goes on with its `back` in reverse. If nothing else holds the
queue, it reverses the list in place. -/

namespace SizedQueueTest

/-- Where the first cell of a list is. -/
@[noinline] unsafe def address (l : List Nat) : IO USize := return ptrAddrUnsafe l

/-- Dequeue from a queue of `n` numbers, and check that the last of them stays in its cell. -/
unsafe def check (name : String) (dequeue : SizedQueue Nat → SizedQueue Nat) (n : Nat) : IO Unit := do
  let q := (List.range n).foldl .enqueue .empty
  let before ← address q.back
  let rest := dequeue q
  unless rest.front == (List.range n).tail do throw (IO.userError s!"{name}: {repr rest}")
  unless (← address (rest.front.drop (n - 2))) == before do
    throw (IO.userError s!"{name} copied a list of {n}")

#eval show IO Unit from do
  for n in [2, 3, 100] do
    check "dequeue?" (fun q => (q.dequeue?.map (·.2)).getD .empty) n
    check "dequeueD" (fun q => q.dequeueD.2) n

end SizedQueueTest
