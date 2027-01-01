module

public import Lace
public meta import Lace

public meta section

/-! What goes wrong in a search if the hashes of its states collide, shown with `Nat` as the type of
states, and a function that counts the collisions. docs/about-fingerprint.md explains both. -/

open Lace

namespace HashCollisions

/-! ### Counting collisions

`#eval collisions (someStates sys 10000)` does it for the states of a system `sys`. -/

/-- The first `n` states that a breadth-first search of `sys` finds, or all if there are fewer. -/
def someStates [BEq σ] [Hashable σ] (sys : System σ κ ν) (n : Nat) : Array σ := Id.run do
  let mut seen : Std.HashSet σ := ∅
  let mut states := #[]
  let mut layer := sys.initStates
  while !layer.isEmpty do
    let mut next := []
    for s in layer do
      if states.size < n && !seen.contains s then
        seen := seen.insert s
        states := states.push s
        next := (sys.expand s).succs.map (·.2) ++ next
    layer := next
  return states

/-- How many keys there are in each place of the map. -/
def placesInHashMap [BEq α] [Hashable α] (m : Std.HashMap α β) : List Nat :=
  m.inner.inner.buckets.toList.map (·.toList.length)

@[inherit_doc placesInHashMap]
partial def placesInHAMT : Lean.PersistentHashMap.Node α β → List Nat
  | .collision keys .. => [keys.size]
  | .entries slots => slots.toList.flatMap fun
    | .ref node => placesInHAMT node
    | .entry .. => [1]
    | .null => []

/-- How many keys a lookup compares on average. It goes through the keys in one place one by one. -/
def comparisons (places : List Nat) : Float :=
  (places.map fun n => n * (n + 1) / 2).sum.toFloat / places.sum.toFloat

/-- What `collisions` counts. -/
structure Collisions where
  states : Nat
  /-- The number of different fingerprints with `σₕ := Nat`. If there are fewer than states, such a
  search misses states. -/
  hashes : Nat
  /-- The number of states in the fullest shard. -/
  fullestShard : Nat
  /-- How many states a lookup compares on average if the shards are `Std.HashMap`s. -/
  hashMap : Float
  /-- The same for `HAMTMapShard`. -/
  hamt : Float
deriving Repr

/-- How often the hashes of `states`, which must all be different, collide in a parallel search with
`cfg`. The `hashMap` for one worker is that of the sequential search. -/
def collisions [BEq σ] [LawfulBEq σ] [Hashable σ] [LawfulHashable σ] (states : Array σ)
    (cfg : ParallelConfig := { numSubTasks := 8 }) : Collisions :=
  let shards (S : Type) [Membership σ S] [MapShard σ Unit S] : List S :=
    let map : ShardedMapUSize σ Unit S cfg.numShards := states.foldl (ShardedMapUSize.insert · · ()) .empty
    map.shards.val.toList
  let hashMaps := shards (Std.HashMap σ Unit)
  { states := states.size
    hashes := (Std.TreeSet.ofArray (states.map (StateFingerprint.ofHashNat σ).view)).size
    fullestShard := (hashMaps.map (·.size)).foldl max 0
    hashMap := comparisons (hashMaps.flatMap placesInHashMap)
    hamt := comparisons ((shards (HAMTMapShard σ Unit)).flatMap fun s =>
      letI := HAMTShard.hashable σ ; placesInHAMT s.toRaw.root) }

/-! ### `Nat` as the type of states

The hash of a `Nat` is the number itself, modulo `2 ^ 64`. What this does to a search depends on how the
states are packed into numbers, here in three ways. -/

/-- Two counters below 32 in one number, with `w` bits for the first. The second must not get to 31. -/
def packed (w : Nat) : System Nat Unit String where
  initStates := [0]
  expand s :=
    let x := s % 2 ^ w
    let y := s / 2 ^ w
    ⟨[((), (x + 1) % 32 + 2 ^ w * y), ((), x + 2 ^ w * ((y + 1) % 32))], if y = 31 then ["31"] else []⟩

def states (w : Nat) : Array Nat := someStates (packed w) 2000

#guard (states 5).size == 32 * 32

-- These are the numbers from 0 to 1023. `HAMTMapShard` does not look at the lower half of a hash, so it
-- keeps all states of a shard in one place, and a lookup goes through them one by one.
#guard (collisions (states 5)).hamt > 60

-- `Std.HashMap`, which the sequential search always uses, has no trouble with them. But if there are gaps
-- between the counters, it keeps all states with the same `x ^^^ y` in one place.
#guard (collisions (states 5) { numSubTasks := 1 }).hashMap < 2
#guard (collisions (states 16) { numSubTasks := 1 }).hashMap > 16

-- Here the hash leaves out the second counter.
#guard (collisions (states 64)).hashes == 32

/-- The hash of a structure mixes the hashes of its fields. -/
structure Wrapped where
  val : Nat
deriving DecidableEq, Hashable

-- This spreads the states out, but it cannot bring back what the hash of the field has left out.
#guard let c := collisions ((states 5).map Wrapped.mk) ; c.hashMap < 2 && c.hamt < 2
#guard (collisions ((states 16).map Wrapped.mk) { numSubTasks := 1 }).hashMap < 2
#guard (collisions ((states 64).map Wrapped.mk)).hashes == 32

instance : StateView Nat Nat := ⟨id⟩

-- If the fingerprints are hashes, a search takes states with the same hash for one, and misses the
-- violation. With `fp := .mk`, the fingerprints are the states themselves.
#eval show IO Unit from do
  for cfg in [none, some { numSubTasks := 3, thresholdToParallel := 1 }] do
    let search (fp : StateFingerprint Nat Nat) : IO (Result Nat Unit Nat String) :=
      findReachableThen (fp := fp) (ShardOf := TreeMapShard Nat) (monitor := {}) (packed 64) cfg
        fun result _ => pure result
    unless (← search (.ofHashNat Nat)) matches .normal { distinctStates := 32, .. } do
      throw (IO.userError s!"{repr cfg}: with hashes, the search should end after 32 states")
    unless (← search .mk) matches .foundViolation .. do
      throw (IO.userError s!"{repr cfg}: the search missed the violation")

end HashCollisions
