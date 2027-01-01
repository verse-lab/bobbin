module

public import Std.Data.HashMap

@[expose] public section

/-- How the keys of a hash table are spread over its places.
A lookup compares those in one place one by one. -/
structure TableStats where
  keys : Nat := 0
  /-- The comparisons if each key is looked up once. -/
  comparisons : Nat := 0
  /-- The keys in the fullest place. -/
  longest : Nat := 0
deriving Repr

namespace TableStats

/-- Add a place with `n` keys. -/
@[inline] def add (s : TableStats) (n : Nat) : TableStats :=
  ⟨s.keys + n, s.comparisons + n * (n + 1) / 2, max s.longest n⟩

/-- The statistics of a `Std.HashMap`, whose places are its buckets. -/
def ofHashMap [BEq α] [Hashable α] (m : Std.HashMap α β) : TableStats :=
  m.inner.inner.buckets.foldl (init := {}) fun
    | s, .nil => s
    | s, b => s.add b.length

end TableStats
