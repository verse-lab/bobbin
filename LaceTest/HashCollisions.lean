module

public import Lace
public meta import Lace

public meta section

/-! What goes wrong in a search if the hashes of its states collide, shown with `Nat` as the type of
states. docs/about-fingerprint.md explains it, and how to find out. -/

open Lace

namespace HashCollisions

/-! ### `Nat` as the type of states

The hash of a `Nat` is the number itself, modulo `2 ^ 64`. What this does to a search depends on how the
states are packed into numbers, here in three ways. -/

/-- Two counters below 32 in one number, with `w` bits for the first. If `bad`, the second must not get
to 31. -/
def packed (w : Nat) (bad : Bool := false) : System Nat Unit String where
  initStates := [0]
  expand s :=
    let x := s % 2 ^ w
    let y := s / 2 ^ w
    ⟨[((), (x + 1) % 32 + 2 ^ w * y), ((), x + 2 ^ w * ((y + 1) % 32))], if bad ∧ y = 31 then ["31"] else []⟩

/-- The hash of a structure mixes the hashes of its fields. -/
structure Wrapped where
  val : Nat
deriving DecidableEq, Hashable

def wrapped (sys : System Nat Unit String) : System Wrapped Unit String where
  initStates := sys.initStates.map .mk
  expand s := let ex := sys.expand s.val ; ⟨ex.succs.map fun (l, v) => (l, ⟨v⟩), ex.violations⟩

/-! ### The same place in a map -/

/-- Search `sys` with the states themselves as fingerprints, and return how they are spread over the maps. -/
def tables [BEq σ] [LawfulBEq σ] [Hashable σ] [LawfulHashable σ] (sys : System σ Unit String)
    (cfg : Option ParallelConfig) (ShardOf : Type → Type) [Membership σ (ShardOf (LogEntry σ))]
    [MapShard σ (LogEntry σ) (ShardOf (LogEntry σ))] : IO (List TableStats) := do
  let tables ← IO.mkRef []
  let monitor {Sound} : Monitor Unit IO Sound := { onFinished := fun read => tables.set (read ()) }
  let _ : StateView σ σ := ⟨id⟩
  findReachableThen (σₕ := σ) (fp := .mk) (ShardOf := ShardOf) (monitor := monitor) (opts := {})
    sys cfg fun _ _ => tables.get

def eight : Option ParallelConfig := some { numSubTasks := 8, thresholdToParallel := 1 }

deriving instance BEq for TableStats

/-- `n` keys in `k` places with the same number of keys. -/
def even (n k : Nat) : TableStats := ⟨n, k * (n / k * (n / k + 1) / 2), n / k⟩

#eval show IO Unit from do
  let expect (what : String) (tables : List TableStats) (ok : List TableStats → Bool) : IO Unit :=
    unless ok tables do throw (IO.userError s!"{what}: {repr tables}")
  -- These are the numbers from 0 to 1023. `HAMTMapShard` does not look at the lower half of a hash, so it
  -- keeps all states of a shard in one place, and a lookup goes through them one by one.
  expect "no gaps, HAMT" (← tables (packed 5) eight (HAMTMapShard Nat)) (· == .replicate 8 (even 128 1))
  -- `Std.HashMap`, which the sequential search always uses, has no trouble with them. But if there are gaps
  -- between the counters, it keeps all states with the same `x ^^^ y` in one place.
  expect "no gaps, sequential" (← tables (packed 5) none (HAMTMapShard Nat)) (· == [even 1024 1024])
  expect "gaps, sequential" (← tables (packed 16) none (HAMTMapShard Nat)) (· == [even 1024 32])
  -- A shard has the states with the same `x % 8`, so four of them share a place.
  expect "gaps, hash map" (← tables (packed 16) eight fun V => Std.HashMap Nat V) (· == .replicate 8 (even 128 32))
  -- A structure spreads the states out.
  let good (tables : List TableStats) : Bool :=
    (tables.map (·.keys)).sum == 1024 && tables.all fun t => t.comparisons < 2 * t.keys
  for w in [5, 16] do
    expect "structure, HAMT" (← tables (wrapped (packed w)) eight (HAMTMapShard Wrapped)) good
    expect "structure, sequential" (← tables (wrapped (packed w)) none (HAMTMapShard Wrapped)) good
  -- A tree does not look at the hash.
  expect "tree" (← tables (packed 5) eight (TreeMapShard Nat)) (·.isEmpty)

/-! ### The same hash

With 64 bits for the first counter, the hash leaves out the second one. A structure cannot bring it back. -/

instance : StateView Nat Nat := ⟨id⟩

-- If the fingerprints are hashes, a search takes states with the same hash for one, and misses the
-- violation. With `fp := .mk`, the fingerprints are the states themselves.
#eval show IO Unit from do
  for cfg in [none, some { numSubTasks := 3, thresholdToParallel := 1 }] do
    let search {σ : Type} (sys : System σ Unit String) (fp : StateFingerprint σ Nat) :
        IO (Result σ Unit Nat String) :=
      findReachableThen (fp := fp) (ShardOf := TreeMapShard Nat) (monitor := {}) (opts := {}) sys cfg
        fun result _ => pure result
    unless (← search (packed 64 true) (.ofHashNat Nat)) matches .normal { distinctStates := 32, .. } do
      throw (IO.userError s!"{repr cfg}: with hashes, the search should end after 32 states")
    unless (← search (wrapped (packed 64 true)) (.ofHashNat Wrapped)) matches .normal { distinctStates := 32, .. } do
      throw (IO.userError s!"{repr cfg}: a structure should not help")
    unless (← search (packed 64 true) .mk) matches .foundViolation .. do
      throw (IO.userError s!"{repr cfg}: the search missed the violation")

end HashCollisions
