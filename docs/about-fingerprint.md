# About fingerprints

A search tells states apart by their fingerprints: the states themselves, or a hash of each. [The guide](integration-guide.md#state-or-hash) helps you choose. In both cases, the search depends on the `Hashable` instance of your states. If it is a bad one, states *collide*, and the search gets slow or even misses states.

**Usually there is nothing to do.** The hash that `deriving Hashable` gives to a `structure` is a good one, even if the structure has one field. Look closer if

- a state is just a number, for example a `Nat` or a `UInt64`, above all if you pack several fields into it. Put the number into a structure, and most of the problems below are gone.
- you wrote a `Hashable` instance yourself, for the states or for a part of them.

## What a collision does

| What is the same | What happens |
| --- | --- |
| The hashes of two states | If the fingerprints are hashes, the search takes the two states for one. It never visits the second, so it can miss a violation, and it does not warn you. |
| Only the part of the hashes that a map looks at | The result is right, but the search is slower. The map keeps these states in one place and compares them one by one. At worst, twice the states take four times as long. |

## How the maps use a hash

A parallel search divides the states it has seen into shards, one for each worker. `ShardOf` is the type of map for a shard. Each step looks only at a part of the hash `h`:

| Step | What it looks at |
| --- | --- |
| Choosing the shard | `h % numSubTasks`. With 8 workers, these are the lowest 3 bits. |
| Finding a state in a `Std.HashMap` | The lowest bits of `f ^^^ (f >>> 16)`, where `f` is `h ^^^ (h >>> 32)`. There are more of these bits if the map has more states. |
| Finding a state in a `HAMTMapShard` | Bits 32 to 61 |
| Finding a state in a `TreeMapShard` | Nothing. It compares the states by their order. |

The sequential search always uses a `Std.HashMap`. In a parallel search, each worker also has a `Std.HashSet` of its own, which works in the same way. So `ShardOf` alone cannot make up for a bad hash.

## How Lean computes a hash

These are the `Hashable` instances of Lean 4.36:

| Type | Hash |
| --- | --- |
| `Nat` | The number itself, modulo 2⁶⁴ |
| `Fin n`, `Char`, `UInt8` to `UInt64`, `BitVec n` up to 64 bits | The number itself |
| `Int` | `2 * n`, or `-2 * n - 1` if `n` is negative |
| Enumeration, with `deriving Hashable` | The position of the constructor: 0, 1, 2, … |
| `structure` and other `inductive` types, with `deriving Hashable` | The position of the constructor and the hashes of the fields, combined with `mixHash` |
| `α × β`, `Option α`, `List α`, `Array α` | The hashes of the elements, combined with `mixHash` |
| `String`, `BitVec n` over 64 bits | Mixed |
| `Vector α n`, functions, `Std.HashSet`, `Std.TreeMap` | There is none. You write it. |

`mixHash` makes one hash from two and spreads their bits. The first four rows do not use it, so the hashes of small numbers differ only in their lowest bits.

## When states collide

### The same place in a map

**This happens if a state is just a number.** The table shows how many seconds a search took, first with a `Nat` as the state, and then with the same `Nat` in a structure. The model has 757 901 states, the parallel searches have 8 workers, the fingerprints are hashes (`σₕ := Nat`), and the machine is an Apple M4 Pro.

| The `Nat` has | Sequential | `Std.HashMap` | `HAMTMapShard` | `TreeMapShard` |
| --- | --- | --- | --- | --- |
| one number, counting up from 0 | 0.5 → 0.6 | 0.3 → 0.3 | **over 10** → 0.3 | 0.4 → 0.3 |
| two numbers, 32 bits for each | **5.3** → 1.2 | 0.7 → 0.3 | 0.5 → 0.4 | 0.5 → 0.4 |
| seven numbers, 8 bits for each | **over 10** → 2.3 | **6.1** → 0.5 | 0.9 → 0.6 | 1.0 → 0.6 |
| ten numbers, 4 bits for each | **over 10** → 2.7 | **3.8** → 0.6 | **3.0** → 0.6 | 0.8 → 0.7 |

The second times differ from row to row only because the model takes longer to pack more numbers.

- `HAMTMapShard` does not look at the lowest 32 bits. If all numbers are below 2³², it keeps all states of a shard in one place.
- `Std.HashMap` XORs bits that are 16 or 32 apart. If two numbers `x` and `y` have 16 or 32 bits each, only `x ^^^ y` is left. Numbers without gaps are no problem.
- The shards are uneven if the lowest bits are. If all numbers are multiples of 8, one of 8 shards gets all the states. The hash of a `List` or an `Array` has a mild form of this if its elements have few values: with `Bool` it reaches only 4 of 8 shards, and with `Fin 4` only 2. A search with 8 workers took up to 30% longer.

### The same hash

If the fingerprints are hashes, this makes the search miss states. It happens if

- **a `Nat` has more than 64 bits.** Its hash leaves out the rest. This is easy to overlook if you pack many fields into a `Nat`. A structure around it does not help.
- **your own hash leaves out a part of the state.**
- **your own hash adds up small numbers.** To get the same hash for a set in any order, you can add up the hashes of its elements. But then `{1, 4}` and `{2, 3}` have the same hash. The 65 536 sets of numbers below 16 had only 121 hashes.
- **a state is a number that uses all 64 bits, and `σₕ` is `Nat`.** These fingerprints leave out the highest bit, because a `Nat` that needs it takes more memory. In a structure, the number is fine.

## How to find out

**Let the search count the collisions.** When it is over, it can tell its monitor how the states are spread over the maps. This monitor prints it:

```lean
@[instance_reducible]
def monitor {Sound} : Monitor Unit IO Sound where
  onFinished tables := (tables ()).forM fun table => IO.println (repr table)
```

Put the type of your labels in the place of `Unit`, and pass `(monitor := monitor)` to the search. For two counters below 100, packed into a `Nat` with 16 bits for each, the sequential search prints this:

```
{ keys := 10000, comparisons := 402856, longest := 100 }
```

| Field | What it says | Good |
| --- | --- | --- |
| `keys` | How many states are in the map | About the same for all shards |
| `comparisons` | How many states are compared if each state is looked up once | Less than twice `keys`, also for more states |
| `longest` | How many states are in the fullest place of the map | About 10 or less, also for a million states |

So here a lookup compares 40 states on average. With the same `Nat` in a structure, it is 1.3.

A parallel search prints one line for each shard. It prints nothing if the shards are `TreeMapShard`s, which do not use the hash. If they are `Std.HashMap`s, the last two numbers also get higher with a good hash, because choosing the shard and finding a state then depend on some of the same bits. With 8 workers, a lookup compared 2.0 states for a million states, and 2.9 for four million.

If the fingerprints are hashes, this does not show states with the same hash, because the search takes them for one. The last comparison below does. [LaceTest/HashCollisions.lean](../LaceTest/HashCollisions.lean) has examples of both.

**Or compare two searches:**

- one with twice as many states. If it takes four times as long, states collide in a map.
- one with the state in a structure. If it is much faster, states collided in a map before.
- one with the states as fingerprints and one with hashes, as in [the guide](integration-guide.md#state-or-hash). If the second finds fewer states, some have the same hash.

## How to avoid it

- **Put the state into a structure,** even if it has one field:

  ```lean
  structure State where
    code : UInt64
  deriving DecidableEq, Hashable
  ```

  At run time, this is the same as the `UInt64` alone, so it takes no more memory. It helps with every collision in a map, for lists too, and with both kinds of fingerprints.
- **Give each field of the state a field in the structure,** instead of packing them into a number. If you pack them to save memory and they need more than 64 bits, use a `BitVec` and not a `Nat`.
- **If you write an instance, use all of the state, and mix.** For a `Vector`, `hash v.toArray` does both, and for a function `f` on `Fin n`, `hash (List.ofFn f)`. For a set `s`, mix the hash of each element before you add it: `s.fold (fun h x => h + mixHash 7 (hash x)) 0`. With this, the sets above have 65 536 hashes.
- **If you cannot change the type of the states, write the fingerprint function yourself.** This one mixes their hash once more:

  ```lean
  instance : StateView State Nat where
    view s := (mixHash 7 (hash s) &&& 0x7fffffffffffffff).toNat
  ```

  Pass `(fp := .mk)` to the search. Otherwise it uses the plain hash and ignores your function, without a warning. The mask keeps the number small enough to be stored without extra memory.
- **To be sure that no state is missed, use the states as fingerprints.** You cannot prove that a hash is different for different states, since Lean knows nothing about `mixHash`. A good hash still matters for the speed.
