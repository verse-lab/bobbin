# Lace

Lace is a Lean 4 library for formally verified multithreaded breadth-first search in explicit-state model checking. It works with any system given by its initial states and a function that expands a state into its successors and violations. The proofs cover both the sequential and the multithreaded implementations, including how the search divides the work among workers and merges their results.

Each result comes with a proof:

- A violation is reported with a trace from an initial state to a state that has it. No shorter trace leads to a violation, provided that the fingerprint satisfies a certain condition.
- If the search explores everything without finding one, no reachable state has a violation, under the same condition.

Injectivity on reachable states suffices to meet this condition. [docs/specifying-the-search.md](docs/specifying-the-search.md) gives the full condition and says exactly what is proved, and [docs/trusted.md](docs/trusted.md) says what you still have to trust.

## A Quick Look

```lean
import Lace
open Lace

/-- A counter modulo 9. Reaching 7 is a violation. -/
def counter : System Nat Unit String where
  initStates := [0]
  expand s := ⟨[((), (s + 1) % 9)], if s = 7 then ["seven"] else []⟩

-- Up to 4 workers; `none` instead of `some …` runs the sequential search.
#eval findReachableThen (m := IO) (σₕ := Nat) (ShardOf := TreeMapShard Nat)
  (monitor := {}) (opts := {}) counter (some { numSubTasks := 4 })
  fun result _proof => IO.println (repr result)
```

[docs/what-to-expect.md](docs/what-to-expect.md) describes how a search behaves, what its results and numbers mean, and what you can set. [docs/integration-guide.md](docs/integration-guide.md) explains how to build a model checker for your own language on top of Lace.

`lake build` builds the library, and `lake test` runs the tests.

## Lace and Veil

Lace began as the search engine of [Veil](https://github.com/verse-lab/veil)'s explicit-state model checker. It is now a standalone library with no dependency on Veil.

Veil handles state representation and code extraction for its models. It supplies Lace with the initial states and the `expand` function. Lace explores the state space and reconstructs a counterexample trace if it finds a violation.
