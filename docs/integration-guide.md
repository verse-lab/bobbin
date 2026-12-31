# Integrating Lace into a frontend

Your users write *models*, in your own language. Lace searches a `System`: a list of initial states, and a function `expand` that gives the successors of a state and lists what is wrong with it. An adapter connects the two: it turns a model into a `System`, and the result of the search into an answer about the model.

**Start with [LaceTest/Frontend.lean](../LaceTest/Frontend.lean).** It builds a checker for a small language and explains each part. This page has the setup and what goes beyond that example.

## Setup

Require Lace in your `lakefile.toml`, and use the Lean version in its [lean-toolchain](../lean-toolchain).

```toml
[[require]]
name = "Lace"
git = "https://github.com/verse-lab/lace.git"
rev = "<commit>"
```

Then `import Lace`. A `module` that runs a search while Lean checks the file, for example with `#eval`, also needs `meta import Lace`.

## What the example does not have

| In your model | In the `System` |
| --- | --- |
| Failed assertion, property of a step | A violation of the state before the step. The trace ends there, so put the step into the violation. |
| Feature that your evaluator does not support | A violation, like an evaluation error in the example. |
| State constraint | Drop the states outside it from `initStates` and `succs`. Tell your users whether dropped states are still checked, and whether a state that loses all its successors is a deadlock. |
| Constants, assumptions | Fill them in and check them before you build the `System`. |

## What to watch

- **Only one violation is reported.** The search stops at the first state it finds that has any, and reports the first in the list. To report several, put them into one violation. If several states at the same depth have one, the number of workers can change which state is reported.
- **`expand` depends on the state and nothing else.** Lace calls it from several threads at once, and again to rebuild a trace. A random choice, or a look at the states visited so far, does not fit.
- **Equal states must be equal in Lean.** If a state stores a set as an unsorted list, the search takes each order for a different state.
- **Labels should be few.** They need `BEq` and `Hashable`, and Lace counts the steps of each. In our measurements 1000 labels made no difference, but 100 000 made a search with 8 workers 3.6 times slower. Use the name of the action, and leave out arguments with many values.
- **Proofs about the adapter need an evaluator without `partial def`.** Lean cannot prove anything about what a `partial def` computes.
- **Test the adapter** on models whose results you know, at least one for each kind of violation, and compare the number of states.

## State or hash

The search tells states apart by their fingerprints. The example uses the states themselves. A hash takes less memory and proves less:

| | The state itself | A 63-bit hash of the state |
| --- | --- | --- |
| `σₕ` | `σ` | `Nat`, or `UInt64`, which takes more memory |
| What it needs | `DecidableEq σ`, `Hashable σ`, and `instance : StateView σ σ := ⟨id⟩` | `Hashable σ` |
| What a search without violations proves | No reachable state has a violation. | The same, unless two reachable states have the same hash. Say so in your report. |
| What it stores for each state | The state | A number |

A reported violation is real in both cases, and its trace is a shortest one unless two reachable states have the same hash. If the hash behaves like a random function, the chance that any two of a hundred million states share one is about 1 in 2000. A hash that ignores part of the state makes the search skip states.

If `σ` is `Nat` itself, then `σₕ := Nat` selects the hash. Add `(fp := .mk)` to use the state.

## Make it fast

The numbers here are from small synthetic models on an Apple M4 Pro, most of them with a million states. Measure your own.

- **Compile the search for your types.** Lean specializes the search where its types become concrete. Put a function that calls it with concrete types into an executable, or into a library with `precompileLibrary = true`. Otherwise `#eval` interprets the search, which was 20 to 170 times slower. Do not mark that function `@[specialize]`: Lean then leaves the specialization to its callers, and they do it only if the function has an instance or function parameter. Without one, the search stays generic, and [Lean does not warn you](https://github.com/leanprover/lean4/issues/17700). That was two to three times slower, and in `IO` the sequential search ran out of stack between 500 000 and a million states.
- **For one thread, use the sequential search.** A parallel search with one worker took twice as long.
- **If more workers make it slower, mark the model as persistent.** If you read the model at run time, `expand` keeps a reference to it. So all workers share the model, and they slow each other down when they update its reference counts. The sequential search took 1.0 s, and 8 workers took 2.4 s. With this line before you build the `System`, they took 0.7 s:

  ```lean
  let model ← unsafe Runtime.markPersistent model
  ```

  **This function is `unsafe` only for now.** In Lean 4.36, no other thread may use the model during the call. [Lean 4.39](https://github.com/leanprover/lean4/pull/16782) will allow that and make the function safe. If the `unsafe` does not bother you, you can use it already, in a compiled program and before the search starts. The model is never freed.
- **Exit without freeing the memory.** When a search is over, Lean frees what Lace has stored, one object after the other, as their reference counts drop to zero. A program that is about to end can skip this, because the OS takes back its memory anyway. For ten million states, this saved 1.5 s after a search of 11 s:

  ```lean
  findReachableThen … fun result _ => do
    IO.println (report result)
    IO.Process.exit 0
  ```

  The exit has to be inside this function, because Lace frees its data as soon as the function returns. In `#eval` it would end Lean itself, so [LaceTest/Frontend.lean](../LaceTest/Frontend.lean) does not use it.
- **To save memory, change the map.** Memory also matters for speed. Lace currently keeps everything in memory, and if that is more than the machine has, the OS keeps swapping pages to disk and back, which slows the search down drastically. Start with `ShardOf := fun V => Std.HashMap σₕ V`. With `TreeMapShard σₕ`, a parallel search took a fifth to a third less memory, and up to a third more time. `HAMTMapShard σₕ` needs fingerprints that are spread out like hashes. With small numbers it was 100 times slower.

## What Lace does not do

- **Liveness and fairness.** Lace checks states, not infinite executions. [Lasso](https://github.com/verse-lab/Lasso), a verified LTL model checker in Lean, checks those.
- **Bounds.** The search may never end if infinitely many states are reachable. `SearchOptions.maxDepth` is not supported yet, so bound the model with a state constraint.
- **Reductions.** Lace does not look for symmetric states, but you can give them the same fingerprint, for example by sorting identical processes. The guarantee then takes a proof that states with the same fingerprint behave alike, as in [LaceTest/ViewCongruent.lean](../LaceTest/ViewCongruent.lean). If `expand` leaves out states instead, the guarantee covers only what is left. That nothing is lost is for you to prove.

## See also

- [trusted.md](trusted.md) says exactly what Lace proves and what you have to trust.
- [use-case.md](use-case.md) shows how to get a theorem from a search instead of a report.
