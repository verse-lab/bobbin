# Performance hints

The numbers here are from small synthetic models on an Apple M4 Pro, most of them with a million states. Measure your own.

- **Compile the search for your types.** Lean specializes the search where its types become concrete. Put a function that calls it with concrete types into an executable, or into a library with `precompileLibrary = true`. Otherwise `#eval` interprets the search, which was 20 to 170 times slower. Do not mark that function `@[specialize]`: Lean then leaves the specialization to its callers, and they do it only if the function has an instance or function parameter. Without one, the search stays generic, and [Lean does not warn you](https://github.com/leanprover/lean4/issues/17700). That was two to three times slower, and in `IO` the sequential search ran out of stack between 500 000 and a million states.
- **For one thread, use the sequential search.** A parallel search with one worker took twice as long.
- **If more workers make it slower, mark the model as persistent.** If you read the model at run time, `expand` keeps a reference to it. So all workers share the model, and they slow each other down when they update its reference counts. The sequential search took 1.0 s, and 8 workers took 2.4 s. With this line before you build the `System`, they took 0.7 s:

  ```lean
  let model ← unsafe Runtime.markPersistent model
  ```

  **This function is `unsafe` only for now.** In Lean 4.36, no other thread may use the model during the call. [Lean 4.39](https://github.com/leanprover/lean4/pull/16782) will allow that and make the function safe. If the `unsafe` does not bother you, you can use it already, in a compiled program and before the search starts. The model is never freed.
- **If a parallel search is slow only sometimes, start its threads first.** For a new task, Lean starts another thread only if none is idle, [no matter how many tasks are waiting](https://github.com/leanprover/lean4/issues/17184). So a search may begin with fewer threads than `numSubTasks`, and narrow layers rarely add the missing ones. With 8 sub-tasks this happened in 6% of the runs and cost at most 3% of the time. With 14 sub-tasks on 14 cores it happened in 16%, and some of these runs took 13 to 47% longer. If the layers are narrow and `expand` is slow, every layer can take twice as long. To avoid this, copy [`ensureWorkers`](https://github.com/leanprover/lean4/issues/17184#issuecomment-8290058935) into your program and call `ensureWorkers n` once at the start of `main`, where `n` is your `numSubTasks`. That takes less than a millisecond. Once the issue is fixed in Lean, you can remove it.
- **Exit without freeing the memory.** When a search is over, Lean frees what Lace has stored, one object after the other, as their reference counts drop to zero. A program that is about to end can skip this, because the OS takes back its memory anyway. For ten million states, this saved 1.5 s after a search of 11 s:

  ```lean
  findReachableThen … fun result _ => do
    IO.println (report result)
    IO.Process.exit 0
  ```

  The exit has to be inside this function, because Lace frees its data as soon as the function returns. In `#eval` it would end Lean itself, so [LaceTest/Frontend.lean](../LaceTest/Frontend.lean) does not use it.
- **Choose the map by the shape of the model.** `ShardOf` is the type of map in which a parallel search keeps what it has seen. Start with `TreeMapShard σₕ` if the fingerprints are hashes, and with `HAMTMapShard σₕ` if they are the states themselves, since it needs no order on them. The times are with 8 workers:

  | `ShardOf` | What it needs | A million states in 21 layers | 490 000 states in 701 layers |
  | --- | --- | --- | --- |
  | `TreeMapShard σₕ` | A lawful order: `Ord`, `Std.TransOrd`, `Std.LawfulBEqOrd` | 1.1 s | 0.5 s |
  | `HAMTMapShard σₕ` | A good hash. With small numbers as fingerprints it was 100 times slower. | 1.0 s | 0.4 s |
  | `fun V => Std.HashMap σₕ V` | Few layers | 0.9 s | 1.8 s |

  A `Std.HashMap` keeps its buckets in one array, and Lean never updates an array in place once several threads can reach it. So each layer copies the whole array, even if it adds only a few states. With four times the states in twice as many layers, the search took six times as long, and five times as long as with a tree. The other two maps are trees, and a layer copies only the nodes it changes.
- **Check the hash of your states.** If a state is just a number, or if you wrote its `Hashable` instance yourself, states can collide in the maps. This can slow down every search, the sequential one too. [about-fingerprint.md](about-fingerprint.md) says how to find out and what to do.
- **Stay within the memory of the machine.** Lace currently keeps everything in memory, and if that is more than the machine has, the OS keeps swapping pages to disk and back, which slows the search down drastically. `TreeMapShard` takes the least memory of the three maps, up to a third less than `Std.HashMap`.
