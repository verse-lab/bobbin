# What to expect from Lace

This page describes a search from the outside: what it does, which results it can give, what its numbers mean, and what you can set. The [integration guide](integration-guide.md) says how to connect your own language, and [specifying-the-search.md](specifying-the-search.md) has the exact statements that are proved.

## What a search does

You give Lace a system: its initial states, and a function `expand` that gives the violations of a state and the transitions from it. Lace *visits* the states that can be reached, the nearest first. To visit a state is to look for violations in it, and then to note where its transitions lead. The *depth* of a state is the smallest number of transitions that leads to it. The search finishes each depth before it starts the next.

This system is the example for the whole page. It starts from 1 and can add one or double, up to 6:

```lean
def numbers : System Nat String String where
  initStates := [1]
  expand s := ⟨[("inc", s + 1), ("double", 2 * s)].filter (·.2 ≤ 6), []⟩
```

| Depth | States | Transitions from them |
| --- | --- | --- |
| 0 | 1 | `inc` and `double`, both to 2 |
| 1 | 2 | `inc` to 3, `double` to 4 |
| 2 | 3, 4 | `inc` from 3 to 4 and from 4 to 5, `double` from 3 to 6 |
| 3 | 5, 6 | `inc` from 5 to 6 |

- **Each state is visited once.** A transition to a state that the search has already seen is counted, and nothing else happens.
- **Two states are the same if their fingerprints are.** The fingerprint is the state itself or a hash of it, [as you choose](integration-guide.md#state-or-hash).
- **Only `expand` decides what a violation is.** A state without transitions is fine, unless `expand` calls it a deadlock.
- **The first violation ends the search.** To see the next one, fix the first and search again.
- **A search can go on for ever.** If infinitely many states can be reached and none has a violation, it runs until you stop it or the memory is full.
- **Everything is in memory, and nothing is saved.** You can stop a search, but not continue it later.

## The four results

| Result | When | What you know |
| --- | --- | --- |
| `foundViolation` | The search has come to a state with a violation. | The violation is real. You get a trace that leads to it, and no shorter trace leads to any violation. |
| `normal` | It has visited all states that can be reached. | None of them has a violation. |
| `reachedDepthBound n` | You have set `maxDepth := some n`, and it has visited the states at depth `n`. | No state at a smaller depth has a violation. At depth `n`, this holds for the violations [`checkAtBound`](#what-you-can-set) looks for (all by default). |
| `cancelled` | Your monitor has stopped it. | No state at a smaller depth than in the last report has a violation. |

If the fingerprints are hashes, a violation is still real. The rest holds unless two states have the same hash, which is [unlikely with a good one](integration-guide.md#state-or-hash).

A search with a bound ends with `normal` if no state is as deep as the bound. The example has states up to depth 3, so `some 4` gives `normal`. But `some 3` gives `reachedDepthBound 3`, since the search does not check whether anything comes after depth 3.

## What the numbers mean

`normal` and `reachedDepthBound` come with statistics. For the other results, take those of the last [report](#watching-and-stopping-a-search).

| Number | What it is | At the end of the example |
| --- | --- | --- |
| `depth` | How deep the search has got. It has visited all states at smaller depths. | 3 |
| `statesFound` | The initial states and all transitions from the states it has visited, wherever they lead | 9, which is 1 + 8 |
| `distinctStates` | The states it has seen, each counted once | 6 |
| `queue` | The states it has seen but not visited yet | 0 |
| `actionStats`, for each label: | | |
| `statesGenerated` | The transitions with this label | `inc` 5, `double` 3 |
| `distinctStates` | The states that it saw first by a transition with this label | `inc` 3, `double` 2 |

- **The labels add up.** `statesFound` is the number of initial states plus all `statesGenerated`. The `distinctStates` of the search is the number of different initial states plus the `distinctStates` of all labels.
- **A state counts for one label only,** even if transitions with several labels lead to it. Here 2 counts for `inc`, which comes first in the list. A label without transitions can be missing.
- **A bound cuts off transitions.** The states at the bound count as seen and visited, but the search does not follow their transitions. With `maxDepth := some 2`, the example ends with `statesFound` 5 and `distinctStates` 4.
- **After a violation, only `depth` is easy to read.** It is the number of transitions in the trace. In a parallel search, the worker that finds the violation skips the rest of its states, and the others finish theirs. `queue` leaves out the states that were skipped.

The parallel search reports its numbers after each depth, and the sequential one after the first state of each depth. In the example, `statesFound`, `distinctStates` and `queue` go like this:

| `depth` | Parallel | Sequential |
| --- | --- | --- |
| 0 | 3, 2, 1 | 3, 2, 1 |
| 1 | 5, 4, 2 | 5, 4, 2 |
| 2 | 8, 6, 2 | 7, 5, 2 |
| 3 | 9, 6, 0 | 8, 6, 1 |
| 3, at the end | 9, 6, 0 | 9, 6, 0 |

Nobody knows the total in advance. As long as the queue grows from depth to depth, there is no telling how long the search will take. It is over when the queue is empty.

## Searching again

Suppose you search the same system twice and neither search is cancelled. The comparisons below hold if different reachable states have different fingerprints. If states share a fingerprint, see [the conditions for each result](specifying-the-search.md#the-result).

Changing the number of workers or switching between sequential and parallel search gives the same kind of result. For `foundViolation`, the trace has the same length. For `normal`, `depth` and `distinctStates` stay the same.

If you change the depth bound, here is what to expect with the default [`checkAtBound`](#what-you-can-set).

| Result so far | With `maxDepth := some n`, a search ends with |
| --- | --- |
| `normal`, at `depth` `d` | `normal` if `n > d`, otherwise `reachedDepthBound n` |
| `foundViolation`, with a trace of `d` transitions | `foundViolation` if `n ≥ d`, otherwise `reachedDepthBound n` |
| `reachedDepthBound m` | `reachedDepthBound n` if `n ≤ m`, otherwise anything |

If your own `checkAtBound` skips the violation at depth `d`, a search with `n = d` can end with `reachedDepthBound n`.

### What can still differ

Two searches with the same arguments give the same result and the same numbers. If you change how the work is divided, the following can differ.

- which violation is reported, and which trace, if several are equally short
- for `normal` and `reachedDepthBound`, the `distinctStates` of each label, but not their sum
- after a violation, all numbers but `depth`
- the reports on the way

If two states have the same hash and you use it as their fingerprint, one search can miss a violation that another finds. Giving [symmetric states](specifying-the-search.md#the-statistics) the same fingerprint can preserve the guarantees about violations even when one search ends with `normal` and another with `reachedDepthBound`.

## What you can set

| Setting | Default | What it does |
| --- | --- | --- |
| `maxDepth`, in `opts` | `none` | The search visits no state deeper than this. |
| `checkAtBound`, in the system | All violations | What the search looks for in the states at depth `maxDepth`, and so what `reachedDepthBound` rules out there. TLC, for example, does not look for deadlocks there. |
| `σₕ` and `fp` | | The fingerprint: which states count as the same |
| `none` or `some { … }` | | The sequential search, or the parallel one with the next two settings |
| `numSubTasks` | 4 | How many workers share the states at each depth. No more of them run at once than Lean has threads: one for each core, or in a compiled program as many as the environment variable `LEAN_NUM_THREADS` says. |
| `thresholdToParallel` | 20 | If a depth has fewer states than this, one worker visits them all. |
| `ShardOf` | | The type of map in which the parallel search keeps what it has seen. The sequential search ignores it. [How to choose](performance-hints.md) |
| `monitor` | `{}` | Shows the progress and can stop the search. By default it does neither. |

The first three settings decide what a search looks at, and the monitor when it gives up. The others change only its speed, its memory, and [what can still differ](#what-can-still-differ).

## Watching and stopping a search

The search calls the functions of your [`Monitor`](../Lace/Core/Monitor.lean) at these times:

| Function | Sequential search | Parallel search |
| --- | --- | --- |
| `onProgress` | After the first state of each depth, once a minute, and at the end | After each depth, and at the end |
| `shouldStop` | After the first state, and then once a minute | After depth 0, and then after a depth if a second has passed |
| `onViolation` | When a violation has ended the search | The same |
| `onFinished` | Once, after the last report. It can tell you [how well the states are spread](about-fingerprint.md#how-to-find-out) over the maps. | The same |

- **Stopping takes a while.** The parallel search always finishes the depth it is at, however long that takes. To stop the sequential search sooner, let its clock run faster. With `now := return 60 * (← IO.monoMsNow)`, it asks once a second.
- **The search waits for your functions.** They run in the thread that started it, so keep them short.
- **A violation comes first.** If a violation and a request to stop meet, the result is `foundViolation`.
- **An exception in one of them ends the search** without a result.
