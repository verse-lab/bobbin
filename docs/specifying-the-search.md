# Specifying the search

Lace proves statements about the `System` you supply. This page says what they are and where you get the proofs. [trusted.md](trusted.md) says what you have to trust.

| Statement | Where you get the proof |
| --- | --- |
| [`ResultSound sys result opts`](#the-result) | The last argument of [`findReachableThen`](../Lace/Checker.lean) gets it with the result. |
| [`ReportSound σₕ sys opts stats`](#the-statistics) | [`Monitor.onProgress`](../Lace/Core/Monitor.lean) gets it with every report. |
| [The search ends](#termination) | Theorems in [Termination.lean](../Lace/Termination.lean) and the files it imports |

## The condition on the fingerprint

A search tells states apart by their fingerprints, and expands one state for each. So some statements need a condition, [`sys.ViewWithin σₕ R`](../Lace/Core/Completeness.lean). Here `σₕ` is the type of the fingerprints, and `R` is a relation between states that you choose: `R s t` means that it is enough to expand `t` instead of `s`. The condition has four parts:

- `of_view`: reachable states with the same fingerprint are related.
- `trans`: `R` is transitive.
- `viol`: if `s` and `t` are reachable and related, and `s` has a violation, then so does `t`.
- `step`: if `s` and `t` are reachable and related, then every successor of `s` is related to a successor of `t`.

The labels of the transitions and the violations themselves can differ. For a [`.reachedDepthBound` result](#the-result), the condition only has to hold for the states within the bound. For an example, see [DepthBound.lean](../LaceTest/DepthBound.lean).

Below, `h_view` is a proof of this condition. It depends on the fingerprint:

| Fingerprint | Proof |
| --- | --- |
| The state itself | `.of_injectiveOn fun _ _ _ _ h => h` |
| Injective on the reachable states | `.of_injectiveOn h_inj`, where `h_inj` says so |
| The same only for symmetric states | You show it for your system, as in [Symmetry.lean](../LaceTest/Symmetry.lean). `R` says that the two states are symmetric. |
| A hash | Usually there is none, since Lean knows nothing about `mixHash`. |

In the first two rows, `R` says that the two states have the same fingerprint, and Lean fills it in. With this `R`, the condition is also called `sys.ViewCongruent σₕ`.

It does no harm if some symmetric states keep different fingerprints, for example because you sort the processes by only a part of their state. The search then expands more states than it needs to, but what it proves about violations is the same.

## The result

Match on the result and use its proof, here `sound`:

```lean
findReachableThen (σₕ := σ) (ShardOf := HAMTMapShard σ) (monitor := {}) (opts := {}) sys cfg fun
  | .foundViolation _ v t, sound => …
  | .normal stats, sound => …
  | .reachedDepthBound bound stats, sound => …
  | .cancelled, _ => …
```

| Result | Proof | What it says |
| --- | --- | --- |
| `.foundViolation _ v t` | `sound.1` | `t` is an execution of `sys` from an initial state. |
| | `sound.2.1` | `v` is a violation of its last state. |
| | `sound.2.2.1 h_view` | No execution with fewer transitions ends in a state with a violation. |
| | `sound.2.2.2` | `t` has no more transitions than the depth bound, if there is one. If it has exactly as many, `v` is one of the violations that `sys.checkAtBound` finds in its last state. |
| `.normal stats` | `sound.violations_eq_nil h_view` | No reachable state has a violation. |
| | `sound.1` | `stats.depth` is below the depth bound, if there is one. |
| `.reachedDepthBound bound stats` | `sound.1 h_view` | `sys.checkAtBound` finds no violation in any state that is reachable in at most `bound` transitions. |
| | `sound.2.1 h_view` | No state reachable in fewer than `bound` transitions has a violation. |
| | `sound.2.2` | `bound` is the depth bound of the search and equal to `stats.depth`, `stats.queue` is `0`, and `stats` has the properties of [every report](#the-statistics). |
| `.cancelled` | None | |

A search with a depth bound, such as `(opts := { maxDepth := some 10 })`, returns `.reachedDepthBound` if it has got to this depth without a violation, and `.normal` if nothing was left to explore before. It does not go on from the states at the bound, and checks them with `sys.checkAtBound`, which by default finds all violations.

For this result, `h_view` is a proof of `sys.ViewWithin σₕ R (sys.reachableIn (· ≤ bound))` in `sound.2.1`, and in `sound.1` of the same with `sys.checkAtBound` as another argument. `.of_injectiveOn` proves both. If `h` proves the condition for all reachable states, then `h.mono fun _ h => h.reachable` proves it for those within the bound.

Two searches of `sys` with the same options cannot end in different ways, unless one is cancelled. These theorems say what the proof `sound` of one result rules out for the other:

| Result | Theorem | What it rules out |
| --- | --- | --- |
| `.normal` | `sound.normal_foundViolation_incompatible h_view` | `.foundViolation`, even with other options |
| | `sound.normal_reachedDepthBound_incompatible h` | `.reachedDepthBound`. Here `h` has to prove `sys.ViewCongruent σₕ`. |
| `.reachedDepthBound` | `sound.reachedDepthBound_foundViolation_incompatible h_view h_check` | `.foundViolation`. The arguments are those of `sound.2.1` and `sound.1`. |

[use-case.md](use-case.md) shows how to turn a search into a theorem.

## The statistics

Every report comes with a proof, whether the search still runs, has ended or was cancelled:

```lean
@[instance_reducible]
def monitor (sys : System σ κ ν) : Monitor κ IO (ReportSound σₕ sys) where
  onProgress stats sound := …
```

For a search with options `opts`, the type is `Monitor κ IO (ReportSound σₕ sys opts)`.

The proof says that the search has seen two lists of reachable states, all with different fingerprints: `expanded`, in which it has found no violation, and `pending`. Every initial state and every successor of a state in `expanded` has the fingerprint of a state in one of the lists. With a depth bound, all states in the lists are within it. About `stats` it says:

| Field | What is proved |
| --- | --- |
| `distinctStates` | It is the number of states in both lists. |
| `queue` | It is the number of states in `pending`. It can be smaller if one of these has a violation, or if `depth` is the depth bound, where states leave the queue without being expanded. |
| `depth` | With `h_view`, every state reachable in fewer than `depth` transitions is related by `R` to a state in `expanded`. Every state in `expanded` is reachable in at most `depth` transitions. If `h_view` proves `sys.ViewCongruent σₕ` and `depth` is not `0`, the search has seen a fingerprint that it takes at least `depth` transitions to get to. |
| `statesFound`, `actionStats` | Nothing |

So `sound.violations_eq_nil h_view` says that no state reachable in fewer than `stats.depth` transitions has a violation, even if you stop the search early. `searchTo` in [ReportedStats.lean](../LaceTest/ReportedStats.lean) uses this.

The same is proved of the `stats` in a normal result, where nothing is pending. `obtain ⟨_, reps, h⟩ := sound` gives you the expanded states `reps`, and `h` says how many states are reachable, as in [ModelCheckNormalResult.lean](../LaceTest/ModelCheckNormalResult.lean):

| Proof | What it says |
| --- | --- |
| `h.length_le` | There are at least `stats.distinctStates` reachable states. |
| `h.exists_rep h_view` | Every reachable state is related by `R` to a state in `reps`. |
| `h.mem_map_view_iff h_view` | `reps` have the fingerprints of all reachable states and no others. So `stats.distinctStates` is the number of these fingerprints. |
| `h.expanded_depth`, `h.depth_reached h_view` | `stats.depth` is the number of transitions that it takes to get to the farthest of these fingerprints. |
| `h.mem_iff h_inj` | `reps` are exactly the reachable states. So `stats.distinctStates` is their number. |

`h.mem_map_view_iff` and `h.depth_reached` need the special case `sys.ViewCongruent σₕ`. [ViewCongruent.lean](../LaceTest/ViewCongruent.lean) has an example with symmetric states. If the condition only holds with another `R`, the number of states can depend on the order in which the search finds them, and so on the number of workers. So can the depth, and whether a search with a depth bound ends with `.normal` or with `.reachedDepthBound`.

In a `.reachedDepthBound` result, `pending` has the states at the bound, which the search has checked but not expanded. From what is proved of its `stats`, [DepthBound.lean](../LaceTest/DepthBound.lean) concludes that `stats.distinctStates` is the number of states within the bound, if the fingerprint is the state itself.

## Termination

A search ends if the states that it can see have finitely many fingerprints, [`sys.HasFiniteReachableFingerprints σₕ opts`](../Lace/Core/Termination.lean). Without a depth bound, it can see all reachable states. The condition then holds for the hashes of `StateFingerprint.ofHash` and `StateFingerprint.ofHashNat`, and for any fingerprint if finitely many states are reachable. With a depth bound, it always holds, by `.of_maxDepth rfl`, even if infinitely many states are reachable. You can run a search without proving the condition, and find violations even in a system where it does not hold. These theorems need it:

| Theorem | Monad | What it says |
| --- | --- | --- |
| `findReachableThen_eq_finish` | `Option`, where a search that never ends is `none` | With the default monitor, the search calls `finish` with a `.foundViolation` or `.normal` result, or with `.reachedDepthBound` if it has a depth bound. |
| `breadthFirstSearchSequential.loop_initial_eq_repeat`, `breadthFirstSearchParallel.loop_eq_repeat` | Any | The loop equals its own body nested `L.length + 2` times around any function `g`, where the list `L` has the fingerprints of all states that the search can see. So its recursion always ends before it gets to `g`. |
| `findReachableThen_order_irrel` | Any, for use with `IO` | The search has the same value whatever value Lean's logic gives to a loop that never ends. |

The theorems for any monad hold with any `Monitor`. They do not say which result the search ends with, and take for granted that the callbacks of the monitor, `finish` and every wait for a worker return. They bound the calls of a loop, not the time or the memory of a search: with hashes, there can be up to 2⁶⁴ states to visit.

## The definitions

Apart from data types such as `System` and `Trace`, the statements use these definitions, about 75 lines in all: [`List.loop`, `Enumerable`](../Lace/Util/Enumerable.lean), [`System.succs`, `System.reachable`](../Lace/Core/System.lean), [`Trace.lastState`, `Trace.isValid`, `Trace.length`, `System.reachableIn`](../Lace/Core/Trace.lean), [`System.ViewWithin`, `System.ViewCongruent`](../Lace/Core/Completeness.lean), [`Explored`](../Lace/Core/Explored.lean), [`SearchOptions.atBound`](../Lace/Core/Basic.lean), [`SearchStats.Sound`, `ReportSound`](../Lace/Core/SearchStats.lean) and [`ResultSound`](../Lace/Core/Result.lean). Those about termination also use `System.inSearchScope`, `System.HasFiniteReachableFingerprints`, `Result.isConclusive` and `bodyOf`, the body of a loop, from [Core/Termination.lean](../Lace/Core/Termination.lean).

`sys.succs s` lists the successors of `s` with their labels. If `expand` gives them as a `List`, it is that list, by `rfl`. For any other type, it is the `toList` of its `Enumerable` instance, which also proves that the search goes through the same successors in the same order.
