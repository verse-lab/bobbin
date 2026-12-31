# What is proved and what is trusted

## Proved

[`findReachableThen`](../Lace/Checker.lean) hands each result to its callback together with a proof of [`ResultSound sys result`](../Lace/Core/Result.lean), which says:

| Result | Guarantee |
| --- | --- |
| `foundViolation _ v t` | `t` is an execution of `sys` from an initial state, and `v` is a violation of its last state. If the fingerprint satisfies the condition below, no execution with fewer transitions ends in a state with a violation. |
| `normal _` | If the fingerprint satisfies the condition below, no reachable state has a violation. |
| `cancelled`, `reachedDepthBound _ _` | None. |

The condition is [`System.ViewCongruent`](../Lace/Core/Completeness.lean): if two reachable states have the same fingerprint, then either both have a violation or neither has, and the fingerprints of their successors are the same. The labels of the transitions and the violations themselves can differ. A fingerprint that is injective on the reachable states satisfies the condition, by `System.ViewCongruent.of_injectiveOn`. One that merges symmetric states can satisfy it too.

This covers the sequential and the parallel search, with any number of workers, any `MapShard` instance for the seen set, any `Monitor`, and any `MonadTaskSpawn` instance for starting the workers. The proof uses only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound` (see [Axioms.lean](../LaceTest/Axioms.lean)).

For the parallel search, the proof uses the invariants each worker establishes for its result and holds regardless of the order in which workers finish.

### Termination

A search ends if the reachable states have finitely many fingerprints. They always do with the hashes of `StateFingerprint.ofHash` and `StateFingerprint.ofHashNat`, and with any fingerprint if the system has finitely many reachable states. The loops of the two searches are defined with `partial_fixpoint`, which needs no termination proof. So you can run a search without proving this condition first, and look for violations even in a system where it does not hold. [Termination.lean](../Lace/Termination.lean) and the files it imports prove separately, in three forms, that a search ends when it holds:

| Theorem | Monad | Guarantee |
| --- | --- | --- |
| `breadthFirstSearchSequential.loop_initial_eq_repeat`, `breadthFirstSearchParallel.loop_eq_repeat` | Any | The loop equals its own body nested `L.length + 2` times around any function `g`, where the list `L` has the fingerprints of all reachable states. So its recursion always ends before it gets to `g`. |
| `findReachableThen_eq_finish` | `Option`, where a search that never ends is `none` | With the default monitor, the search calls `finish` with a `foundViolation` or `normal` result. |
| `findReachableThen_order_irrel` | Any, for use with `IO` | The search has the same value whatever value Lean's logic gives to a loop that never ends. |

The theorems for any monad hold with any `Monitor`. They do not say which result the search ends with, and take for granted that the callbacks of the monitor, `finish` and every wait for a worker return. The number `L.length + 2` bounds the calls of a loop, not the time or the memory of a search: with hashes, there can be up to 2⁶⁴ states to visit.

## Up to you

When applying these guarantees to your intended model, you are responsible for checking the conditions that depend on what you supply to Lace.

- **The system.** The guarantees are about the `System` you supply. Its `initStates` defines the initial states, and `expand` defines each state's successors and violations. How the result applies to your intended model depends on how faithfully those definitions capture it.
- **The fingerprint.** If two distinct reachable states share a fingerprint, the search may skip one and miss a reachable violation, or a shorter trace to one. A `normal` result means the search finished without finding a violation. To use it to rule out violations in all reachable states, or to know that a reported trace is a shortest one, establish that the chosen fingerprint is injective on those states, or that it satisfies `System.ViewCongruent`. This also applies to the hash-derived fingerprints from `StateFingerprint.ofHash` and `StateFingerprint.ofHashNat`. [ModelCheckNormalResult.lean](../LaceTest/ModelCheckNormalResult.lean) shows how to prove injectivity using the state itself as the fingerprint, and [ViewCongruent.lean](../LaceTest/ViewCongruent.lean) has a fingerprint that merges symmetric states. A `foundViolation` result still comes with a valid trace to the reported violation in the supplied `System`.
- **Foreign code.** If `expand` or an instance you pass runs code behind `extern` or `implemented_by`, that code has to agree with its Lean definition and be safe to call from several threads at once.

## Trusted

- **Lean's kernel**, and the definitions that state the guarantee: [`System.reachable`](../Lace/Core/System.lean), [`Trace.isValid`, `Trace.length`](../Lace/Core/Trace.lean), [`System.ViewCongruent`](../Lace/Core/Completeness.lean) and [`ResultSound`](../Lace/Core/Result.lean). They are about 30 lines in all. `findReachableThen_eq_finish` also uses `Result.isConclusive`, from [Core/Termination.lean](../Lace/Core/Termination.lean), which holds for `foundViolation` and `normal`. The theorems about the loops use `bodyOf` from the same file, which reads the body of a loop off its definition.
- **Lean's compiler and runtime.** Running Lace relies on Lean's code generation, its interpreter when used, and the runtime's native implementations of numbers, arrays and tasks. Native builds through Lean's C backend also rely on the C compiler to translate the generated C correctly.
- **One unsafe function of Lace**, [`VectorUSize.umodify`](../Lace/Util/VectorUSize.lean), which only the parallel search uses. At run time, `implemented_by` replaces it with a version that updates the array in place, and nothing proves that the two agree. The unsafe implementation follows Lean's `Array.modifyMUnsafe`, which backs `Array.modify` through `Array.modifyM`. `Vector.modify` in [Lace/Util/VectorModify.lean](../Lace/Util/VectorModify.lean) relies on the same technique. The searches do not call it, so it counts only if your code does. 
  
  The [runtime override audit](../LaceTest/TrustAudit.lean) checks for runtime overrides outside Lean's core libraries in the sequential search and in searches using `Std.HashMap`, `TreeMapShard`, and `HAMTMapShard`.

## Not proved

- **Statistics.** Relating the state counts in results and the statistics passed to `Monitor.onProgress` to the supplied `System` requires separate proofs, for example that the count in a `normal` result equals the number of reachable states when the fingerprint is injective on those states.
