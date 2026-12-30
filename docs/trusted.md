# What is proved and what is trusted

## Proved

[`findReachableThen`](../Lace/Checker.lean) hands each result to its callback together with a proof of [`ResultSound sys result`](../Lace/Core/Result.lean), which says:

| Result | Guarantee |
| --- | --- |
| `foundViolation _ v t` | `t` is an execution of `sys` from an initial state, and `v` is a violation of its last state. |
| `normal _` | No reachable state has a violation, if the fingerprint is injective on the reachable states. |
| `cancelled`, `reachedDepthBound _ _` | None. |

This covers the sequential and the parallel search, with any number of workers, any `MapShard` instance for the seen set, any `Monitor`, and any `MonadTaskSpawn` instance for starting the workers. The proof uses only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound` (see [Axioms.lean](../LaceTest/Axioms.lean)).

For the parallel search, the proof uses the invariants each worker establishes for its result and holds regardless of the order in which workers finish.

## Up to you

When applying these guarantees to your intended model, you are responsible for checking the conditions that depend on what you supply to Lace.

- **The system.** The guarantees are about the `System` you supply. Its `initStates` defines the initial states, and `expand` defines each state's successors and violations. How the result applies to your intended model depends on how faithfully those definitions capture it.
- **The fingerprint.** If two distinct reachable states share a fingerprint, the search may skip one and miss a reachable violation. A `normal` result means the search finished without finding a violation. To use it to rule out violations in all reachable states, establish that the chosen fingerprint is injective on those states. This also applies to the hash-derived fingerprints from `StateFingerprint.ofHash` and `StateFingerprint.ofHashNat`. [ModelCheckNormalResult.lean](../LaceTest/ModelCheckNormalResult.lean) shows how to prove injectivity using the state itself as the fingerprint. A `foundViolation` result still comes with a valid trace to the reported violation in the supplied `System`.
- **Foreign code.** If `expand` or an instance you pass runs code behind `extern` or `implemented_by`, that code has to agree with its Lean definition and be safe to call from several threads at once.

## Trusted

- **Lean's kernel**, and the definitions that state the guarantee: [`System.reachable`](../Lace/Core/System.lean), [`Trace.isValid`](../Lace/Core/Trace.lean), [`ResultSound`](../Lace/Core/Result.lean) and [`InjectiveOn`](../Lace/Util/Function.lean). They are about 30 lines in all.
- **Lean's compiler and runtime.** Running Lace relies on Lean's code generation, its interpreter when used, and the runtime's native implementations of numbers, arrays and tasks. Native builds through Lean's C backend also rely on the C compiler to translate the generated C correctly.
- **One unsafe function of Lace**, [`VectorUSize.umodify`](../Lace/Util/VectorUSize.lean), which only the parallel search uses. At run time, `implemented_by` replaces it with a version that updates the array in place, and nothing proves that the two agree. The unsafe implementation follows Lean's `Array.modifyMUnsafe`, which backs `Array.modify` through `Array.modifyM`. `Vector.modify` in [Lace/Util/VectorModify.lean](../Lace/Util/VectorModify.lean) relies on the same technique. The searches do not call it, so it counts only if your code does. 
  
  The [runtime override audit](../LaceTest/TrustAudit.lean) checks for runtime overrides outside Lean's core libraries in the sequential search and in searches using `Std.HashMap`, `TreeMapShard`, and `HAMTMapShard`.

## Not proved

- **Termination.** The guarantee is about the results that the search returns, if it returns one.
- **Statistics.** Relating the state counts in results and the statistics passed to `Monitor.onProgress` to the supplied `System` requires separate proofs, for example that the count in a `normal` result equals the number of reachable states when the fingerprint is injective on those states.
- **Shortest traces.** The search is breadth-first, but nothing proves that no shorter trace exists.
