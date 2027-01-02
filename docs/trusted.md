# What is proved and what is trusted

## Proved

Every reported violation comes with a valid trace from an initial state to one that has it, within the depth bound if there is one. The [proofs about results](specifying-the-search.md#the-result) say when the trace is a shortest one, which violations each result rules out, and when searches with different numbers of workers agree on the kind of result.

Lace also proves [properties of `distinctStates`, `queue` and `depth`](specifying-the-search.md#the-statistics) in every report, and [termination](specifying-the-search.md#termination) for searches with a depth bound or finitely many reachable fingerprints.

This covers the sequential and the parallel search, with any number of workers and in whatever order they finish, any type of successors with an `Enumerable` instance, any `MapShard` instance for the seen set, any `Monitor`, and any `MonadTaskSpawn` instance for starting the workers. The proofs use only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound` (see [Axioms.lean](../LaceTest/Axioms.lean)).

## Up to you

- **The system.** The guarantees are about the `System` you supply. What they say about the model you have in mind depends on how faithfully `initStates` and `expand` capture it, and, for a search with a depth bound, `checkAtBound`. If the successors have a type of your own, the guarantees are about those that its [`Enumerable`](../Lace/Util/Enumerable.lean) instance lists in `toList`. The instance has to prove that the search goes through the same ones.
- **The fingerprint.** If two reachable states share a fingerprint, the search counts them as one, and may miss a violation or a shorter trace to one. So without a proof of [the condition](specifying-the-search.md#the-condition-on-the-fingerprint), a `normal` result only means that the search found no violation. This includes the hashes of `StateFingerprint.ofHash` and `StateFingerprint.ofHashNat`.
- **Foreign code.** If `expand` or an instance you pass runs code behind `extern` or `implemented_by`, that code has to agree with its Lean definition and be safe to call from several threads at once.

## Trusted

- **Lean's kernel**, and [the definitions](specifying-the-search.md#the-definitions) that state what is proved.
- **Lean's compiler and runtime.** Running Lace relies on Lean's code generation, its interpreter when used, and the runtime's native implementations of numbers, arrays and tasks. Native builds through Lean's C backend also rely on the C compiler.
- **One unsafe function of Lace**, [`VectorUSize.umodify`](../Lace/Util/VectorUSize.lean), which only the parallel search uses. At run time, `implemented_by` replaces it with a version that updates the array in place, and nothing proves that the two agree. It follows Lean's `Array.modifyMUnsafe`, which backs `Array.modify`. `Vector.modify` in [VectorModify.lean](../Lace/Util/VectorModify.lean) relies on the same technique, but the searches do not call it.

  The [runtime override audit](../LaceTest/TrustAudit.lean) checks that there are no others outside Lean's core libraries, in the sequential search and in searches using `Std.HashMap`, `TreeMapShard` and `HAMTMapShard`.

## Not proved

Nothing is proved about the statistics `statesFound` and `actionStats`. While a search checks the states at its depth bound, the number in the queue is only proved to be at most the number of states that are not expanded. [ReportedStats.lean](../LaceTest/ReportedStats.lean) compares all reported statistics with an enumeration of the reachable states of small systems.

Nothing is proved about the `TableStats` that `Monitor.onFinished` can get either. [HashCollisions.lean](../LaceTest/HashCollisions.lean) checks them on a few systems.
