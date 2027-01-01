# What is proved and what is trusted

## Proved

- **A reported violation is real.** It comes with an execution of your `System` from an initial state to a state that has it.
- **The search misses nothing**, if the fingerprint satisfies [a condition](specifying-the-search.md#the-condition-on-the-fingerprint). If it explores everything and finds no violation, no reachable state has one. If it finds none up to a depth bound, no state within the bound has one; at the bound itself, this covers the violations that `System.checkAtBound` looks for, by default all. If it reports one, no execution with fewer transitions ends in a state with a violation.
- **Three of the reported numbers are right**, also while the search still runs: the distinct states, the states in the queue, and the depth.
- **The search ends**, if the reachable states have finitely many fingerprints.

[specifying-the-search.md](specifying-the-search.md) has the exact statements and says where you get the proofs.

This covers the sequential and the parallel search, with any number of workers and in whatever order they finish, any `MapShard` instance for the seen set, any `Monitor`, and any `MonadTaskSpawn` instance for starting the workers. The proofs use only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound` (see [Axioms.lean](../LaceTest/Axioms.lean)).

## Up to you

- **The system.** The guarantees are about the `System` you supply. What they say about the model you have in mind depends on how faithfully `initStates` and `expand` capture it, and, for a search with a depth bound, `checkAtBound`.
- **The fingerprint.** If two reachable states share a fingerprint, the search counts them as one, and may miss a violation or a shorter trace to one. So without a proof of [the condition](specifying-the-search.md#the-condition-on-the-fingerprint), a `normal` result only means that the search found no violation. This includes the hashes of `StateFingerprint.ofHash` and `StateFingerprint.ofHashNat`.
- **Foreign code.** If `expand` or an instance you pass runs code behind `extern` or `implemented_by`, that code has to agree with its Lean definition and be safe to call from several threads at once.

## Trusted

- **Lean's kernel**, and [the definitions](specifying-the-search.md#the-definitions) that state what is proved.
- **Lean's compiler and runtime.** Running Lace relies on Lean's code generation, its interpreter when used, and the runtime's native implementations of numbers, arrays and tasks. Native builds through Lean's C backend also rely on the C compiler.
- **One unsafe function of Lace**, [`VectorUSize.umodify`](../Lace/Util/VectorUSize.lean), which only the parallel search uses. At run time, `implemented_by` replaces it with a version that updates the array in place, and nothing proves that the two agree. It follows Lean's `Array.modifyMUnsafe`, which backs `Array.modify`. `Vector.modify` in [VectorModify.lean](../Lace/Util/VectorModify.lean) relies on the same technique, but the searches do not call it.

  The [runtime override audit](../LaceTest/TrustAudit.lean) checks that there are no others outside Lean's core libraries, in the sequential search and in searches using `Std.HashMap`, `TreeMapShard` and `HAMTMapShard`.

## Not proved

Nothing is proved about the statistics `statesFound` and `actionStats`. While a search checks the states at its depth bound, the number in the queue is only proved to be at most the number of states that are not expanded. The `depth` in a `normal` result should be the number of transitions that lead to the farthest reachable state, but this is not proved either. [ReportedStats.lean](../LaceTest/ReportedStats.lean) compares all reported statistics with an enumeration of the reachable states of small systems.

A search with a depth bound sees only finitely many states, so it should end even if infinitely many are reachable. The theorems about termination do not cover this, since they need finitely many fingerprints for all reachable states.

Nothing is proved about the `TableStats` that `Monitor.onFinished` can get either. [HashCollisions.lean](../LaceTest/HashCollisions.lean) checks them on a few systems.
