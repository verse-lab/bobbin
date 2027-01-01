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

A reported violation is real in both cases, and its trace is a shortest one unless two reachable states have the same hash. If the hash behaves like a random function, the chance that any two of a hundred million states share one is about 1 in 2000. A hash that ignores part of the state makes the search skip states. [about-fingerprint.md](about-fingerprint.md) says which hashes are bad, how to find out, and what to do.

If `σ` is `Nat` itself, then `σₕ := Nat` selects the hash. Add `(fp := .mk)` to use the state.

## What Lace does not do

- **Liveness and fairness.** Lace checks states, not infinite executions. [Lasso](https://github.com/verse-lab/Lasso), a verified LTL model checker in Lean, checks those.
- **Bounds.** The search may never end if infinitely many states are reachable. Bound the model with a state constraint, or the search with `(opts := { maxDepth := some n })`. It then does not go on from the states that take `n` steps to reach, and ends with `reachedDepthBound` if it has got that far. In those states it looks for all violations, unless you choose some of them with `System.checkAtBound`. TLC, for example, looks for broken invariants there, but not for deadlocks.
- **Reductions.** Lace does not look for symmetric states, but you can give them the same fingerprint, for example by sorting identical processes. The guarantee then takes a proof that symmetric states behave alike, as in [LaceTest/Symmetry.lean](../LaceTest/Symmetry.lean). It does no harm if some of them keep different fingerprints, except that the search takes longer. If `expand` leaves out states instead, the guarantee covers only what is left. That nothing is lost is for you to prove.

## See also

- [performance-hints.md](performance-hints.md) says how to make a search faster. The first hint matters most: compile the search.
- [about-fingerprint.md](about-fingerprint.md) says when states collide, which makes a search slow or lets it miss states.
- [specifying-the-search.md](specifying-the-search.md) says exactly what Lace proves and where you get the proofs.
- [trusted.md](trusted.md) says what you have to trust.
- [use-case.md](use-case.md) shows how to get a theorem from a search instead of a report.
