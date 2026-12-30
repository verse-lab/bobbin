# A safety proof from a search

This demo runs a Lace search inside a Lean proof, to show that a lock never lets two processes into the critical section at once. The search runs in the pure monad `Option` instead of `IO`, so `native_decide` can evaluate it, with several workers in parallel.

- [FilterLock.lean](FilterLock.lean) defines the lock for `n` processes and its search, and proves the theorem for 5 processes. Here Lean interprets the search.
- [Compiled.lean](Compiled.lean) imports that file and proves the theorem for 6 processes. Here the search runs as machine code, which is much faster.

`lake test` checks both theorems. Each relies on one axiom beyond Lean's standard ones, which `native_decide` adds for running the search.
