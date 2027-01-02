# Working on Lace

Lace is a Lean 4 library for verified BFS. Start with the [README](README.md).

## Basic organization

- Shared code in `Lace/Core/`
- Sequential search in `Lace/Sequential/`
- Multithreaded search in `Lace/MapReduce/`
- Containers and lemmas in `Lace/Util/`
- Tests in `LaceTest/`

## General hint

- Use `lean-beam` for Lean development whenever available. Follow the `lean-beam` skill, prefer speculative tactic execution over repeated source edits, and avoid unnecessary batch builds during proof development. Run a final `lake build` to validate the changes.

## What to preserve

- **The proofs.** No `sorry` and no new axioms. `LaceTest/Axioms.lean` and `LaceTest/TrustAudit.lean` pin the axioms and the runtime overrides. If one of them fails, look for the cause instead of updating the expected output. A change to what is proved or trusted also updates `docs/specifying-the-search.md` and `docs/trusted.md`.
- **Few dependencies.** Lace uses Lean's own libraries, Batteries, and VerifiedHAMT. Ask before adding another.
- **Speed.** Lace does not have to be the fastest, but a change should not make it slower. After touching that code, measure before and after, both sequentially and with several workers.

## Making changes

- For a larger change, show the design first and wait for agreement before writing code.
- Keep each change to one topic, and say whether it changes how the search runs or only the proofs.
- When you move or adapt code, change as little as possible. A declaration should not end up needing more class arguments, hypotheses or imports than before.
- Add a helper only when something uses it. Prefer one general function to several special ones.
- Docstrings say in a few lines what a declaration is and how to use it. Leave out design rationale and proof strategy.
- Mark definitions that are only for specifications and proofs as `noncomputable`. The compiler then rejects any use of them in code that runs. Types and propositions do not need it.
- Every `simp` and `grind` attribute is scoped or local. For a declaration with a prefixed name, set it with a command in `namespace Lace`, such as `attribute [scoped grind] System.reachable`. Written on the declaration itself, `scoped` would mean the namespace `Lace.System`, and the attribute would have no effect elsewhere.

### Shared parameters

A new parameter of `System`, or of every search, should change one line per file, not every signature.

- Write what most of a file shares once, in a `variable` near its top: the types, `[fp : StateFingerprint σ σₕ]`, `sys`, and `opts` where it goes with `sys`. The declarations do not repeat it. If only a part of the file shares it, or a part needs a more special version, use a `section`.
- To change only the explicitness of a shared parameter for one declaration, put `variable (sys) in` or `variable {sys} in` before its docstring. Keep the binder in the signature when its position matters.
- Leave in the signature what only a few declarations take. Repetition alone is no reason to move a binder: it pays off for what may change everywhere at once.
- Leave in the signature the explicit parameters that a recursive or inductive definition passes on to itself, such as `sys` of `System.reachable` and of the search loops. Recursive calls have to leave out a section variable, so moving it would change the body.
- A theorem takes every instance in scope whose arguments its statement mentions, needed or not. If Lean warns about one (`unusedSectionVars`), move the `variable` below the theorem or use `omit … in`.

## Checks and commits

- Use the Lean module system in test files too, except for tests such as [TrustAudit.lean](LaceTest/TrustAudit.lean) that need access to hidden definitions throughout their transitive imports.
- Run `lake build` and `lake test` after every change. Both take seconds.
- A bug fix comes with a test in `LaceTest/` that fails without it.
- Some notes in the working tree are untracked on purpose. Stage files by name, and do not refer to these notes from tracked files.
