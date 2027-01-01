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

## Checks and commits

- Use the Lean module system in test files too, except for tests such as [TrustAudit.lean](LaceTest/TrustAudit.lean) that need access to hidden definitions throughout their transitive imports.
- Run `lake build` and `lake test` after every change. Both take seconds.
- A bug fix comes with a test in `LaceTest/` that fails without it.
- Some notes in the working tree are untracked on purpose. Stage files by name, and do not refer to these notes from tracked files.
