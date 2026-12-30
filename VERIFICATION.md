# v0.1.0 verification

The release source was copied into a clean package working tree with no project build artifacts. The nine dependency checkouts matched the revisions in the lockfile; only those dependencies and their existing build caches were reused. They were not rebuilt or vendored.

The following completed successfully with Lean 4.37.1 on Windows:

- Lake verified that the imported dependency targets were up to date in no-build mode.
- `lake --no-cache build SquareFunction:elabArts` built the three library modules and the library root in the empty package output directory.
- In a separate process, `lake env lean -j1 -M2048 Audit.lean` imported the public root, type-checked the consumer example, and reported axioms for all 17 named definitions and theorems.

No admitted proofs or project axioms were found. The union of the reported axioms was: Classical.choice, Quot.sound, propext. This test checks the encoded statements; it is not an independent proof of optimality or physical applicability. The dependency cache was reused, not fetched anew over the network.
