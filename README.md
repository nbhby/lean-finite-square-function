# Finite square functions in Lean

Given real increments `D j`, let `Q n = ∑ j < n, (D j)²`. This package bounds moments of `Q n` by terminal and maximal moments of a process whose increments are `D`. It separates the deterministic sums from the probability inputs: the same path estimates apply even when there is no probability measure.

## What is proved?

* **Path.** `Path.square_path` bounds `(Q n)^u` for `u > 1` by a weighted sum of past quadratic variation and large increments. `Path.predictable_summation` supplies the discrete summation-by-parts inequality. `Path.high_moment_path` controls large increments when the path has a pointwise envelope.
* **Mean.** `Mean.expected_path` integrates the path estimate against a measure. The caller supplies the weighted expectation identity for each increment. The file also formalizes the Hölder and scalar absorption steps.
* **Bound.** If `E[(M n)^(2u)]` (understood as `∫ ((M n)²)^u`) is at most `F` and the corresponding `2R` envelope moment is at most `K F`, then `Bound.square_function` gives `∫ (Q n)^u ≤ squareConstant u K * F`. See the Lean statement for measurability and integrability requirements.

This is a conditional square-function bound, not an unconditional martingale or optimal-constant theorem. In a martingale application one must still prove the weighted increment identity and supply the maximal estimate. No independence or polymer model is part of the interface.

## Use

With Lean 4.37.1 and the dependency versions in `lake-manifest.json`:

```sh
lake exe cache get
lake build SquareFunction:elabArts
lake env lean Audit.lean
```

Import `SquareFunction`; all names above are relative to that namespace. For example:

```lean
import SquareFunction

example (d : ℕ → ℝ) : Monotone (SquareFunction.Path.Q d) :=
  SquareFunction.Path.Q_mono d
```

## Source and license

Maintainer: Bo Zhou. Extracted from the author's previously machine-checked modules ChainSquarePath01, ChainSquareMean01 and ChainSquareFunction01. Astra AI agents contributed substantially to derivation, Lean implementation and packaging. The estimates use classical square-function, summation-by-parts and Hölder arguments. This release is a reusable formalization, not a priority claim for those mathematical techniques.

Project source: Apache-2.0 (see LICENSE). The only direct Lean package dependency is mathlib, distributed separately under Apache-2.0. The lockfile pins its transitive packages. None of their source files or compiled objects is redistributed here.
