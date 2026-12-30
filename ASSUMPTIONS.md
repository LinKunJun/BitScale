# Assumptions and scope

All modules use Lean 4 and Mathlib. The standard dependencies in the reports are `propext`, `Classical.choice` and `Quot.sound`. The report lists dependencies for each named declaration selected by `#print axioms`. Explicit hypotheses must be read in its type.

## BitScale

| Result | Classical input | File |
|---|---|---|
| 3.1 | Singular values and the Eckart–Young–Mirsky approximation bound | [WidthDet](Proofs/WidthDet.lean) |
| 3.2 | Two-dimensional Poincaré–Miranda theorem, with a rectangular drawing supplied as geometric data | [PlanarSepDisk](Proofs/PlanarSepDisk.lean) |
| 4.1 | Tropp’s finite matrix Bernstein inequality, Theorem 1.6 (2012), as the parameter `MatrixInput` | [SamplingBernstein](Proofs/SamplingBernstein.lean) |
| 4.1 | The Alon–Roichman expansion bound (1994) for dyadic cyclic groups, as the parameter `Cayley` | [Dyadic](Proofs/Dyadic.lean) |
| F.1 | Cauchy–Binet, Hadamard and Fischer determinant inequalities | [MinorCore](Proofs/MinorCore.lean) |

The four matrix statements below are global declarations. The first two rows of the table and both inputs to 4.1 use explicit parameters. In particular these four global declarations do not occur in the dependency report for `BitScale.theorem41`. The relevant files give references and exact formulations.

- `BitScale.Minor.gramExpansion`
- `BitScale.Minor.gramHadamard`
- `BitScale.Minor.gramSplit`
- `BitScale.Minor.minorMul`
