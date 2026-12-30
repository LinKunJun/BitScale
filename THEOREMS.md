# Manuscript correspondence

Line numbers refer to the supplied arXiv source files. Use the declaration names when viewing a reformatted manuscript.

## BitScale

How Many Bits Do Shortest Paths Require? Integer weights, real aspect ratios and planar boundary sources

SHA-256 of `main.tex` is `e2866e3d62fa0962e379320a9680840f3e2270c51606d6eedd2023fccc222e1b`.

| Result | TeX line | Lean declaration | What to inspect |
|---|---:|---|---|
| 1.1 | 85 | [`BitScale.theorem11`](Proofs/BitThreshold.lean#L278) | Root threshold and integer bit bounds. |
| 1.2 | 93 | [`BitScale.inclusionLower`](Proofs/BitAllPairs.lean#L9) | Three-layer lower bound even for inclusion of the new winners. |
| 3.1 | 261 | [`BitScale.Width.treewidthUpper`](Proofs/WidthChains.lean#L44) | Width-dependent upper bound for a supplied tree decomposition. |
| 3.1 | 261 | [`BitScale.Width.linearEdges`](Proofs/WidthPlanar.lean#L110) | Linear edge budget and the planar numerical estimate. |
| 3.1 | 261 | [`BitScale.Chain.shortLower`](Proofs/PlanarLowerSummary.lean#L51) | Width-two chain construction. |
| 3.1 | 261 | [`BitScale.WidthThree.dagLower`](Proofs/PlanarLowerSummary.lean#L80) | Width-three directed acyclic construction. |
| 3.2 | 289 | [`Boundary.theorem32`](Proofs/BoundaryFinal.lean#L12) | Real and integral generation modulo potentials and the positive peak bound. |
| 4.1 | 482 | [`BitScale.theorem41`](Proofs/BitFractionTheorem.lean#L44) | Both retention lower bounds and the quadratic upper bound. |
| 4.1 | 833 | [`BitScale.Snake.generalFraction`](Proofs/FractionAll.lean#L51) | Fixed positive retention, including interpolation between sizes. |
| 4.1 | 1269 | [`BitScale.Digits.joint`](Proofs/NearJoint.lean#L45) | A common positive integer pricing for all near-full requests. |
| 4.1 | 1269 | [`BitScale.Digits.nearAll`](Proofs/NearAll.lean#L19) | Distinct ordered pairs and the near-full retention bound. |
| F.1 | 1553 | [`BitScale.Minor.theoremF1`](Proofs/RecursionComplete.lean#L12) | Unbounded family of recovery minors. See BigMinors in MinorLP. |

### Reading Theorem 4.1

The predicate `Needs` uses at most n vertices. Adding isolated vertices preserves the request paths. Requests have distinct endpoint pairs and a common positive integer pricing. The lower bounds use natural logarithms and exponentials, with the change of base absorbed into the constants. The upper estimate uses the all-pairs profile and gives a bound of 3n² + 2 bits.

For the general lower bound, follow `SnakeTranslate`, `SnakeLines`, `ArrayHeavy`, `SiteCount`, `FractionEnvelope` and `FractionAll`. The near-full construction uses an independent baseline vertex and fills all 76 role slots. The potential inequalities at shared sinks are in `NearSinkRules` and `NearPrivateRules`. The two finite case files check individual roles. `NearJoint` combines these edge checks into a shortest-path certificate.

The arXiv version of 3.2 states generation identities. The separate `HilbertExample` tests inclusion-minimality, which that version does not claim. This archive makes no completeness claim for the continuous optimization section or the signed 64-bit example.
