# Proof packages and dependencies

The IDs below are the common vocabulary for issues, branches and handoffs. Each module path is relative to `LatticeGrowth/`; it is a proposed ownership boundary until the first implementation lands. The source of a claim is the TeX label in the row. The [foundation contracts](foundations.md) and [result contracts](results.md) give the proof steps and the hypotheses that travel with each handoff.

**Checked packages.** QNT, FIB, ENV, UPD, STAT, DEC, COUP, IDENT, BIN, EW, PATH, PEXIT, SLOPE, CMP and VEXIT have checked declarations in this source tree. The (M) covariance signs and the variance imbalance bound at zero and interior opposite tilts are also checked. The measurable upper Dini slope and its model-specific stationary path law are checked. The [foundation contracts](foundations.md) and [result contracts](results.md) link the proofs. GitHub issues track assignments and merged PRs track completion.

## Independent starts

| ID | Owner module | Pinned source | First deliverable and acceptance test |
| --- | --- | --- | --- |
| QNT | `Probability/Quantile` | `eq:def-quantile` | Lower real quantile for an interior uniform level. Prove the CDF threshold equivalence, then left continuity in the level, inverse transform, closed-support membership and joint measurability for a Markov kernel. Test a law with atoms. |
| FIB | `Probability/GapKernel` | `eq:sigma-v` | Realize a scalar conditional kernel for (gap, horizontal increment) with support on every valid fiber. Prove the support/Borel and measurable selector lemmas first. Keep both statements about null fibers and ordinary disintegration. |
| ENV | `Model/BoundaryInputs`, `Model/HeightEnvironment` | `def:field` | Lift the existing deterministic height to independent boundary and interior coordinates. Prove finite-rectangle dependence and measurability for a measurable cell rule. Give the canonical product-space realization or a law-transfer lemma for general independent inputs. |
| PATH | `Path/Finite` | `def:Q`, `lem:Q-recursion` | Checked as `quenchedPathMeasure_singleton`, `eq_boundaryPayoff_of_recursion` and `boundaryPayoff_le_of_super`, including the origin and both axes. |
| TILT | `Probability/Tilt` | `eq:tilts`, `eq:exp_tilt`, `eq:Delta_s` | Connect tilting to mathlib's density and integrability domain. Identify the first two CGF derivatives with the tilted mean and variance. Then prove third/fourth derivative and uniform interior-compact estimates. |
| BIN | `EW/Binomial` | `eq:EW-binomial-variance`, `eq:gLp` | Checked as `eq_mul_binomialDeviation`, including both axes. The central mass, median and displacement estimates are checked in `EW/BinomialLocal`, `EW/BinomialMedian` and `EW/BinomialShift`. |
| ORTH | `Analysis/ConvexOrthogonality` | `lem:convex-orthogonality` | Prove positivity of the quadratic moment and its equality case with sign changes at the endpoints of the negative sublevel interval. Give the weighted integrability hypotheses explicitly. |
| WALK | `Analysis/WeightedWalk` | `lem:seppalainen-boundary-extraction`, `bf:lem:walk` | The L² extraction and both quenched exit sums are checked, including weights that depend on the walk. The L⁴ dyadic estimate for PCUT remains open. [Weighted walk](../LatticeGrowth/Analysis/WeightedWalk.lean) · [Exit sums](../LatticeGrowth/Analysis/ExitExtraction.lean) · [Issue #9](https://github.com/kolodziejek/lattice-growth-lean/issues/9) |
| MGF | `Analysis/CubicMGF` | `prop:tails-mgf`, `eq:upper-tail` | Convert two-sided cubic MGF control for a centered variable into the two bounds for its upper tail. State the real parameter interval explicitly, including the factor of two for the second-moment argument. |

TILT, ORTH, the L⁴ part of WALK and MGF remain independent assignments. The EW variance recursion, exact binomial solution and characteristic error bound are checked. The finite-boundary change of measure and differentiation of its quotient now give both derivatives in `Stationary/BoundaryResponse`.

## Integration and theorem packages

In the Needs column an ID refers to the relevant interface from that package. For example, EW needs the elementary binomial recursion before it needs the sharp estimate. Milestones can therefore land independently.

| ID | Owner module | Needs | Handoff and manuscript anchor |
| --- | --- | --- | --- |
| UPD | `Model/Update` | QNT, FIB | From the fiber-supported lower quantile derive the paired update, the Burke pushforward `prop:resampling`(i), and comparison of genuine versions (a single full set of gaps for all levels). |
| STAT | `Model/Stationarity` | ENV, UPD | Checked as `downRight`, `height_stationarity` and `edge_stationarity`. Use `incomingCell_hasLaw`, `incomingGap_hasLaw` and `inputHeight_ae_eq` for one-cell laws and full-quadrant version agreement. |
| DEC | `Model/Decoupling` | ENV, UPD | Checked as `ConditionalUpdate.boundary_decoupling`. One cell gives necessity. Countably many local probability-one identities give simultaneous additivity of the field. |
| COUP | `Model/StationaryTilts`, `Model/TiltMonotonicity` | STAT, QNT, exponential tilt density | Checked in `Model/BoundaryCoupling`, `Model/StationaryTilts` and `Model/TiltMonotonicity`. Use `edgeOrdered_of_tilts` for the whole-quadrant comparison under M. |
| IDENT | `Stationary/Moments`, `Stationary/RainsEJS` | STAT, finite boundary tilt | Checked as `rectangle_boundary_law`, `height_mean`, `height_covariance` and `rains_ejs`. Use `integral_height_boundary_tilt` for a measurable test of an endpoint height and `variance_response` for both signed variance identities. |
| SLOPE | `Analysis/UpdateSlope` | UPD | Checked under (M): `Analysis/GapInterpolation`, `Analysis/GapSlopeLimits` and `Analysis/UpdateSlope` give the affine extension, the pointwise formulas in `lem:slope-regularity` and the measurable route. `ConvexOnGaps.monotoneOnGaps`, `hasDerivWithinAt_theta` and `diniRoute_supporting` prove the convexity implication and the supporting-slope lemma. |
| PEXIT | `Path/ExitOrder`, `Path/Crossing`, `Path/ExitTranslation` | PATH | Checked as `exists_ordered_path_coupling`, `quenched_exit_tail_order`, `lastRow_le_iff_lastColumn_gt`, both translated exit identities and `TransitionFieldStationary.exit_duality`. |
| CMP | `Stationary/PathTiltComparison`, `Stationary/BoundaryComparison` | COUP, SLOPE, PEXIT | `Stationary/DiniPaths` proves `prop:path-transition-stationarity`, including both exit translations and duality under every admissible opposite tilt. `Stationary/PathTiltComparison` proves `prop:path-tilt-monotonicity` and `Stationary/BoundaryComparison` proves the two-sided `cor:path-boundary-comparison`. |
| VEXIT | `Stationary/VarianceExit` | CMP, IDENT, WALK | Checked under (C) and finite fourth moments. `variance_exit_lengths` gives the vertical $+\Delta_0$ and horizontal $-\Delta_0$ identities, with respective errors of order $\sqrt n$ and $\sqrt m$. `exists_uniform_tilted_variance_exit_lengths` bounds both errors on compact subsets of the interior opposite-tilt domain. [Stationary identities](../LatticeGrowth/Stationary/VarianceExit.lean) · [Tilted identities](../LatticeGrowth/Stationary/TiltedVarianceExit.lean) |
| CURV | `Analysis/PolymerConvexity` | SLOPE | Define PC and one-sided APC on the chosen update. Prove `lem:tails-local` and the full `lem:convexity-hierarchy`. Export the local exact and cubic-error inequalities. |
| BAR | `Path/ExponentialComparison` | CMP, CURV | Iterate local inequalities over paths. Export the exact boundary comparison and its localized APC version with the bad-event term, `lem:exponential-boundary-comparison`, `lem:variance-barrier`. |
| C3 | `Stationary/Nonlinearity` | ORTH, CURV, UPD | For two nondegenerate laws with finite third absolute moments, prove `prop:cumulant-dichotomy`(i)(a)↔(b), nonnegativity and (ii). Under APC, exclude binary affine slopes by product independence. Deliver strict positivity separately from the classification. |
| CLASS | `Stationary/AffineClassification` | C3 | Prove (i)(b)↔(c) of `prop:cumulant-dichotomy` using the full-support and finite-endpoint cases. A separate library proof for each characterization can proceed earlier. |
| AR | `EW/Regression` | UPD, TILT | The intrinsic conditional-mean hypothesis and its equivalence with the averaged cell rule are in `EW/AffineRegression`. Prove the CGF and all-cumulants equivalence `prop:EW-affine-regression` independently of the variance proof. |
| EW | `EW/Variance` | STAT, BIN, AR (definition) | Checked as `heightVariance_succ_succ` and `heightVariance_eq_binomial`. The sharp estimate in `cor:EW-characteristic` is checked as `ConditionalUpdate.heightVariance_characteristic`. |
| PCEXIT | `KPZ/ExactExit` | IDENT, BAR, TILT | Obtain the uniform stationary exit exponential moment `lem:tails-exit` first, then the coupled boundary perturbation estimate `lem:tails-boundary`. PSINPUT consumes only the exit estimate. |
| TAIL | `KPZ/ModerateDeviations` | PCEXIT, C3, MGF | Obtain upper and lower bounds on the centered MGF in `prop:tails-mgf`, then `thm:tails` on its full deviation interval. |
| LOCAL | `KPZ/Localization` | IDENT, BAR, TILT | Bound the complement of the good event uniformly under stationary tilts and prove the localized master exit estimate `prop:variance-localization`, `prop:variance-master`. |
| VUP | `KPZ/VarianceUpper` | LOCAL, VEXIT | Sum horizontal exit tails and use the two variance identities to control the vertical mean. Export the compact-tilt upper estimate in `cor:variance-exits`, including off-window imbalance. Its lower half is available from `Stationary/TiltedVarianceLower`. |
| VLOW | `KPZ/VarianceLower` | VUP, C3 | Obtain a separated mean by tilting, truncate the boundary, transfer the high event by finite change of measure, and assemble both halves of `thm:variance`. |
| PSDEF | `PointSource/Field` | COUP, SLOPE, IDENT, CMP | Define BI from extended infima, prove reward measurability and finiteness a.s., construct the shifted point-source field and prove `bf:prop:domination` under C and BI. |
| PSINPUT | `PointSource/StationaryInput` | PCEXIT, VUP, C3, PSDEF (shape only) | Rebase on interior tilts and extract the compact-uniform stationary variance and fourth exit moments `bf:lem:stationary-input`. Establish the tangent-plane error `bf:lem:shape` using strict decrease of χ and finiteness of the shape under BI (use PSDEF for this part). |
| PCUT | `PointSource/Cut` | PSDEF, PSINPUT, WALK, CMP | Separate randomness strictly northeast of a cut, prove `bf:lem:cut` and the deficit recursion with fourth angular moment `bf:lem:recursion`. |
| PS | `PointSource/ShapeBound` | PCUT | Combine positive-part domination with a sector-margin induction for the negative part, then prove the square-error and variance bounds `bf:thm:main`. |
| LLN | `PointSource/LawOfLargeNumbers` | PS | Handle floors and the shift by (1,1), and use the summable squared error to prove both modes of convergence in `bf:cor:lln`. |

For a shared overview, the four branches meet as follows.

```mermaid
flowchart LR
  Q["Supported conditional quantile"] --> S["Stationary field and opposite tilts"]
  S --> E["AR and binomial variance"]
  E --> EW["Sharp EW asymptotic"]
  S --> P["Quenched paths and comparisons"]
  P --> X["PC exit estimates"]
  P --> A["APC localization and variance–exit identity"]
  X --> T["Cubic MGF and stationary tails"]
  A --> U["Stationary variance upper bound"]
  U --> V["Matching stationary variance"]
  X --> I["Compact-uniform point-source inputs"]
  U --> I
  I --> B["Cut and sector induction"]
  B --> L["Mean-square bound and LLN"]
```

## Library dependencies that deserve a proof search

The following starting points were located in the pinned mathlib tree. They identify modules or declarations, not complete substitutes for the manuscript's estimates.

| Package | Start in the pinned library | Remaining proof to check |
| --- | --- | --- |
| QNT, FIB | `Mathlib.Probability.CDF`, `Mathlib.Probability.Kernel.CondDistrib` | The threshold lemma for lower quantiles, joint measurability and the measurable exceptional-fiber repair. |
| TILT, AR | `Mathlib.Probability.Moments.Tilted`, `Mathlib.Probability.Moments.MGFAnalytic`, `Mathlib.Probability.Moments.ComplexMGF` | CGF derivatives on the correct signed tilt domain, uniqueness for the signed residual measure, constants uniform on compact subintervals. |
| WALK | `MeasureTheory.maximal_ineq` in `Mathlib.Probability.Martingale.OptionalStopping` | A finite recursion for the maximum of the prefix sums proves the L² extraction with constant two. The remaining L⁴ dyadic estimate is used in `bf:lem:walk`. |
| BIN | `Mathlib.Probability.Distributions.Binomial`, `Mathlib.Analysis.SpecialFunctions.Stirling` | The local proofs now include De Moivre’s identity, the relative Stirling error and the quantitative central binomial CDF estimate. |
| CLASS | Kagan–Linnik–Rao, Theorem 3.1.1 (`KLR`), and Lukacs (1955, `Lukacs55`) | Verify exact independence, positivity and nondegeneracy hypotheses for Darmois–Skitovich and Lukacs. Prove or import a checked version. The other headline results can advance through C3. |
| MGF | The proof following `prop:tails-mgf` cites LS23, Proposition A.1 | Formalize exactly the finite-interval implication needed here, using exponential Markov and Paley–Zygmund or an equivalent second-moment calculation. |

Useful build references are the [pinned mathlib sources](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib) and the [Lake manual](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
