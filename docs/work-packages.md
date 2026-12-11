# Proof packages and dependencies

The IDs below are the common vocabulary for issues, branches and handoffs. Each module path is relative to `LatticeGrowth/`; it is a proposed ownership boundary until the first implementation lands. The source of a claim is the TeX label in the row. The [foundation contracts](foundations.md) and [result contracts](results.md) give the proof steps and the hypotheses that travel with each handoff.

**Checked packages.** QNT, FIB, ENV, UPD and DEC have landed in this source tree. The one-cell corner replacement needed by STAT, the local opposite-tilt identity needed by COUP, and the 1-Lipschitz consequence of M needed by SLOPE are also available. The [foundation contracts](foundations.md) link the entry points. GitHub issues track assignments and merged PRs track completion. A row with several outputs can produce several PRs. Record the exact declaration delivered before a downstream contributor imports it.

## Independent starts

| ID | Owner module | Pinned source | First deliverable and acceptance test |
| --- | --- | --- | --- |
| QNT | `Probability/Quantile` | `eq:def-quantile` | Lower real quantile for an interior uniform level. Prove the CDF threshold equivalence, then left continuity in the level, inverse transform, closed-support membership and joint measurability for a Markov kernel. Test a law with atoms. |
| FIB | `Probability/GapKernel` | `eq:sigma-v` | Realize a scalar conditional kernel for (gap, horizontal increment) with support on every valid fiber. Prove the support/Borel and measurable selector lemmas first. Keep both statements about null fibers and ordinary disintegration. |
| ENV | `Model/BoundaryInputs`, `Model/HeightEnvironment` | `def:field` | Lift the existing deterministic height to independent boundary and interior coordinates. Prove finite-rectangle dependence and measurability for a measurable cell rule. Give the canonical product-space realization or a law-transfer lemma for general independent inputs. |
| PATH | `Path/Finite` | `def:Q`, `lem:Q-recursion` | Build and normalize the finite backward path measure for arbitrary transition probabilities. Characterize the first-axis payoff by its recursion. Test the origin and single-axis endpoints. |
| TILT | `Probability/Tilt` | `eq:tilts`, `eq:exp_tilt`, `eq:Delta_s` | Connect tilting to mathlib's density and integrability domain. Identify the first two CGF derivatives with the tilted mean and variance. Then prove third/fourth derivative and uniform interior-compact estimates. |
| BIN | `EW/Binomial` | `eq:EW-binomial-variance`, `eq:gLp` | Solve the two-axis recursion by the binomial absolute deviation and check the boundary values. Split the sharp scalar estimate from this first PR. Its proof needs the order of the remainder at the mean and away from it. |
| ORTH | `Analysis/ConvexOrthogonality` | `lem:convex-orthogonality` | Prove positivity of the quadratic moment and its equality case with sign changes at the endpoints of the negative sublevel interval. Give the weighted integrability hypotheses explicitly. |
| WALK | `Analysis/WeightedWalk` | `lem:seppalainen-boundary-extraction`, `bf:lem:walk` | Establish the required finite L² and L⁴ maximal estimates. Supply the monotone boundary-weight estimate to VEXIT and the dyadic estimate to PCUT. Random weights can depend on the walk. |
| MGF | `Analysis/CubicMGF` | `prop:tails-mgf`, `eq:upper-tail` | Convert two-sided cubic MGF control for a centered variable into the two bounds for its upper tail. State the real parameter interval explicitly, including the factor of two for the second-moment argument. |

PATH, TILT, BIN, ORTH, WALK and MGF remain independent assignments. A contributor to STAT can now start the path induction using the existing product environment and `ConditionalUpdate.measurePreserving_cell_with_remainder`.

## Integration and theorem packages

In the Needs column an ID refers to the relevant interface from that package. For example, EW needs the elementary binomial recursion before it needs the sharp estimate. Milestones can therefore land independently.

| ID | Owner module | Needs | Handoff and manuscript anchor |
| --- | --- | --- | --- |
| UPD | `Model/Update` | QNT, FIB | From the fiber-supported lower quantile derive the paired update, the Burke pushforward `prop:resampling`(i), and comparison of genuine versions (a single full set of gaps for all levels). |
| STAT | `Model/Stationarity` | ENV, UPD | Prove the corner-flip invariant including unused bulk uniforms, then path independence and translation invariance in law, `prop:down-right` and `prop:stationarity`. Export the incoming-gap law and full-quadrant a.s. version agreement. |
| DEC | `Model/Decoupling` | ENV, UPD | Checked as `ConditionalUpdate.boundary_decoupling`. One cell gives necessity. Countably many local probability-one identities give simultaneous additivity of the field. |
| COUP | `Model/Coupling` | STAT, TILT, QNT | Use shared uniforms and a fixed kernel for all admissible tilt pairs. Factor the opposite-tilt density through the gap, `cor:opposite-tilts`, and derive pathwise ordering of tilted boundary increments. |
| IDENT | `Stationary/Identities` | STAT, COUP | Export the rectangle product law, mean and covariance formulas `prop:moments`, and the finite-boundary change of measure `prop:rains-ejs`. Land the untilted moment formulas as soon as STAT is available. |
| SLOPE | `Analysis/UpdateSlope` | UPD | Define M and C for the chosen map, prove `lem:convexity-implies-monotonicity`, the extension across gaps under M, the measurable one-sided slope `lem:slope-regularity`, and supporting slopes under C. |
| PEXIT | `Path/Exit` | PATH | Prove order, translations and row/column crossings for deterministic arrays, then duality in distribution under shift-invariance. See `lem:basicId`, `lem:beta_equiv`, `lem:exit_duality`. |
| CMP | `Stationary/Comparison` | COUP, SLOPE, PEXIT | Instantiate the random transition field and its shift law, `prop:path-transition-stationarity`. Compare ordered paths and finite boundary perturbations, `prop:path-tilt-monotonicity`, `cor:path-boundary-comparison`. |
| VEXIT | `Stationary/VarianceExit` | CMP, IDENT, WALK | Resample boundary increments and sum their covariances. Under M prove the exact imbalance lower bound `cor:variance-lower-bound`. Under C prove both signed identities `prop:varbound`, with remainder constants controlled by the fourth moments uniformly on compact tilt intervals. |
| CURV | `Analysis/PolymerConvexity` | SLOPE | Define PC and one-sided APC on the chosen update. Prove `lem:tails-local` and the full `lem:convexity-hierarchy`. Export the local exact and cubic-error inequalities. |
| BAR | `Path/ExponentialComparison` | CMP, CURV | Iterate local inequalities over paths. Export the exact boundary comparison and its localized APC version with the bad-event term, `lem:exponential-boundary-comparison`, `lem:variance-barrier`. |
| C3 | `Stationary/Nonlinearity` | ORTH, CURV, UPD | For two nondegenerate laws with finite third absolute moments, prove `prop:cumulant-dichotomy`(i)(a)↔(b), nonnegativity and (ii). Under APC, exclude binary affine slopes by product independence. Deliver strict positivity separately from the classification. |
| CLASS | `Stationary/AffineClassification` | C3 | Prove (i)(b)↔(c) of `prop:cumulant-dichotomy` using the full-support and finite-endpoint cases. A separate library proof for each characterization can proceed earlier. |
| AR | `EW/Regression` | UPD, TILT | Define the a.s. conditional-mean hypothesis on the product law as soon as the kernel types settle. Prove the CGF and all-cumulants equivalence `prop:EW-affine-regression` independently of the variance proof. |
| EW | `EW/Variance` | STAT, BIN, AR (definition) | Condition on predecessor heights, prove the variance recursion, then identify the binomial formula `prop:EW-variance`. With the sharp part of BIN, deduce `cor:EW-characteristic`. |
| PCEXIT | `KPZ/ExactExit` | IDENT, BAR, TILT | Obtain the uniform stationary exit exponential moment `lem:tails-exit` first, then the coupled boundary perturbation estimate `lem:tails-boundary`. PSINPUT consumes only the exit estimate. |
| TAIL | `KPZ/ModerateDeviations` | PCEXIT, C3, MGF | Obtain upper and lower bounds on the centered MGF in `prop:tails-mgf`, then `thm:tails` on its full deviation interval. |
| LOCAL | `KPZ/Localization` | IDENT, BAR, TILT | Bound the complement of the good event uniformly under stationary tilts and prove the localized master exit estimate `prop:variance-localization`, `prop:variance-master`. |
| VUP | `KPZ/VarianceUpper` | LOCAL, VEXIT | Sum horizontal exit tails and use the two variance identities to control the vertical mean. Export the compact-tilt upper estimate in `cor:variance-exits`, including off-window imbalance. |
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
| WALK | `MeasureTheory.maximal_ineq` in `Mathlib.Probability.Martingale.OptionalStopping` | Derive the precise strong L² and L⁴ bounds for the finite walk, or prove them directly. |
| BIN | `Mathlib.Probability.Distributions.Binomial`, `Mathlib.Analysis.SpecialFunctions.Stirling` | De Moivre's identity, the relative Stirling error and the quantitative central binomial CDF estimate. |
| CLASS | Kagan–Linnik–Rao, Theorem 3.1.1 (`KLR`), and Lukacs (1955, `Lukacs55`) | Verify exact independence, positivity and nondegeneracy hypotheses for Darmois–Skitovich and Lukacs. Prove or import a checked version. The other headline results can advance through C3. |
| MGF | The proof following `prop:tails-mgf` cites LS23, Proposition A.1 | Formalize exactly the finite-interval implication needed here, using exponential Markov and Paley–Zygmund or an equivalent second-moment calculation. |

Useful build references are the [pinned mathlib sources](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib) and the [Lake manual](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
