# Proof packages and dependencies

The package IDs in the project history group related proofs. Each row links to the Lean sources and names representative declarations or manuscript labels. All packages below contribute to the checked principal-results scope. The [foundations guide](foundations.md) describes the model and the [results guide](results.md) gives theorem statements and assumptions.

## How the proofs fit together

The arrows show mathematical dependencies. The [library root](../LatticeGrowth.lean) lists the public imports.

```mermaid
flowchart TD
  Q["Supported conditional quantile"] --> S["Stationary field and opposite tilts"]
  S --> E["Affine regression and variance recursion"]
  E --> EW["Binomial formula and sharp EW estimate"]
  S --> P["Quenched paths and comparisons"]
  P --> V["Variance and exit lengths"]
  P --> X["PC exit estimates"]
  P --> A["APC localization"]
  A --> U["Stationary variance upper bound"]
  V --> U
  U --> M["Matching stationary variance"]
  X --> T["Cubic MGF and stationary upper tail"]
  X --> I["Compact-uniform stationary inputs"]
  V --> I
  S --> B["Point-source field and shape"]
  I --> C["Cut and deficit recursion"]
  B --> C
  W["Weighted walk estimates"] --> C
  W --> V
  C --> L["Sector induction and point-source LLN"]
```

The stationary variance lower bound and the upper-tail theorem are separate conclusions. The point-source proof uses the variance–exit identity and horizontal and vertical exit estimates directly.

## Probability and the lattice model

| ID | Lean sources | Result |
| --- | --- | --- |
| QNT | [Quantile](../LatticeGrowth/Probability/Quantile.lean) | `lowerQuantile_le_iff`, left continuity, measurability and inverse-transform sampling (`eq:def-quantile`). |
| FIB | [GapSupport](../LatticeGrowth/Probability/GapSupport.lean), [GapKernel](../LatticeGrowth/Probability/GapKernel.lean) | `exists_measurable_gapSelector` and `exists_supported_gapKernel` give a Borel conditional law supported on every attainable fiber (`eq:sigma-v`). |
| ENV | [Height](../LatticeGrowth/Height.lean), [HeightEnvironment](../LatticeGrowth/Model/HeightEnvironment.lean), [BoundaryInputs](../LatticeGrowth/Model/BoundaryInputs.lean), [Realization](../LatticeGrowth/Model/Realization.lean) | Deterministic recursion, finite-rectangle dependence, measurability and transfer from independent inputs (`def:field`). |
| UPD | [Update](../LatticeGrowth/Model/Update.lean), [RandomizedInversion](../LatticeGrowth/Probability/RandomizedInversion.lean) | `pair_eq_quantiles`, `map_pair` and `IsGapKernel.randomized_inverse_of_indepFun` give both parts of `prop:resampling`. |
| STAT | [Frontier](../LatticeGrowth/Model/Frontier.lean), [DownRight](../LatticeGrowth/Model/DownRight.lean), [Stationarity](../LatticeGrowth/Model/Stationarity.lean) | `downRight`, `height_stationarity` and `edge_stationarity` give the joint path and translated field laws. |
| DEC | [Decoupling](../LatticeGrowth/Model/Decoupling.lean) | `boundary_decoupling` characterizes simultaneous additivity of the field (`prop:decoupling-characterization`). |
| COUP | [BoundaryCoupling](../LatticeGrowth/Model/BoundaryCoupling.lean), [StationaryTilts](../LatticeGrowth/Model/StationaryTilts.lean), [TiltMonotonicity](../LatticeGrowth/Model/TiltMonotonicity.lean) | `inputHeight_ae_eq` gives version agreement. `edgeOrdered_of_tilts` compares coupled fields under (M). |
| IDENT | [Moments](../LatticeGrowth/Stationary/Moments.lean), [FiniteBoundaryTilt](../LatticeGrowth/Stationary/FiniteBoundaryTilt.lean), [BoundaryResponse](../LatticeGrowth/Stationary/BoundaryResponse.lean), [RainsEJS](../LatticeGrowth/Stationary/RainsEJS.lean) | `height_mean`, `height_covariance`, `variance_response` and `rains_ejs` relate moments, boundary perturbations and exponential tilts. |

## Quenched paths and boundary estimates

| ID | Lean sources | Result |
| --- | --- | --- |
| PATH | [Finite](../LatticeGrowth/Path/Finite.lean) | `quenchedPathMeasure_singleton`, `eq_boundaryPayoff_of_recursion` and `boundaryPayoff_le_of_super` include the origin and both axes (`def:Q`, `lem:Q-recursion`). |
| PEXIT | [ExitOrder](../LatticeGrowth/Path/ExitOrder.lean), [Crossing](../LatticeGrowth/Path/Crossing.lean), [ExitTranslation](../LatticeGrowth/Path/ExitTranslation.lean) | `exists_ordered_path_coupling`, `quenched_exit_tail_order`, `lastRow_le_iff_lastColumn_gt` and `TransitionFieldStationary.exit_duality`. |
| SLOPE | [UpdateSlope](../LatticeGrowth/Analysis/UpdateSlope.lean), [GapSlopeLimits](../LatticeGrowth/Analysis/GapSlopeLimits.lean), [ConvexMonotonicity](../LatticeGrowth/Analysis/ConvexMonotonicity.lean), [SupportingSlope](../LatticeGrowth/Analysis/SupportingSlope.lean) | Measurable upper Dini slopes, `ConvexOnGaps.monotoneOnGaps`, `hasDerivWithinAt_theta` and `diniRoute_supporting`. |
| CMP | [DiniPaths](../LatticeGrowth/Stationary/DiniPaths.lean), [PathTiltComparison](../LatticeGrowth/Stationary/PathTiltComparison.lean), [BoundaryComparison](../LatticeGrowth/Stationary/BoundaryComparison.lean) | `prop:path-transition-stationarity`, `prop:path-tilt-monotonicity` and `cor:path-boundary-comparison` for the chosen update. |
| WALK | [WeightedWalk](../LatticeGrowth/Analysis/WeightedWalk.lean), [ExitExtraction](../LatticeGrowth/Analysis/ExitExtraction.lean) | The second-moment extraction estimate and `exists_weighted_partialSum_sq_le` handle weights depending on the walk (`lem:seppalainen-boundary-extraction`, `bf:lem:walk`). |
| VEXIT | [VarianceExit](../LatticeGrowth/Stationary/VarianceExit.lean), [TiltedVarianceExit](../LatticeGrowth/Stationary/TiltedVarianceExit.lean) | `variance_exit_lengths` gives both signed formulas. `exists_uniform_tilted_variance_exit_lengths` bounds the remainders uniformly on compact interior tilt sets (`prop:varbound`). |
| CURV | [PolymerConvexity](../LatticeGrowth/Analysis/PolymerConvexity.lean) | `PolymerConvexWith.polymerFactor_le_one` and `convexity_hierarchy` give `lem:tails-local` and `lem:convexity-hierarchy`. |
| BAR | [ExponentialComparison](../LatticeGrowth/Path/ExponentialComparison.lean) | `exponential_boundary_comparison` and `exponential_boundary_comparison_vertical` under PC, and `variance_barrier` under APC. |

## Tilt calculus and structural results

The tilt package spans several modules. Under opposite tilts, the second boundary law is evaluated at $-s$.

| ID | Lean sources | Result |
| --- | --- | --- |
| TILT | [OppositeTilts](../LatticeGrowth/Model/OppositeTilts.lean), [Localization](../LatticeGrowth/KPZ/Localization.lean), [ExitCGFExpansion](../LatticeGrowth/Analysis/ExitCGFExpansion.lean) | `stationaryTiltDomain`, `cgfImbalance` and the signed-step cubic expansion (`eq:exp_tilt`, `eq:J_def`, `eq:Delta_s`). |
| TILT | [TiltSeparation](../LatticeGrowth/KPZ/TiltSeparation.lean), [TiltedVarianceLower](../LatticeGrowth/Stationary/TiltedVarianceLower.lean), [TiltedFourthMoment](../LatticeGrowth/Analysis/TiltedFourthMoment.lean), [VarianceUpper](../LatticeGrowth/KPZ/VarianceUpper.lean) | `deriv_cgf_eq_integral_tilted`, `variance_tilted_mul` and `iteratedDeriv_three_cgf_eq_thirdCumulant_tilted` identify derivatives. Compact sets admit uniform moment and curvature bounds. |
| ORTH | [ConvexOrthogonality](../LatticeGrowth/Analysis/ConvexOrthogonality.lean) | `convex_moment_orthogonality` includes the equality case and endpoint atoms (`lem:convex-orthogonality`). |
| C3 | [Nonlinearity](../LatticeGrowth/Stationary/Nonlinearity.lean), [TiltSeparation](../LatticeGrowth/KPZ/TiltSeparation.lean) | `nonlinearityCoeff_nonneg`, `nonlinearityCoeff_eq_zero_iff_affineOnGaps` and `nonlinearityCoeff_pos` give the sign and affinity criteria. `strictAntiOn_characteristicRatio` gives strict decrease under APC. |
| CLASS | [GaussianCharacterization](../LatticeGrowth/Probability/GaussianCharacterization.lean), [GammaCharacterization](../LatticeGrowth/Probability/GammaCharacterization.lean), [AffineClassification](../LatticeGrowth/Stationary/AffineClassification.lean) | `gaussian_of_indepFun_linear_forms` and `gamma_of_beta_product_representation` supply the characterizations for `cumulant_dichotomy` (Proposition 7.2, `prop:cumulant-dichotomy`). |
| AR | [AffineRegression](../LatticeGrowth/EW/AffineRegression.lean), [Regression](../LatticeGrowth/EW/Regression.lean), [LaplaceUniqueness](../LatticeGrowth/Analysis/LaplaceUniqueness.lean) | `affineRegression_cumulant_characterization` relates the conditional mean, centered cumulant-generating functions and all orders $k\ge3$ (Proposition 8.2, `prop:EW-affine-regression`). |

## Fluctuation theorems

| ID | Lean sources | Result |
| --- | --- | --- |
| BIN | [Binomial](../LatticeGrowth/EW/Binomial.lean), [BinomialLocal](../LatticeGrowth/EW/BinomialLocal.lean), [BinomialMedian](../LatticeGrowth/EW/BinomialMedian.lean), [BinomialShift](../LatticeGrowth/EW/BinomialShift.lean) | `eq_mul_binomialDeviation` solves the recursion. The central atom, median and shift estimates yield the sharp error bound. |
| EW | [Variance](../LatticeGrowth/EW/Variance.lean), [Characteristic](../LatticeGrowth/EW/Characteristic.lean) | `heightVariance_eq_binomial` proves Proposition 8.4 (`prop:EW-variance`) and `heightVariance_characteristic` proves Corollary 8.5 (`cor:EW-characteristic`). |
| PCEXIT | [ExactExit](../LatticeGrowth/KPZ/ExactExit.lean) | `exact_exit_mgf_le_of_Icc`, `exact_exit_fourth_moment_le_of_Icc` and `coupled_boundary_perturbation_mgf_le` (`lem:tails-exit`, `eq:tauX4`, `lem:tails-boundary`). |
| MGF | [CubicMGF](../LatticeGrowth/Analysis/CubicMGF.lean) | `exists_upper_tail_of_cubic_mgf` transfers cubic exponential-moment bounds to matching estimates on the upper tail. |
| TAIL | [ModerateDeviations](../LatticeGrowth/KPZ/ModerateDeviations.lean) | `characteristic_centered_mgf_bounds` (`prop:tails-mgf`) leads to `characteristic_upper_tail_moderate_deviations` (Theorem 9.1, `thm:tails`). |
| LOCAL | [Localization](../LatticeGrowth/KPZ/Localization.lean), [VarianceMaster](../LatticeGrowth/KPZ/VarianceMaster.lean) | `variance_localization` and `variance_master` control the exit tail under APC (`prop:variance-localization`, `prop:variance-master`). |
| VUP | [VarianceUpper](../LatticeGrowth/KPZ/VarianceUpper.lean) | `coupledAnnealedExit_fst_le` and `variance_exits` (`cor:variance-exits`) lead to `characteristic_variance_upper`, the upper bound in Theorem 10.1 (`thm:variance`). |
| VLOW | [TiltSeparation](../LatticeGrowth/KPZ/TiltSeparation.lean), [PrefixBoundaryTilt](../LatticeGrowth/Stationary/PrefixBoundaryTilt.lean), [MixedBoundary](../LatticeGrowth/KPZ/MixedBoundary.lean), [VarianceLower](../LatticeGrowth/KPZ/VarianceLower.lean) | `exists_tilt_separation_and_controls`, `exists_mixedHeight_high_event` and `characteristic_upward_deviation_prob` give `characteristic_variance_matching` (Theorem 10.1, `thm:variance`). |
| PSDEF | [Field](../LatticeGrowth/PointSource/Field.lean) | `BoundaryIntegrable`, `pointSourceHeight`, `pointSource_domination` and `pointSource_memLp_two_and_coarse_bound` (`BI`, `def:point-source`, `bf:prop:domination`). |
| PSINPUT | [VerticalExit](../LatticeGrowth/PointSource/VerticalExit.lean), [StationaryInput](../LatticeGrowth/PointSource/StationaryInput.lean), [Shape](../LatticeGrowth/PointSource/Shape.lean) | `exists_uniform_stationary_input`, `contDiffOn_shapeFunction`, `exists_shape_tangent_plane_bound` and `exists_shape_imbalance_bound` (`bf:lem:stationary-input`, `bf:lem:shape`). |
| PCUT | [Cut](../LatticeGrowth/PointSource/Cut.lean), [Recursion](../LatticeGrowth/PointSource/Recursion.lean) | `ae_pointSource_cut_inequality`, `indepFun_cutPathMeasure_cutLinePointSourceHeights` and `exists_pointSource_deficit_recursion` (`bf:lem:cut`, `bf:lem:recursion`). |
| PS | [ShapeBound](../LatticeGrowth/PointSource/ShapeBound.lean) | `deterministic_sector_induction` and `pointSource_positive_part_bound` combine to give `pointSource_shape_bound` (Theorem 11.5, `bf:thm:main`). |
| LLN | [LawOfLargeNumbers](../LatticeGrowth/PointSource/LawOfLargeNumbers.lean) | `pointSource_lln_l2_rate` and `pointSource_law_of_large_numbers` give mean-square and almost-sure convergence (Corollary 11.9, `bf:cor:lln`). |
