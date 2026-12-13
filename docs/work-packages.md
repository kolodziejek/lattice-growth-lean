# Proof packages and dependencies

The IDs below are the common vocabulary for issues, branches and handoffs. Each module path is relative to `LatticeGrowth/`; it is a proposed ownership boundary until the first implementation lands. The source of a claim is the TeX label in the row. The [foundation contracts](foundations.md) and [result contracts](results.md) give the proof steps and the hypotheses that travel with each handoff.

**Checked packages.** All principal proof packages in this table — QNT, FIB, ENV, UPD, STAT, DEC, COUP, IDENT, BIN, EW, PATH, PEXIT, SLOPE, CMP, VEXIT, TILT, WALK, MGF, CURV, BAR, PCEXIT, TAIL, LOCAL, VUP, ORTH, C3, CLASS, AR, VLOW, PSDEF, PSINPUT, PCUT, PS, and LLN — have checked declarations in this source tree. The [foundation contracts](foundations.md) and [result contracts](results.md) link the proofs. GitHub issues track assignments and PRs track completion.

## Independent starts

| ID | Owner module | Pinned source | First deliverable and acceptance test |
| --- | --- | --- | --- |
| QNT | `Probability/Quantile` | `eq:def-quantile` | Lower real quantile for an interior uniform level. Prove the CDF threshold equivalence, then left continuity in the level, inverse transform, closed-support membership and joint measurability for a Markov kernel. Test a law with atoms. |
| FIB | `Probability/GapKernel` | `eq:sigma-v` | Realize a scalar conditional kernel for (gap, horizontal increment) with support on every valid fiber. Prove the support/Borel and measurable selector lemmas first. Keep both statements about null fibers and ordinary disintegration. |
| ENV | `Model/BoundaryInputs`, `Model/HeightEnvironment` | `def:field` | Lift the existing deterministic height to independent boundary and interior coordinates. Prove finite-rectangle dependence and measurability for a measurable cell rule. Give the canonical product-space realization or a law-transfer lemma for general independent inputs. |
| PATH | `Path/Finite` | `def:Q`, `lem:Q-recursion` | Checked as `quenchedPathMeasure_singleton`, `eq_boundaryPayoff_of_recursion` and `boundaryPayoff_le_of_super`, including the origin and both axes. |
| TILT | Reconciled across `Model/OppositeTilts`, `Stationary/TiltedVarianceLower`, `Analysis/TiltedFourthMoment`, `Analysis/ExitCGFExpansion`, `KPZ/TiltSeparation`, `PointSource/StationaryInput`, `EW/Regression` | `eq:tilts`, `eq:exp_tilt`, `eq:Delta_s` | Checked and reconciled ([Issue #6](https://github.com/kolodziejek/lattice-growth-lean/issues/6)): signed opposite-tilt domain `stationaryTiltDomain` (`eq:J_def`), CGF imbalance `cgfImbalance` (`eq:Delta_s`), tilted CGF shift (`cgf_tilted_mul`), interior derivatives (`deriv_cgf_eq_integral_tilted`, `variance_tilted_mul`, `iteratedDeriv_three_cgf_eq_thirdCumulant_tilted`), characteristic-ratio derivative and strict decrease (`characteristicRatio`, `hasDerivAt_log_characteristicRatio`, `strictAntiOn_characteristicRatio`), compact-uniform higher CGF derivative/curvature bounds and signed-step cubic expansion (`Analysis/ExitCGFExpansion`), uniform tilted fourth moments (`Analysis/TiltedFourthMoment`), compact-interior margin extraction (`exists_Icc_margin_of_compact_stationaryTiltDomain`), and reflected/centered all-order cumulants (`EW/Regression`). No unproved TILT gaps remain. |
| BIN | `EW/Binomial` | `eq:EW-binomial-variance`, `eq:gLp` | Checked as `eq_mul_binomialDeviation`, including both axes. The central mass, median and displacement estimates are checked in `EW/BinomialLocal`, `EW/BinomialMedian` and `EW/BinomialShift`. |
| ORTH | `Analysis/ConvexOrthogonality` | `lem:convex-orthogonality` | Checked as `integral_sq_mul_nonneg_of_convexOn`, `integral_sq_mul_eq_zero_iff_of_convexOn`, `convex_moment_orthogonality` and `convex_moment_orthogonality_id`, deriving Borel measurability automatically on real intervals and handling atoms at both sign-change endpoints. |
| WALK | `Analysis/WeightedWalk` | `lem:seppalainen-boundary-extraction`, `bf:lem:walk` | Checked ([Issue #9](https://github.com/kolodziejek/lattice-growth-lean/issues/9)): both the L² extraction (`Analysis/WeightedWalk`, `Analysis/ExitExtraction`) and the L⁴ dyadic weighted partial-sum bound (`integral_weighted_partialSum_sq_finset_le`, `integral_weighted_partialSum_tsum_le`, `exists_weighted_partialSum_sq_le`) for arbitrary walk-dependent weights `∑ q_k ≤ 1` and all `L > 0`. |
| MGF | `Analysis/CubicMGF` | `prop:tails-mgf`, `eq:upper-tail` | Checked as `upper_tail_le_of_cubic_mgf`, `upper_tail_ge_of_cubic_mgf` and `exists_upper_tail_of_cubic_mgf`, including the explicit real parameter interval and the factor of two for the second-moment argument. |

All independent starting packages in this table (including reconciled TILT #6 and the L⁴ part of WALK #9) are checked in Lean.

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
| CURV | `Analysis/PolymerConvexity` | SLOPE | Checked as `PolymerConvexWith`, `ApproxPolymerConvexWith`, `PolymerConvexWith.polymerFactor_le_one` (`lem:tails-local`) and `convexity_hierarchy` (`lem:convexity-hierarchy`, $\text{PC}\Rightarrow\text{APC}\Rightarrow\text{C}$). Opposite-tilt persistence is checked in `KPZ/VarianceUpper`. |
| BAR | `Path/ExponentialComparison` | CMP, CURV | Checked as `exponential_boundary_comparison`, `exponential_boundary_comparison_subset` (`lem:exponential-boundary-comparison`), `variance_barrier`, `variance_barrier_rect` and `variance_barrier_of_good_rect` (`lem:variance-barrier`). |
| C3 | `Stationary/Nonlinearity` | ORTH, CURV, UPD | Checked as `nonlinearityCoeff_nonneg`, `nonlinearityCoeff_eq_zero_iff_affineOnGaps` (`prop:cumulant-dichotomy`(i)(a)$\leftrightarrow$(b)) and `nonlinearityCoeff_pos` (`prop:cumulant-dichotomy`(ii)), excluding binary affine slopes under APC by product independence without importing external classification theorems. |
| CLASS | `Stationary/AffineClassification`, `Probability/GaussianCharacterization`, `Probability/GammaCharacterization` | C3 | Checked as `GaussianOrShiftedGammaPair`, `gaussian_of_indepFun_linear_forms`, `gamma_of_beta_product_representation`, `gaussianOrShiftedGammaPair_of_affineOnGaps`, `nonlinearityCoeff_eq_zero_of_gaussianOrShiftedGammaPair`, `affineOnGaps_iff_gaussianOrShiftedGammaPair`, `nonlinearityCoeff_eq_zero_iff_gaussianOrShiftedGammaPair`, and `ConditionalUpdate.cumulant_dichotomy` (`prop:cumulant-dichotomy`, finite third absolute moments only). |
| AR | `EW/Regression`, `Analysis/LaplaceUniqueness` | UPD, TILT | Checked as `eq_of_mgf_eventuallyEq_zero`, `eq_of_mgf_eventuallyEq_of_mem_interior`, `eq_of_laplace_eventuallyEq_pos`, `centeredCGF_eq_cgf_sub_mean`, `cumulantCoeff_three_eq_nonlinearityCoeff`, `centeredCGF_ratio_eq_variance_div`, `centeredCGF_eventuallyEq_iff_cumulantCoeff_eq_zero`, `affineRegression_iff_centeredCGF_eventuallyEq`, and `affineRegression_cumulant_characterization` (`prop:EW-affine-regression`). |
| EW | `EW/Variance` | STAT, BIN, AR (definition) | Checked as `heightVariance_succ_succ` and `heightVariance_eq_binomial`. The sharp estimate in `cor:EW-characteristic` is checked as `ConditionalUpdate.heightVariance_characteristic`. |
| PCEXIT | `KPZ/ExactExit` | IDENT, BAR, TILT | Checked as `exact_exit_one_point_le`, `exact_exit_cubic_tail_le_of_Icc`, `exact_exit_mgf_le_of_Icc`, `exact_exit_mgf_le`, `exact_exit_mgf_le_of_zero_mem` (`lem:tails-exit`), `exact_exit_fourth_moment_le_of_Icc` (`eq:tauX4` in `bf:lem:stationary-input`) and `coupled_boundary_perturbation_mgf_le_of_convex` (requiring only `0 ∈ int(𝒟(μ))`), `coupled_boundary_perturbation_mgf_le` (`lem:tails-boundary`). `exact_exit_mgf_le_of_Icc` and `exact_exit_fourth_moment_le_of_Icc` apply on arbitrary compact interior opposite-tilt intervals without requiring `0 ∈ 𝒥`. |
| TAIL | `KPZ/ModerateDeviations` | PCEXIT, C3, MGF | Checked as `characteristic_centered_mgf_bounds` (`prop:tails-mgf`) and `characteristic_upper_tail_moderate_deviations` (`thm:tails`, `eq:upper-tail`) on the full deviation interval `1 ≤ t ≤ c N^{2/3}` for all `N ≥ 1`. |
| LOCAL | `KPZ/Localization`, `KPZ/VarianceMaster` | IDENT, BAR, TILT | Checked as `variance_localization` (`prop:variance-localization`), `ae_variance_master_gap_cutoff`, and `variance_master` (`prop:variance-master`), using the uniform cubic CGF expansion in `Analysis/ExitCGFExpansion`. |
| VUP | `KPZ/VarianceUpper` | LOCAL, VEXIT | Checked as `coupledAnnealedExit_fst_le`, `variance_exits` and `variance_exits_zero` (`cor:variance-exits`, including off-window imbalance and both exit means), and `characteristic_variance_upper` (upper half of `thm:variance`). |
| VLOW | `KPZ/TiltSeparation`, `Stationary/PrefixBoundaryTilt`, `KPZ/MixedBoundary`, `KPZ/VarianceLower` | VUP, C3 | Checked as `exists_tiltedMeanPhi_secondDeriv_bounds`, `exists_tilt_separation_and_controls`, `integral_height_prefix_tilt`, `exists_prefixTiltDensity_sq_bound`, `measureReal_height_ge_of_mixedHeight`, `exists_mixedHeight_high_event`, `characteristic_upward_deviation_prob`, `characteristic_variance_lower` and `characteristic_variance_matching` (`thm:variance`, `eq:variance-matching`). |
| PSDEF | `PointSource/Field` | COUP, SLOPE, IDENT, CMP | Checked as `rewardA_ereal`, `rewardB_ereal`, `rewardA`, `rewardB`, `BoundaryIntegrable`, `boundaryIntegrable_iff_integrable_sq_add`, `pointSourceHeight`, `pointSourceAbsHeight`, `pointSourceHeightEReal`, `pointSourceAbsHeight_unique`, `ae_pointSource_admissible`, `pointSource_domination`, `coupledHeight_recentered_identDistrib`, `integral_rewards_le_deriv_cgf`, and `pointSource_memLp_two_and_coarse_bound` (`eq:aubu_def`, `BI`, `bf:eq:rewards`, `def:point-source`, `bf:prop:domination`). |
| PSINPUT | `PointSource/VerticalExit`, `PointSource/StationaryInput`, `PointSource/Shape` | PCEXIT, VUP, C3, PSDEF (shape only) | Checked as `exact_vertical_exit_one_point_le`, `exact_vertical_exit_fourth_moment_le_of_Icc`, `memLp_coupledHeight_oppositeTilt`, `exists_uniform_stationary_input` (`bf:lem:stationary-input`, with `MemLp 2` and `Integrable`, without BI or `0 ∈ 𝒥`), `shapeLinear`, `shapeFunction`, `characteristicTilt`, `contDiffOn_shapeFunction`, `exists_shape_tangent_plane_bound`, `exists_shape_imbalance_bound`, and `exists_shapeFunction_lipschitzOn_compact_sector` (`bf:eq:shape`, `bf:lem:shape`). |
| PCUT | `PointSource/Cut`, `PointSource/Recursion` | PSDEF, PSINPUT, WALK, CMP | Checked as `ae_pointSource_cut_inequality`, `indepFun_cutPathMeasure_cutLinePointSourceHeights` (`bf:lem:cut`), `cutKernel`, `cutKernel_eq_zero_of_notMem`, `mem_exitTargets_of_cutKernel_pos`, `pointSourceDeficit`, and `exists_pointSource_deficit_recursion` (`bf:lem:recursion`). |
| PS | `PointSource/ShapeBound` | PCUT | Checked as `ConditionalUpdate.deterministic_sector_induction`, `pointSourceDeficit_coarse_bound`, `pointSource_positive_part_bound`, and `ConditionalUpdate.pointSource_shape_bound` (`bf:thm:main`, including `MemLp 2`, full mean-square error with bias, and variance bound). |
| LLN | `PointSource/LawOfLargeNumbers` | PS | Checked as `pointSource_lln_l2_rate` and `ConditionalUpdate.pointSource_law_of_large_numbers` (`bf:cor:lln`, including eventual off-axis floors, `MemLp 2`, `eLpNorm` and mean-square `L²` convergence, and almost-sure convergence). |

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
| TILT, AR | `Mathlib.Probability.Moments.Tilted`, `Mathlib.Probability.Moments.MGFAnalytic`, `Mathlib.Probability.Moments.ComplexMGF` | Checked in `Analysis/LaplaceUniqueness`, `EW/Regression`, `Analysis/ExitCGFExpansion`, `KPZ/TiltSeparation`, and `PointSource/StationaryInput`. |
| WALK | `MeasureTheory.maximal_ineq` in `Mathlib.Probability.Martingale.OptionalStopping` | Checked in `Analysis/WeightedWalk` for both the L² extraction (`lem:seppalainen-boundary-extraction`) and the L⁴ dyadic bound (`bf:lem:walk`). |
| BIN | `Mathlib.Probability.Distributions.Binomial`, `Mathlib.Analysis.SpecialFunctions.Stirling` | Checked in `EW/Binomial`, `EW/BinomialLocal`, `EW/BinomialMedian`, and `EW/BinomialShift`. |
| CLASS | Kagan–Linnik–Rao, Theorem 3.1.1 (`KLR`), and Lukacs (1955, `Lukacs55`) | Checked locally in Lean without external axioms in `Probability/GaussianCharacterization`, `Probability/GammaCharacterization`, and `Stationary/AffineClassification`. |
| MGF | The proof following `prop:tails-mgf` cites LS23, Proposition A.1 | Checked in `Analysis/CubicMGF` using exponential Markov and a Paley–Zygmund second-moment estimate with explicit `2λ` domain tracking. |

Useful build references are the [pinned mathlib sources](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib) and the [Lake manual](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
