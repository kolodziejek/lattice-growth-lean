# Principal results and assumptions

The table follows the [15 December 2026 manuscript](https://github.com/kolodziejek/lattice-growth-lean/tree/main/manuscript) and links to the library proofs. The declarations in this table are in `LatticeGrowth.ConditionalUpdate` except the affine regression characterization in `LatticeGrowth`. See the [foundations guide](foundations.md) for the model and the [proof index](work-packages.md) for dependencies.

| Manuscript | Result | TeX label | Lean declaration |
| --- | --- | --- | --- |
| Proposition 7.2 | Nonlinearity dichotomy | `prop:cumulant-dichotomy` | [`cumulant_dichotomy`](../LatticeGrowth/Stationary/AffineClassification.lean#L674) |
| Proposition 8.2 | Affine regression | `prop:EW-affine-regression` | [`affineRegression_cumulant_characterization`](../LatticeGrowth/EW/Regression.lean#L826) |
| Proposition 8.4 | Exact variance formula | `prop:EW-variance` | [`heightVariance_eq_binomial`](../LatticeGrowth/EW/Variance.lean#L101) |
| Corollary 8.5 | Variance along the characteristic direction | `cor:EW-characteristic` | [`heightVariance_characteristic`](../LatticeGrowth/EW/Characteristic.lean#L88) |
| Theorem 9.1 | Upper-tail moderate deviations | `thm:tails` | [`characteristic_upper_tail_moderate_deviations`](../LatticeGrowth/KPZ/ModerateDeviations.lean#L861) |
| Theorem 10.1 | Characteristic variance bounds | `thm:variance` | [`characteristic_variance_matching`](../LatticeGrowth/KPZ/VarianceLower.lean#L219) |
| Theorem 11.5 | Point-source growth | `bf:thm:main` | [`pointSource_shape_bound`](../LatticeGrowth/PointSource/ShapeBound.lean#L503) |
| Corollary 11.9 | Law of large numbers | `bf:cor:lln` | [`pointSource_law_of_large_numbers`](../LatticeGrowth/PointSource/LawOfLargeNumbers.lean#L388) |

## Shared notation

Let $X\sim\mu$ and $Y\sim\nu$ be independent, $V=X-Y$ and $\rho=\mathrm{Law}(V)$. Write $a=\operatorname{Var}(X)$, $b=\operatorname{Var}(Y)$ and $p=a/(a+b)$ when the variances exist and $a+b>0$. The fluctuation estimates assume both laws are nondegenerate. The exact Edwards–Wilkinson formula also covers degenerate laws with Lean's convention $0/0=0$.

Write $H$ for the stationary field at zero tilt, $K_\eta(t)=\log\int e^{tx}\,d\eta$ for the cumulant-generating function, and $D(\eta)$ for its finite exponential-moment domain. At a stationary tilt $(s,-s)$ in $\mathcal J=\operatorname{int}(D(\mu)\cap(-D(\nu)))$, the imbalance and characteristic ratio are

$$
\Delta_s(m,n)=mK_\mu''(s)-nK_\nu''(-s),\qquad
\chi(s)=K_\nu''(-s)/K_\mu''(s).
$$

For boundary laws with finite second moments, $\Delta_0(m,n)$ denotes $ma-nb$. The characteristic window (`def:window`) fixes $0<c_0\le C_0$ and $A\ge0$. At real scale $N\ge1$ it contains all integer endpoints $m,n\ge0$ satisfying

$$
c_0N\le\max(m,n)\le C_0N,\qquad |\Delta_s(m,n)|\le AN^{2/3}.
$$

In the two stationary KPZ theorems below, $s=0$ and the constants are uniform over the endpoints, scales and deviation parameters in the stated ranges.

## Structural results

### Stationary fields and boundaries

**Stationarity.** `downRight` proves joint independence and the oriented marginals for finite and infinite paths. `height_stationarity` shifts by any $(k,\ell)$ and subtracts $H_{k,\ell}$. `edge_stationarity` shifts the entire edge field. All three apply to arbitrary real boundary probability laws and extend to opposite tilts with the original update. Under monotonicity (M), `edgeOrdered_of_tilts` compares the coupled fields for fixed admissible tilt pairs $r\le r'$ and $t'\le t$ on one event for all sites.

[Path law](../LatticeGrowth/Model/DownRight.lean) · [Stationarity](../LatticeGrowth/Model/Stationarity.lean) · [Tilted fields](../LatticeGrowth/Model/StationaryTilts.lean) · [Comparison](../LatticeGrowth/Model/TiltMonotonicity.lean)

**Moment identities.** `rectangle_boundary_law` identifies the joint law of the north and east side sums with that of the bottom and left boundary heights. `height_mean` needs finite first absolute moments. `height_covariance` needs finite second moments and proves both identities in `prop:moments`. For `prop:rains-ejs`, `rains_ejs` uses the four admissible exponential moments and the finite boundary likelihood ratio. The identity includes endpoints on either axis and the origin.

[Moments](../LatticeGrowth/Stationary/Moments.lean) · [Finite boundary tilt](../LatticeGrowth/Stationary/FiniteBoundaryTilt.lean) · [Rains–EJS](../LatticeGrowth/Stationary/RainsEJS.lean)

**Boundary response.** Write $M(r,t)=\mathbb E H^{(r,t)}_{m,n}$. Under local exponential moments at zero, `boundary_response` identifies the two partial derivatives at zero with the covariances of the height with its bottom and left boundary heights, respectively. Then `variance_response` proves `prop:boundary-response`.

$$
\operatorname{Var}(H_{m,n})
=-\Delta_0+2\partial_r M(0,0)=\Delta_0+2\partial_t M(0,0).
$$

Under (M), resampling one boundary coordinate at a time proves both covariances nonnegative using only finite second moments. Hence $\operatorname{Var}(H_{m,n})\ge|\Delta_0|$ (`cor:variance-lower-bound`). For $s\in\mathcal J$, `tilted_variance_ge_abs_cgf_imbalance` gives the corresponding lower bound with $|\Delta_s|$.

[Response](../LatticeGrowth/Stationary/BoundaryResponse.lean) · [Coordinate resampling](../LatticeGrowth/Analysis/CoordinateCovariance.lean) · [Lower bound](../LatticeGrowth/Stationary/VarianceLower.lean) · [Tilted lower bound](../LatticeGrowth/Stationary/TiltedVarianceLower.lean)

**Boundary decoupling.** For arbitrary boundary laws, simultaneous almost-sure additivity $H_{m,n}=H_{m,0}+H_{0,n}$ on the quadrant is equivalent to $X=g(V)$ almost surely for some Borel $g$, and to a point-mass conditional law for $\rho$-almost every gap. The proof selects a measurable factor by Fubini, then compares the conditional law with the corresponding Dirac kernel. The pointwise recursion transfers the one-cell criterion to all sites on a single full event. [`boundary_decoupling`](../LatticeGrowth/Model/Decoupling.lean) uses the canonical product environment. `boundary_decoupling_of_cell_laws` takes the one-cell laws for general realizations (`prop:decoupling-characterization`).

### Quenched paths and comparisons

For each deterministic transition field $q$, `quenchedPathMeasure` gives the full path law in `def:Q`, including deterministic axes and the empty path. Its first-step formula yields the running-reward representation and rectangle comparison in `lem:Q-recursion`. Ordered arrays admit a coupling of both whole paths with the horizontal exit increasing and the vertical exit decreasing (`lem:monotone-tauY`).

For a stationary transition field, $m>0$ and $n,k,\ell\ge0$, the random probabilities $Q_{m+k,n}(\tau_X\le k)$ and $Q_{m,n+\ell}(\tau_Y>\ell)$ have the same distribution (`lem:exit_duality`). For the selected quantile, the measurable upper Dini slope in $[0,1]$ defines the route. The resulting `diniTransitionField_stationarity`, `dini_exit_translation` and `dini_exit_duality` establish `prop:path-transition-stationarity`.

[Finite paths](../LatticeGrowth/Path/Finite.lean) · [Order](../LatticeGrowth/Path/ExitOrder.lean) · [Crossing](../LatticeGrowth/Path/Crossing.lean) · [Translation and duality](../LatticeGrowth/Path/ExitTranslation.lean) · [Upper Dini route](../LatticeGrowth/Analysis/UpdateSlope.lean) · [Support-restricted slopes](../LatticeGrowth/Analysis/GapSlopeLimits.lean) · [Model path laws](../LatticeGrowth/Stationary/DiniPaths.lean)

**Microscopic convexity.** `ConvexOnGaps.monotoneOnGaps` proves `lem:convexity-implies-monotonicity` on the entire attainable gap set. Under (C), the product law supplies bounds on $\theta_u(v)-v$ in right tails and on $\theta_u(v)$ in left tails. Convexity and the support of the two output increments rule out a secant of $\theta_u$ with slope outside $[0,1]$. With at least two gap points, `hasDerivWithinAt_theta` and `diniRoute_supporting` give the inward derivative and its supporting line (`lem:convex-supporting-slopes`).

[Tail witnesses](../LatticeGrowth/Analysis/ConvexTail.lean) · [Convexity implies M](../LatticeGrowth/Analysis/ConvexMonotonicity.lean) · [Supporting slopes](../LatticeGrowth/Analysis/SupportingSlope.lean)

**Path comparison.** Under (C), `path_tilt_monotonicity` orders the down-step probabilities and both exit tails on a single common-uniform event for admissible pairs $r\le r'$ and $t'\le t$, endpoints and thresholds. For supported boundary data with common bulk uniforms put $G=\widehat H-H$. Then `path_boundary_comparison` gives

$$
\mathbb E_Q G_{\tau_X,\tau_Y}\le G_{m,n}\le\mathbb E_{\widehat Q} G_{\tau_X,\tau_Y}.
$$

Each expectation uses its corresponding quenched law (`prop:path-tilt-monotonicity`, `cor:path-boundary-comparison`).

[Tilt comparison](../LatticeGrowth/Stationary/PathTiltComparison.lean) · [Boundary comparison](../LatticeGrowth/Stationary/BoundaryComparison.lean)

### Nonlinearity and affine regression

**Nonlinearity dichotomy (Proposition 7.2, `prop:cumulant-dichotomy`).** Assume both laws are nondegenerate with finite third absolute moments. Under (C), `cumulant_dichotomy` gives $C_3=\kappa_3(\mu)/a+\kappa_3(\nu)/b\ge0$, where $\kappa_3$ is the third centered moment. The following three conditions are equivalent.

1. $C_3=0$.
2. Every $\theta_u$ with $0<u<1$ is affine on the attainable gap set.
3. Both laws are Gaussian, or up to simultaneous reflection they are the laws of $\tau_1+\Gamma_1$ and $\tau_2-\Gamma_2$ for independent gamma variables of common scale and real shifts $\tau_1,\tau_2$.

The proof uses `convex_moment_orthogonality`, including atoms at the endpoints of the sign-change interval. For the Gaussian case, `gaussian_of_indepFun_linear_forms` derives the characteristic functions locally and extends them by iteration. For a finite endpoint, `gamma_of_beta_product_representation` identifies the gamma laws through the Laplace transform of the sum. The right endpoint case uses the reflected joint law, avoiding a pointwise reflection identity at atoms.

Approximate polymer convexity (APC) implies strict positivity of $C_3$. Applying the third-cumulant identity to opposite tilts gives $-\frac{d}{ds}\log\chi(s)=C_3(\mu^{(s)},\nu^{(-s)})$. Thus `strictAntiOn_characteristicRatio` gives strict decrease on $\mathcal J$.

[Convex orthogonality](../LatticeGrowth/Analysis/ConvexOrthogonality.lean) · [Nonlinearity](../LatticeGrowth/Stationary/Nonlinearity.lean) · [Gaussian characterization](../LatticeGrowth/Probability/GaussianCharacterization.lean) · [Gamma characterization](../LatticeGrowth/Probability/GammaCharacterization.lean) · [Dichotomy](../LatticeGrowth/Stationary/AffineClassification.lean) · [Characteristic ratio](../LatticeGrowth/KPZ/TiltSeparation.lean)

**Affine regression (Proposition 8.2, `prop:EW-affine-regression`).** Assume both laws are nondegenerate and $0\in\operatorname{int}(D(\mu)\cap D(\nu))$. Write $\overline K_Z(t)=\log\mathbb E[\exp(t(Z-\mathbb EZ))]$. The theorem `affineRegression_cumulant_characterization` proves equivalence of the following conditions.

1. The conditional mean satisfies $\mathbb E[X\mid V]=\mathbb EX+p(V-\mathbb EV)$ almost surely (AR).
2. On a neighborhood of zero, $\overline K_{-Y}=r\overline K_X$ for some $r>0$. The second derivatives force $r=b/a$.
3. For every integer $k\ge3$, $\kappa_k(\mu)/a+(-1)^{k+1}\kappa_k(\nu)/b=0$.

The proof uses uniqueness of local Laplace transforms via complex analyticity and characteristic functions. The gamma characterization also uses the one-sided version.

[Local Laplace uniqueness](../LatticeGrowth/Analysis/LaplaceUniqueness.lean) · [Affine regression characterization](../LatticeGrowth/EW/Regression.lean)

### Variance and exit lengths

Under (C) and finite fourth moments, let $e_X=\mathbb E[\mathbb E_{Q_{m,n}}\tau_X]$ and $e_Y=\mathbb E[\mathbb E_{Q_{m,n}}\tau_Y]$. The inner expectation fixes the environment and the outer one averages over its stationary law. Then `variance_exit_lengths` proves both formulas of `prop:varbound` at every endpoint.

| Exit used | Height variance | Bound on the absolute remainder |
| --- | --- | --- |
| Vertical | $\Delta_0+2b\,e_Y+R^Y_{m,n}$ | $16\sqrt{\mathbb E[Y^4]}\sqrt n$ |
| Horizontal | $-\Delta_0+2a\,e_X+R^X_{m,n}$ | $16\sqrt{\mathbb E[X^4]}\sqrt m$ |

On either axis, `variance_exit_lengths_on_axes` gives $R^X_{m,n}=R^Y_{m,n}=0$ under (M) and finite second moments alone.

In the interior, resampling one increment bounds its covariance with the height by two weighted quenched exit tails. The weights arising from the squared resampling difference have mean equal to the corresponding boundary variance. The $L^2$ extraction estimate bounds the expected absolute sum of centered i.i.d. increments with decreasing random weights in $[0,1]$ by $2\sqrt{n\operatorname{Var}(Z)}$, even when the weights depend on the entire walk.

On the common-uniform coupling, `tilted_variance_exit_lengths` applies the same two bounds at each admissible opposite tilt $(s,-s)$ whose tilted laws have finite fourth moments. For a compact $K\subset\mathcal J$, `exists_uniform_tilted_variance_exit_lengths` supplies one constant for both axes, every $s\in K$ and every endpoint. The variance coefficients are $K_\mu''(s)$ and $K_\nu''(-s)$.

[Annealed exits](../LatticeGrowth/Stationary/MeanExit.lean) · [Coordinate resampling](../LatticeGrowth/Stationary/ExitResampling.lean) · [Quenched extraction](../LatticeGrowth/Analysis/ExitExtraction.lean) · [Variance–exit theorem](../LatticeGrowth/Stationary/VarianceExit.lean) · [Tilted fourth moments](../LatticeGrowth/Analysis/TiltedFourthMoment.lean) · [Coupled estimates](../LatticeGrowth/Stationary/TiltedVarianceExit.lean)

## Four fluctuation results

### Edwards–Wilkinson variance

Under AR and finite second moments, `heightVariance_eq_binomial` proves Proposition 8.4 (`prop:EW-variance`). On the axes the variances are $ma$ and $nb$. For every $m,n\ge0$,

$$
\operatorname{Var}(H_{m,n})=(a+b)\,\mathbb E|B_{m+n}-n|,\qquad B_L\sim\operatorname{Bin}(L,p).
$$

For nondegenerate laws, `heightVariance_characteristic` (Corollary 8.5, `cor:EW-characteristic`) gives a constant $C=C(\mu,\nu)$ such that for $L=m+n\ge1$,

$$
\left|\operatorname{Var}(H_{m,n})-\sqrt{2abL/\pi}\right|
\le C(1+\Delta_0(m,n)^2)/\sqrt L .
$$

The proof transfers AR to the averaged update and uses independence of the fresh uniform from both predecessor heights to derive a two-neighbor recursion. Pascal’s identity gives the same recursion for the binomial expectation, including zero trials. De Moivre’s identity and the logarithmic Stirling remainder control the mean-centered absolute deviation. An integer binomial mean is a median. Comparing distributions at neighboring integer means bounds the discrepancy of the central CDF by the largest atom, which in turn controls the shift from $Lp$ to $n$.

[Regression](../LatticeGrowth/EW/AffineRegression.lean) · [Fresh uniform](../LatticeGrowth/EW/FreshCell.lean) · [Variance recursion and solution](../LatticeGrowth/EW/Variance.lean) · [Characteristic estimate](../LatticeGrowth/EW/Characteristic.lean)

### Stationary upper-tail moderate deviations

Under polymer convexity (PC) and $0\in\operatorname{int}(D(\mu)\cap D(\nu))$, `characteristic_upper_tail_moderate_deviations` proves Theorem 9.1 (`thm:tails`). There exist $c,C>0$ such that throughout the zero-tilt characteristic window, for every $N\ge1$ and $1\le t\le cN^{2/3}$,

$$
c e^{-Ct^{3/2}}\le\mathbb P(H_{m,n}-\mathbb EH_{m,n}\ge tN^{1/3})\le C e^{-ct^{3/2}} .
$$

Both inequalities concern the **upper** tail. The horizontal exit estimate `exact_exit_mgf_le` and the coupled boundary perturbation estimate `coupled_boundary_perturbation_mgf_le` give `lem:tails-exit` and `lem:tails-boundary`. Combining these with the Rains–EJS identity at $(-\delta,0)$ and $C_3>0$ gives `characteristic_centered_mgf_bounds` (`prop:tails-mgf`). For $0\le\lambda\le\lambda_0$ and all $N\ge1$ in the same window, the bounds have the form

$$
c\exp(cN\lambda^3)\le\mathbb E[\exp(\lambda(H_{m,n}-\mathbb EH_{m,n}))]\le C\exp(CN\lambda^3).
$$

The scalar theorem `exists_upper_tail_of_cubic_mgf` converts these bounds to the probability estimate.

[Exact PC exits](../LatticeGrowth/KPZ/ExactExit.lean) · [Scalar MGF-to-tail transfer](../LatticeGrowth/Analysis/CubicMGF.lean) · [Moderate deviations](../LatticeGrowth/KPZ/ModerateDeviations.lean)

### Stationary characteristic variance

Under APC and $0\in\operatorname{int}(D(\mu)\cap D(\nu))$, `characteristic_variance_matching` proves Theorem 10.1 (`thm:variance`). There exist $c,C>0$ and $N_0\ge1$ such that throughout the zero-tilt characteristic window, for all $N\ge N_0$,

$$
cN^{2/3}\le\operatorname{Var}(H_{m,n})\le CN^{2/3}.
$$

**Upper bound.** The curvature implications are $\mathrm{PC}\Rightarrow\mathrm{APC}\Rightarrow\mathrm C\Rightarrow\mathrm M$. Under APC the comparison `variance_barrier` has an exponential correction proportional to $(m+n)r^3$ in the exponent. On the common-uniform coupling, `variance_localization` bounds the exceptional event with prefactor $mn$. Exit translation, ordered coupled tilts, the Rains–EJS identity and a uniform cubic expansion then give `variance_master`.

Summing at $\epsilon\asymp N^{-1/3}$ bounds the mean horizontal exit. The two variance–exit identities give the vertical exit mean and the upper bound in `variance_exits` (`cor:variance-exits`). For the prescribed small tilts and endpoint ranges the resulting estimate is

$$
|\Delta_s|\le\operatorname{Var}(H^{(s,-s)}_{m,n})\le|\Delta_s|+CN^{2/3}.
$$

[Curvature hierarchy](../LatticeGrowth/Analysis/PolymerConvexity.lean) · [Exponential comparisons](../LatticeGrowth/Path/ExponentialComparison.lean) · [Localization](../LatticeGrowth/KPZ/Localization.lean) · [CGF expansion](../LatticeGrowth/Analysis/ExitCGFExpansion.lean) · [Master exit bound](../LatticeGrowth/KPZ/VarianceMaster.lean) · [Variance upper bound](../LatticeGrowth/KPZ/VarianceUpper.lean)

**Lower bound.** At tilt $(-\epsilon,\epsilon)$ with $\epsilon=\vartheta N^{-1/3}$, strict positivity of $C_3$ and uniform curvature give a positive mean separation of order $\vartheta^2 N^{1/3}$. The mixed field retains the tilted vertical increments only on the first $\lceil R\vartheta N^{2/3}\rceil$ sites. The exit-mean and localized APC estimates together with Chebyshev’s inequality yield `exists_mixedHeight_high_event`. A change of measure on that finite prefix and Cauchy–Schwarz transfer the event to the original law, giving `characteristic_upward_deviation_prob` and `characteristic_variance_lower`.

[Tilt separation](../LatticeGrowth/KPZ/TiltSeparation.lean) · [Prefix boundary tilt](../LatticeGrowth/Stationary/PrefixBoundaryTilt.lean) · [Mixed boundary](../LatticeGrowth/KPZ/MixedBoundary.lean) · [Variance lower and matching bounds](../LatticeGrowth/KPZ/VarianceLower.lean)

### Point-source growth and law of large numbers

Let $o=(1,1)$, $L=|z|_1$ and

$$
\ell_s(z)=z_1K_\mu'(s)+z_2K_\nu'(-s),\qquad
\mathfrak f(z)=\inf_{s\in\mathcal J}\ell_s(z).
$$

Assume both laws are nondegenerate and satisfy PC and boundary integrability (BI). The interior opposite-tilt domain $\mathcal J$ must be nonempty and can exclude zero.

**Point-source theorem.** For every compact $J_0\subset\mathcal J$, `pointSource_shape_bound` (Theorem 11.5, `bf:thm:main`) gives $C>0$ and $L_0\in\mathbb N$ such that for all $z\in\mathbb N_{>0}^2$ with $L\ge L_0$ and $z_1/z_2\in\chi(J_0)$, the height $H^\square_{o+z}$ is square integrable and

$$
\mathbb E[(H^\square_{o+z}-\mathfrak f(z))^2]\le CL^{2/3},\qquad
\operatorname{Var}(H^\square_{o+z})\le CL^{2/3}.
$$

**Law of large numbers.** Fix $x,y>0$ and $\lambda\in\mathcal J$ with $x/y=\chi(\lambda)$. Then `pointSource_law_of_large_numbers` (Corollary 11.9, `bf:cor:lln`) proves the following limit in $L^2$ and almost surely along natural $N$.

$$
\frac{H^\square_{\lfloor Nx\rfloor,\lfloor Ny\rfloor}}{N}
\longrightarrow\mathfrak f(x,y)=\ell_\lambda(x,y).
$$

The extended field `pointSourceHeightEReal` takes the value $-\infty$ on the exterior axes. For the real sequence, `pointSourceAbsHeight` uses zero on those axes. Both floored coordinates are eventually positive, so this convention affects only finitely many indices. The theorem includes convergence in `eLpNorm` and in mean square. The squared error is $O(N^{-4/3})$ by `pointSource_lln_l2_rate`.

#### Proof of the point-source estimates

1. **Rewards and comparison.** The first-row and first-column rewards are the extended infima of $\theta_u(v)$ and $\theta_u(v)-v$ over attainable gaps. `BoundaryIntegrable` requires almost-sure finiteness of both and square integrability of their real values. The first sums start at index 2 and $U_{1,1}$ is unused. The comparison `pointSource_domination` uses common bulk uniforms and subtracts the stationary height at $o$. The recentered field has the stationary law. This gives the positive-part bound, together with the stationary variance estimate.
2. **Uniform stationary estimates.** `exact_exit_fourth_moment_le_of_Icc` controls the horizontal exit. The vertical argument keeps the original update. It uses `diniTransitionField_le_of_tilts`, `quenched_exit_tail_order` and `exponential_boundary_comparison_vertical`, followed by Cauchy–Schwarz, `rains_ejs_commonUniform` and `dini_exit_translation`. The result is `exact_vertical_exit_fourth_moment_le_of_Icc`. For compact interior tilt sets and $|\Delta_s(m,n)|\le A(m+n)^{2/3}$, `exists_uniform_stationary_input` bounds the variance by $C(m+n)^{2/3}$ and the annealed fourth moment of $\tau_X+\tau_Y$ by $C(m+n)^{8/3}$ (`bf:lem:stationary-input`). Neither BI nor $0\in\mathcal J$ is needed for this lemma.
3. **Shape and weighted walks.** The reward means give a lower bound for all the linear functions $\ell_s$ on the quadrant. The shape is finite, concave and positively homogeneous there. It is $C^2$ on the characteristic sector. `exists_shape_tangent_plane_bound` and `exists_shape_imbalance_bound` give the two quadratic errors of `bf:lem:shape`. The dyadic fourth-moment estimate `exists_weighted_partialSum_sq_le` allows the weights to depend on the entire walk (`bf:lem:walk`).
4. **Cut and recursion.** Fresh boundary inputs and common bulk uniforms strictly northeast of a cut yield `ae_pointSource_cut_inequality`. The entire quenched path law is independent of the joint family of point-source heights along both cut lines (`bf:lem:cut`). For a half-size cut the exit induces a random displacement $w$ with $L/3\le |w|_1\le q_0L$ for a fixed $q_0<1$. The fourth moment of the change in normalized direction is $O(L^{-4/3})$. These estimates enter `exists_pointSource_deficit_recursion` (`bf:lem:recursion`).
5. **Sector induction.** `deterministic_sector_induction` bounds the negative-part $L^2$ norm on an enlarged direction interval using the distance to its complement. The original compact sector has positive margin. Combining both parts gives the mean-square bound. For the LLN, the displacement is $(\lfloor Nx\rfloor,\lfloor Ny\rfloor)-o$. Local Lipschitz continuity controls rounding, and summability of the normalized squared error gives almost-sure convergence.

[Field](../LatticeGrowth/PointSource/Field.lean) · [Vertical exit](../LatticeGrowth/PointSource/VerticalExit.lean) · [Stationary input](../LatticeGrowth/PointSource/StationaryInput.lean) · [Shape](../LatticeGrowth/PointSource/Shape.lean) · [Weighted walks](../LatticeGrowth/Analysis/WeightedWalk.lean) · [Cut](../LatticeGrowth/PointSource/Cut.lean) · [Recursion](../LatticeGrowth/PointSource/Recursion.lean) · [Shape bound](../LatticeGrowth/PointSource/ShapeBound.lean) · [LLN](../LatticeGrowth/PointSource/LawOfLargeNumbers.lean)

The scope covers the principal results and their supporting lemmas. Model-specific curvature verifications, the example table, further comparison corollaries and conjectures lie outside this scope.
