# Principal results and proof contracts

The table in the manuscript introduction selects four fluctuation results. The law of large numbers is its stated point-source consequence. Use the TeX labels below to find each quantifier, sign convention and proof in the pinned source. The stationary field laws, tilted comparisons, moment identities, Rains–EJS identity and boundary-decoupling characterization are checked. The Edwards–Wilkinson variance formula and its sharp characteristic estimate are checked. The KPZ and point-source targets and the remaining structural classifications are open.

## Shared notation

Take independent $X\sim\mu$ and $Y\sim\nu$, put $V=X-Y$ and $\rho=\mathrm{Law}(V)$. All fluctuation targets require **both** boundary laws to be nondegenerate. Write $a=\mathrm{Var}(X)$, $b=\mathrm{Var}(Y)$ and $p=a/(a+b)$ where second moments exist. $H$ denotes the stationary field at zero tilt. Write $K_\eta(t)=\log\int e^{tx}\,d\eta$, $D(\eta)$ for its finite MGF domain, and $\mathcal J=\operatorname{int}(D(\mu)\cap(-D(\nu)))$. At a stationary tilt $(s,-s)$ in this interval,

$$
\Delta_s(m,n)=mK_\mu''(s)-nK_\nu''(-s),\qquad
\chi(s)=K_\nu''(-s)/K_\mu''(s).
$$

`def:window` means $0<c_0\le C_0$, $A\ge0$, $N\ge1$, integer coordinates $m,n\ge0$, $c_0N\le\max(m,n)\le C_0N$, and $|\Delta_s(m,n)|\le AN^{2/3}$. Use real scales and deviation parameters where the manuscript states inequalities and natural indices for lattice coordinates. Choose constants before quantifying over endpoints, scale and deviation.

## Structural results

**Stationary field and tilts.** `downRight` proves joint independence and the oriented marginals for finite and infinite paths. `height_stationarity` shifts by any $(k,l)$ and subtracts $H_{k,l}$. `edge_stationarity` shifts the entire edge field. All three apply to arbitrary real boundary probability laws and extend to opposite tilts with the original update. Under (M), `edgeOrdered_of_tilts` compares the two coupled fields for fixed admissible pairs $a\leq a'$ and $b'\leq b$ on one event for all sites. [Path law](../LatticeGrowth/Model/DownRight.lean) · [Stationarity](../LatticeGrowth/Model/Stationarity.lean) · [Tilted fields](../LatticeGrowth/Model/StationaryTilts.lean) · [Comparison](../LatticeGrowth/Model/TiltMonotonicity.lean)

**Stationary identities.** `rectangle_boundary_law` identifies the joint law of the north and east side sums with that of the bottom and left boundary heights. `height_mean` needs finite first absolute moments. `height_covariance` needs finite second moments and proves both identities in `prop:moments`. For `prop:rains-ejs`, `rains_ejs` uses the four admissible exponential moments and the finite boundary likelihood ratio. The identity includes endpoints on either axis and the origin. [Moments](../LatticeGrowth/Stationary/Moments.lean) · [Finite boundary tilt](../LatticeGrowth/Stationary/FiniteBoundaryTilt.lean) · [Rains–EJS](../LatticeGrowth/Stationary/RainsEJS.lean)

**Boundary response and the variance lower bound.** For the common-uniform coupling, write $M(a,b)=\mathbb E H^{(a,b)}_{m,n}$, $V=\operatorname{Var}(H_{m,n})$ and $\Delta_0=m\operatorname{Var}(X)-n\operatorname{Var}(Y)$. Under local exponential moments at zero, `boundary_response` identifies $\partial_a M(0,0)$ and $\partial_b M(0,0)$ with the covariances of the height with its bottom and left boundary heights, respectively. Then `variance_response` gives $V=-\Delta_0+2\partial_a M(0,0)=\Delta_0+2\partial_b M(0,0)$ (`prop:boundary-response`). Under (M), independent resampling of each boundary coordinate proves the two covariances nonnegative using only finite second moments. Hence $V\ge|\Delta_0|$ (`cor:variance-lower-bound`). For $s\in\mathcal J$, `tilted_variance_ge_abs_cgf_imbalance` gives the lower half of `eq:variance-upper` with $\Delta_s=mK''_\mu(s)-nK''_\nu(-s)$ and the original update on common uniforms. [Response](../LatticeGrowth/Stationary/BoundaryResponse.lean) · [Coordinate resampling](../LatticeGrowth/Analysis/CoordinateCovariance.lean) · [Lower bound](../LatticeGrowth/Stationary/VarianceLower.lean) · [Tilted lower bound](../LatticeGrowth/Stationary/TiltedVarianceLower.lean)

**Quenched paths and exits.** For each deterministic transition field $q$, `quenchedPathMeasure` gives the full path law in `def:Q`(i), including deterministic axes and the empty path. Its first-step formula gives the running-reward representation and rectangle comparison in `lem:Q-recursion`. Ordered arrays admit a coupling of both whole paths with the horizontal exit increasing and the vertical exit decreasing (`lem:monotone-tauY`). The crossing equivalence excludes the endpoint. For a stationary random transition field, the quenched probabilities $Q_{m+k,n}(\tau_X\le k)$ and $Q_{m,n+\ell}(\tau_Y>\ell)$ have the same distribution (`lem:exit_duality`). Whole-field stationarity and the exit translations also hold for any jointly measurable routing rule applied to the uniform and incoming gap of the opposite-tilted stationary model. For the chosen lower quantile, (M) makes the gap set closed. Its affine interpolation has a jointly measurable upper Dini derivative in $[0,1]$. On an isolated gap edge its value is the adjacent secant, and at one-sided accumulation points it equals the limsup along the support. The finite maximum uses left secants. The resulting `diniTransitionField_stationarity`, `dini_exit_translation` and `dini_exit_duality` establish `prop:path-transition-stationarity` for the actual model. [Finite paths](../LatticeGrowth/Path/Finite.lean) · [Order](../LatticeGrowth/Path/ExitOrder.lean) · [Crossing](../LatticeGrowth/Path/Crossing.lean) · [Translation and duality](../LatticeGrowth/Path/ExitTranslation.lean) · [Upper Dini route](../LatticeGrowth/Analysis/UpdateSlope.lean) · [Support-restricted slopes](../LatticeGrowth/Analysis/GapSlopeLimits.lean) · [Model path laws](../LatticeGrowth/Stationary/DiniPaths.lean)

**Microscopic convexity and path comparison.** `ConvexOnGaps.monotoneOnGaps` proves `lem:convexity-implies-monotonicity` for the chosen version on the entire attainable gap set. The proof uses the product law to bound one conditional quantile somewhere in every nonempty gap tail. A rising secant would force linear growth there by convexity. Recombining two pairs of supported output increments produces arbitrarily distant attainable gaps, so the same contradiction also covers bounded supports. With at least two gap points, `hasDerivWithinAt_theta` and `diniRoute_supporting` give the ordinary inward derivative and its supporting line (`lem:convex-supporting-slopes`). [Tail witnesses](../LatticeGrowth/Analysis/ConvexTail.lean) · [Convexity implies M](../LatticeGrowth/Analysis/ConvexMonotonicity.lean) · [Supporting slopes](../LatticeGrowth/Analysis/SupportingSlope.lean)

For $a\le a'$ and $b'\le b$, `path_tilt_monotonicity` orders the down-step probabilities and both exit tails on a single common-uniform event, simultaneously over admissible parameters, endpoints and thresholds. For arbitrary supported boundary data with common bulk uniforms, put $G=\widehat H-H$. Then `path_boundary_comparison` gives $\mathbb E_Q G_{\tau_X,\tau_Y}\le G_{m,n}\le\mathbb E_{\widehat Q} G_{\tau_X,\tau_Y}$, with each expectation taken under its corresponding quenched law. These are `prop:path-tilt-monotonicity` and `cor:path-boundary-comparison`. [Tilt comparison](../LatticeGrowth/Stationary/PathTiltComparison.lean) · [Boundary comparison](../LatticeGrowth/Stationary/BoundaryComparison.lean)

**Boundary decoupling** (`prop:decoupling-characterization`). For arbitrary boundary probability laws, simultaneous almost-sure additivity $H_{m,n}=H_{m,0}+H_{0,n}$ on the quadrant is equivalent to $X=g(V)$ almost surely for some Borel $g$, and to a point-mass conditional law for $\rho$-almost every gap. The proof selects a measurable factor by Fubini, then compares the conditional law with the corresponding Dirac kernel. The pointwise height recursion transfers the one-cell criterion to all sites on a single full event. `ConditionalUpdate.boundary_decoupling` uses the canonical product environment. The transferable version `boundary_decoupling_of_cell_laws` takes the one-cell input laws verified for any independent realization of the manuscript's inputs. [Checked theorem](../LatticeGrowth/Model/Decoupling.lean)

**Nonlinearity** (`prop:cumulant-dichotomy`). Require both laws to be nondegenerate with finite third *absolute* moments. Here the third cumulant is the third centered moment. The CGF derivative description applies in the exponential moment domain. Under C, $C_3=\kappa_3(\mu)/a+\kappa_3(\nu)/b\ge0$. Vanishing is equivalent to every $\theta_u$ being affine on the gap support and equivalent to the Gaussian pair or to translated oppositely signed independent gamma variables of common scale, up to simultaneous reflection. Under APC, $C_3>0$.

1. Prove `lem:convex-orthogonality` independently. An integrable convex $h$ orthogonal to $1,V$ has $\mathbb E[V^2 h(V)]\ge0$ under $\mathbb E[(1+V^2)|h(V)|]<\infty$, with equality exactly when $h(V)=0$ almost surely. Include atoms at the two possible sign-change endpoints.
2. Apply it to the normalized affine combination of the two conditional means in `eq:cumulant-convex-moment`. When $C_3=0$, extend affine regression to the whole support by continuity. The midpoint convexity defects for $\theta_u$ are nonnegative and integrate to zero. Left continuity in the lower-quantile level upgrades this to every $u\in(0,1)$.
3. Give the classification its own proof package. On full real support the affine quantiles have a common slope $p\in(0,1)$. Two independent linear forms lead to the Darmois–Skitovich characterization. At a finite endpoint write the shifted nonnegative variables as $(BW,(1-B)W)$ in law with $B$ independent of $W$. Prove positivity of both variables first, then apply Lukacs' characterization. Use a reflected *joint law* for a finite right endpoint to avoid a pointwise lower-quantile identity at atoms. Verify reverse implications using third cumulants. Each external characterization needs a checked theorem or a local proof.
4. A shorter route to the strict APC part is available for independent proof review. If $C_3=0$, step 2 gives $\theta_U(v)=A+ Bv$ with $0\le B\le1$, where $(A,B)$ is a measurable function of $U$, independent of $V$. Recover the coefficients by evaluating at two distinct gaps. For fixed $u$ and two ordered gaps at distance $h>0$, $r^{-2}\log\mathcal B_{r,u}\to B(u)(1-B(u))h^2/2$. APC bounds it above by $C_{\rm APC}r$ for all sufficiently small $r$. Hence $B\in\{0,1\}$. Put $m=\mathbb E V$ and $D=A+Bm$. The resampled independent outputs are $X'=D+B(V-m)$ and $Y'=D-m-(1-B)(V-m)$. Independence from the centered gap and $B(1-B)=0$ give $0=\operatorname{Cov}(X',Y')=\operatorname{Var}(D)$. Thus $D=d$ is constant a.s., and $(X'-d)(Y'-d+m)=0$ a.s. Independence and nondegeneracy give positive probability to both factors being nonzero simultaneously, a contradiction. This proof cut avoids putting the two external classification theorems on the KPZ critical path. Its Lean implementation is open.

**Affine regression** (`prop:EW-affine-regression`). Under exponential moments for both laws about zero, AR is equivalent to proportional centered cumulant-generating functions of $-Y$ and $X$ near zero, with factor $b/a$, and to $C_k=0$ for every $k\ge3$, where $C_k=\kappa_k(\mu)/a+(-1)^{k+1}\kappa_k(\nu)/b$. AR itself is $\mathbb E[X\mid V]=\mathbb E X+p(V-\mathbb EV)$ almost surely. Use a finite signed measure on $V$ weighted by the regression residual, uniqueness of its bilateral Laplace transform, and analyticity for the Taylor coefficients. A zero third cumulant alone is insufficient here. The checked EW variance theorem assumes AR directly and is available independently of this characterization.

### Variance and exit lengths

Under (C) and finite fourth moments, let $e_X=\mathbb E[\mathbb E_{Q_{m,n}}\tau_X]$ and $e_Y=\mathbb E[\mathbb E_{Q_{m,n}}\tau_Y]$. The inner expectation fixes the environment and the outer one averages over its stationary law. With $a=\operatorname{Var}(X)$, $b=\operatorname{Var}(Y)$ and $\Delta_0=ma-nb$, `variance_exit_lengths` proves both formulas of `prop:varbound` at every endpoint. [Annealed exits](../LatticeGrowth/Stationary/MeanExit.lean) · [Stationary variance–exit theorem](../LatticeGrowth/Stationary/VarianceExit.lean)

| Exit used | Height variance | Bound on the absolute remainder |
| --- | --- | --- |
| Vertical | $\Delta_0+2b\,e_Y+R^Y_{m,n}$ | $16\sqrt{\mathbb E[Y^4]}\sqrt n$ |
| Horizontal | $-\Delta_0+2a\,e_X+R^X_{m,n}$ | $16\sqrt{\mathbb E[X^4]}\sqrt m$ |

On either axis, `variance_exit_lengths_on_axes` gives $R^X_{m,n}=R^Y_{m,n}=0$ under (M) and finite second moments alone.

In the interior, resampling one increment bounds its covariance with the height by two weighted quenched exit tails. The weights arising from the squared resampling difference have mean equal to the corresponding boundary variance. The $L^2$ extraction estimate bounds the expected absolute sum of centered i.i.d. increments with decreasing random weights in $[0,1]$ by $2\sqrt{n\operatorname{Var}(Z)}$, even when the weights depend on the entire walk. It applies to both quenched exit sums. The point-source lemma `bf:lem:walk`, which uses a fourth-moment dyadic estimate to control a weighted sum of absolute partial sums in $L^2$, remains open. [Coordinate resampling](../LatticeGrowth/Stationary/ExitResampling.lean) · [Weighted walks](../LatticeGrowth/Analysis/WeightedWalk.lean) · [Quenched extraction](../LatticeGrowth/Analysis/ExitExtraction.lean) · [WALK issue #9](https://github.com/kolodziejek/lattice-growth-lean/issues/9)

On the common-uniform coupling, `tilted_variance_exit_lengths` applies the same two bounds at each admissible opposite tilt $(s,-s)$ whose tilted laws have finite fourth moments. It uses the original update, the actual coupled height variance, and the annealed means of its quenched exits. For a compact $K\subset\mathcal J$, `exists_uniform_tilted_variance_exit_lengths` supplies one constant for both axes, every $s\in K$ and every endpoint. The variance coefficients are $K_\mu''(s)$ and $K_\nu''(-s)$. [Tilted fourth moments](../LatticeGrowth/Analysis/TiltedFourthMoment.lean) · [Coupled variance–exit estimates](../LatticeGrowth/Stationary/TiltedVarianceExit.lean)

## Four fluctuation results

### Edwards–Wilkinson variance

**Checked.** `prop:EW-variance` assumes AR and finite second moments. On the axes the variances are $ma$ and $nb$. For every $m,n\ge0$,

$$
\mathrm{Var}(H_{m,n})=(a+b)\,\mathbb E|B_{m+n}-n|,\qquad B_L\sim\mathrm{Bin}(L,p).
$$

For nondegenerate laws, the checked `cor:EW-characteristic` gives a constant $C=C(\mu,\nu)$ such that for $L=m+n\ge 1$,

$$
\left|\mathrm{Var}(H_{m,n})-\sqrt{2abL/\pi}\right|
\le C(1+\Delta_0(m,n)^2)/\sqrt L .
$$

The joint product law of the independent boundary increments defines AR through a conditional expectation. The checked proof transfers it to the averaged update, uses independence of the fresh uniform from both predecessor heights, and obtains the two-neighbor recursion. Pascal’s identity gives the recursion for the binomial expectation, including zero trials. For the sharp estimate, De Moivre’s identity and the logarithmic Stirling remainder control the mean-centered absolute deviation. An integer binomial mean is a median. Comparing the distributions at neighboring integer means bounds the discrepancy of the central CDF by the largest atom, which in turn controls the shift from $Lp$ to $n$. The final constant is uniform over all endpoints and all genuine update versions for the given laws. [Characteristic estimate](../LatticeGrowth/EW/Characteristic.lean) · [Regression](../LatticeGrowth/EW/AffineRegression.lean) · [Fresh uniform](../LatticeGrowth/EW/FreshCell.lean) · [Variance recursion and solution](../LatticeGrowth/EW/Variance.lean)

### Stationary upper-tail moderate deviations

**Target.** `thm:tails` assumes PC with parameter $\gamma>0$ and $0\in\operatorname{int}(D(\mu)\cap D(\nu))$. In the characteristic window at zero tilt there are $c,C>0$ such that for every $N\ge1$ and $1\le t\le cN^{2/3}$,

$$
c e^{-Ct^{3/2}}\le\mathbb P(H_{m,n}-\mathbb EH_{m,n}\ge tN^{1/3})\le C e^{-ct^{3/2}} .
$$

**Proof split.** Use `lem:tails-exit` (annealed exponential moment of the horizontal exit, uniform on an interior tilt interval), `lem:tails-boundary` (finite coupled boundary response), the Rains–EJS identity, and $C_3>0$ to prove `prop:tails-mgf`. It gives $c\exp(cN\lambda^3)\leq \mathbb E[\exp(\lambda(H-\mathbb EH))]\leq C\exp(CN\lambda^3)$, for $0\le\lambda\le\lambda_0$. Track the fourth-order Taylor remainder and absorb $N^{2/3}\lambda^2$ into an arbitrarily small multiple of $N\lambda^3$ plus a constant. Prove the generic MGF-to-tail step separately using exponential Markov and a second-moment bound for $e^{\lambda(H-\mathbb EH)}$. Check $2\lambda\le\lambda_0$ when choosing $\lambda$ proportional to $\sqrt t\,N^{-1/3}$. Both inequalities concern the **upper** tail.

### Stationary characteristic variance

**Target.** `thm:variance` assumes APC and the same exponential moment condition at zero. There are $c,C>0$ and $N_0$ such that $cN^{2/3}\le\mathrm{Var}(H_{m,n})\le CN^{2/3}$ for $N\ge N_0$ and all endpoints in the zero-tilt window. Any constants controlling localization may depend on the APC parameters.

**Upper-bound package.** Combine `lem:variance-barrier` and `prop:variance-localization`. The pathwise exponential correction is proportional to $(m+n)r^3$ and the exceptional probability has a prefactor $mn$. Use exit translation, ordered coupled tilts and the Rains–EJS identity to prove `prop:variance-master`. Sum at $\epsilon\asymp N^{-1/3}$ to bound the horizontal exit mean. The two variance–exit identities in `prop:varbound`, with fourth-moment errors $O(\sqrt m)$ and $O(\sqrt n)$, give the vertical exit mean and the upper half of the tilted bound $|\Delta_s|\le\mathrm{Var}(H^{(s,-s)}_{m,n})\le|\Delta_s|+CN^{2/3}$ in `cor:variance-exits`. The exact lower half is checked for all endpoints as `tilted_variance_ge_abs_cgf_imbalance`. The checked compact-uniform remainder bounds come from `exists_uniform_tilted_variance_exit_lengths`. This route accommodates the one-sided gap cutoff in APC.

**Lower-bound package.** Tilt to $(-\epsilon,\epsilon)$ with $\epsilon=\vartheta N^{-1/3}$. Strict positivity of $C_3$ and compact-tilt Taylor bounds give positive mean separation of order $\vartheta^2 N^{1/3}$. Retain the tilted vertical increments only through $\lceil R\vartheta N^{2/3}\rceil$. Use the exit means, localized comparison and the variance upper bound to obtain a positive-probability high event for the mixed field. Transfer via the finite product density on boundary inputs, whose second moment is bounded by $\exp(C\vartheta^3)$. Fix $R,\vartheta$ before $N_0$. The final change-of-measure display calls the event both $E_N$ and $E_4$ in the draft. Use its explicit height inequality throughout.

### Point-source growth and law of large numbers

**Target.** `bf:thm:main` assumes PC, BI and $\mathcal J\ne\varnothing$. BI requires finite second moments of the two possibly extended infima $\mathfrak a_U=\inf_v\theta_U(v)$ and $\mathfrak b_U=\inf_v(\theta_U(v)-v)$. Establish their a.s. finiteness before converting to reals. The source $o=(1,1)$ has height zero and uses no weight. For $z\in\mathbb N_{>0}^2$ set $L=|z|_1$ and

$$
\ell_s(z)=z_1K'_\mu(s)+z_2K'_\nu(-s),\qquad
\mathfrak f(z)=\inf_{s\in\mathcal J}\ell_s(z).
$$

For each nontrivial compact interval $J_0\subset\mathcal J$, there are $C,L_0$ such that for $L\ge L_0$ and $z_1/z_2\in\chi(J_0)$,

$$
\mathbb E[(H^\square_{o+z}-\mathfrak f(z))^2]\le CL^{2/3},\qquad
\mathrm{Var}(H^\square_{o+z})\le CL^{2/3}.
$$

1. Construct the field using the first-row and first-column sums, with $-\infty$ on the axes represented separately. `bf:prop:domination` gives common-bulk domination by a stationary increment field and a coarse second moment under C and BI. Opposite tilts preserve the update. Recenter the stationary estimates at an interior tilt and obtain compact-uniform constants by finite covering. This preserves the theorem's domain even when zero is outside $\mathcal J$.
2. Use $\chi'=-\chi C_3<0$ to obtain the unique minimizing tilt on the characteristic sector. `bf:lem:shape` gives the quadratic tangent-plane error. `bf:lem:stationary-input` uses only the tilted upper variance bound and the exit exponential moment to get fourth exit moments of order $L^{8/3}$. In the coordinate interchange for the vertical exit use the order between left and right slopes, with separate finite endpoint checks. These steps yield the positive-part bound by domination.
3. `bf:lem:cut` couples a new stationary boundary with the shared uniforms strictly northeast of a cut. Prove independence of its quenched path law from the point-source heights along the two cut lines. `bf:lem:walk` bounds randomly weighted partial sums using fourth moments and a dyadic maximal inequality. The weights may depend on the walk. The application uses $L\ge1$, so $\lceil L^{2/3}\rceil\le2L^{2/3}$ there.
4. Combine the two preceding inputs with `bf:lem:recursion` for the negative-part $L^2$ norm $F(z)$. A half-size cut and random exit produce $w$ with $L/3\le |w|_1\le q_0L$ for fixed $q_0<1$, and fourth angular deviation $O(L^{-4/3})$. Close by strong induction on $L$, bounding $F(z)$ by $BL^{1/3}/\delta(z)^2$, where $\delta(z)$ is distance of its normalized direction to the enlarged sector's complement. The compact target sector has positive margin. A recursion at a single fixed direction would miss the random exits.
5. `bf:cor:lln` states that for each $x,y>0$ and $\lambda\in\mathcal J$ with $x/y=\chi(\lambda)$, $H^\square_{\lfloor Nx\rfloor,\lfloor Ny\rfloor}/N\to\mathfrak f(x,y)=\ell_\lambda(x,y)$ in $L^2$ and almost surely along natural $N$. Apply the bound with $z_N=(\lfloor Nx\rfloor,\lfloor Ny\rfloor)-o$ eventually strictly positive. Homogeneity and local Lipschitz continuity account for rounding. Chebyshev and Borel–Cantelli use the summable $O(N^{-4/3})$ squared error.

The example table, model-specific curvature verifications, further comparison corollaries and conjectures have no independent release requirement. Appendix lemmas enter when a target imports them. In particular, the stationary estimates supply the point-source variance upper bound and exit moments without requiring the completed stationary lower variance or the final moderate-deviation theorem.
