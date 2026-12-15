# Conditional updates and the lattice model

The manuscript fixes a Borel conditional law in [`eq:sigma-v`](https://github.com/kolodziejek/lattice-growth-lean/blob/manuscript-v6-arxiv1/manuscript/v6-arxiv1/manuscript.tex#L407-L414). This choice matters when comparing two fields driven by the same uniforms or evaluating an update at an exceptional gap. The Lean model separates the deterministic recursion, the conditional update and the probability law of the inputs.

## Conditional law and support

Let $X\sim\mu$ and $Y\sim\nu$ be independent, $V=X-Y$, $\rho=\mathrm{Law}(V)$, $A=\operatorname{supp}\mu$, $B=\operatorname{supp}\nu$ and $S=A-B$. The structure [`ConditionalUpdate μ ν`](../LatticeGrowth/Model/Update.lean) contains a scalar Markov kernel $K$ on the reals with two properties.

1. The joint law of $(V,X)$ is $\rho(dv)K(v,dx)$.
2. For **every** $v\in S$, the kernel satisfies $K(v,A\cap(v+B))=1$.

The conditional law of the pair is the image of $K(v,\cdot)$ under $x\mapsto(x,x-v)$. The attainable gap set $S$ is Borel and has full $\rho$-measure. Its closure is $\operatorname{supp}\rho$. The recursion uses $S$ itself, which need not be closed in general.

**Existence.** Starting with a regular conditional distribution of $X$ given $V$, `exists_supported_gapKernel` repairs any exceptional attainable fibers. For each such gap the selector takes the least point of $A\cap(v+B)\cap[-n,n]$ for the first natural $n$ making that compact set nonempty. The selector is Borel. Replacing the kernel on those fibers by the corresponding point masses preserves the joint law.

[Gap set and selector](../LatticeGrowth/Probability/GapSupport.lean) · [Disintegration and kernel](../LatticeGrowth/Probability/GapKernel.lean)

## Quantiles and resampling

For $0<u<1$, the update $\theta_u(v)$ is the lower quantile of $K(v,\cdot)$. Its defining threshold, `lowerQuantile_le_iff`, holds at atoms and across CDF plateaus.

$$
Q_\eta(u)\le x \quad\Longleftrightarrow\quad u\le F_\eta(x).
$$

This characterization yields left continuity in the level, joint measurability for a kernel, and inverse-transform sampling. The closed fiber ensures that $\theta_u(v)\in A$ and $\theta_u(v)-v\in B$ at every attainable gap. Translation gives the second conditional quantile in `eq:G12_diff`.

For an independent uniform $U$, `map_pair` proves that $(\theta_U(V),\theta_U(V)-V)$ has law $\mu\otimes\nu$ (`prop:resampling`, part i). Part ii uses a randomized probability integral transform conditional on the gap. A product-law identity alone would allow replacing $u$ by $1-u$, which could change the heights on the same input array. The specified lower quantile fixes the coupling.

[Lower quantiles](../LatticeGrowth/Probability/Quantile.lean) · [Paired update](../LatticeGrowth/Model/Update.lean) · [Randomized inversion](../LatticeGrowth/Probability/RandomizedInversion.lean)

## Recursion and stationarity

The origin has height zero. Boundary sums supply the two axes. At an interior site the input gap is the south height minus the west height. The update adds $\theta$ of that gap to the west height (`def:field`, `eq:bulk_recursion`). In the Lean environment, `.bulk i j` supplies site $(i+1,j+1)$. Edges are indexed by their starting coordinates.

[Deterministic recursion](../LatticeGrowth/Height.lean) · [Rectangle dependence and measurability](../LatticeGrowth/Model/HeightEnvironment.lean) · [Independent inputs](../LatticeGrowth/Model/BoundaryInputs.lean)

A finite southwest-closed set of cells determines a frontier with one edge per column and per row. `measurePreserving_frontierEnvironment` preserves the joint product law of these edges and the unused uniforms. Every finite selection of edges on a down-right path fits into such a frontier. This yields `downRight` for finite and infinite paths. A downward traversal records the vertical increment in the positive coordinate direction.

The translated environment gives the whole-field identities `height_stationarity` and `edge_stationarity`. Shifting the origin to $(k,\ell)$ requires subtracting $H_{k,\ell}$ from shifted heights. The edge field needs only the coordinate shift. `hasLaw_inputs_of_independent` transfers the canonical input law to other probability spaces.

[Frontier invariant](../LatticeGrowth/Model/Frontier.lean) · [Path geometry](../LatticeGrowth/Model/DownRightPath.lean) · [Down-right law](../LatticeGrowth/Model/DownRight.lean) · [Translated field](../LatticeGrowth/Model/Stationarity.lean) · [General input spaces](../LatticeGrowth/Model/Realization.lean)

## Conditional law versions and exponential tilts

**Arbitrary versions.** Two disintegrations agree on a single $\rho$-full set of gaps, simultaneously for all quantile levels. Every stationary incoming gap has law $\rho$. An induction over countably many cells gives `inputHeight_ae_eq`, equality of the whole quadrant on one full event with the same inputs.

**Regular versions.** Assumption (M) makes each quantile slice nondecreasing and 1-Lipschitz on $S$. The full set of agreement is dense in $S$, so two such versions agree at every attainable gap, including null fibers. `height_eq_of_monotoneOnGaps` gives deterministic equality for all admissible inputs. The curvature hypotheses (C), (PC) and (APC) and the point-source infima all refer to the same update.

**Opposite tilts.** At tilt $(s,-s)$ the joint density relative to the original boundary pair is proportional to $\exp(sV)$. The supports and the conditional kernel stay fixed. `measurePreserving_boundaryQuantileEnvironment` gives the joint law when the boundary quantiles change and the bulk uniforms remain the same. For general boundary tilts, a likelihood ratio for an endpoint involves only the boundary coordinates of its finite rectangle.

[Version agreement and opposite tilts](../LatticeGrowth/Model/StationaryTilts.lean) · [Regular versions](../LatticeGrowth/Model/RegularVersion.lean) · [Common uniforms](../LatticeGrowth/Model/BoundaryCoupling.lean) · [Finite change of measure](../LatticeGrowth/Stationary/FiniteBoundaryTilt.lean)

## Paths and comparisons

For a fixed transition array $q$, `quenchedPathMeasure` gives a reverse walk that steps down with probability $q$ and left with probability $1-q$. Motion on the axes is deterministic. The law includes the empty path. First-step conditioning gives the boundary-payoff representation and comparison principle in `lem:Q-recursion`.

Under (M) the attainable gap set is closed. Affine interpolation across its bounded gaps gives a measurable upper Dini slope in $[0,1]$. At an isolated gap with a successor this is the forward secant. A finite right endpoint uses left secants. Under (C) the selected slope gives a supporting line. These facts connect the deterministic walk to the random path measure used in the height comparisons.

[Finite paths](../LatticeGrowth/Path/Finite.lean) · [Interpolation](../LatticeGrowth/Analysis/GapInterpolation.lean) · [Slope limits](../LatticeGrowth/Analysis/GapSlopeLimits.lean) · [Routing rule](../LatticeGrowth/Analysis/UpdateSlope.lean) · [Supporting lines](../LatticeGrowth/Analysis/SupportingSlope.lean)

The [results guide](results.md) gives the comparison inequalities and [variance–exit identities](results.md#variance-and-exit-lengths). The point-source lower comparison uses the defining reward infima directly. The full additive and multiplicative variational representations, example catalogue and sufficient log-concavity criteria lie outside the principal-results scope.
