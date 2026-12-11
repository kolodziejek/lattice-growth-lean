# Lattice growth in Lean

This project formalizes the main results of *KPZ and Edwards-Wilkinson scale fluctuation bounds for a generalized class of lattice growth models* by Bartosz Kołodziejek, Evan Sorensen and Xiaolin Zeng. The authors construct a stationary lattice growth rule from two boundary laws. The formalization follows how assumptions on that rule lead to different fluctuation scales.

**Checked in Lean.** Proposition 2.2 proves that the conditional-quantile update preserves the product law of two independent boundary increments and admits a randomized inverse, including for atomic laws. Proposition 2.12 characterizes exactly when the whole height field is the sum of its two boundary heights. The construction provides a supported kernel for every pair of real probability laws and realizes the independent inputs on a product space. [Forward update](LatticeGrowth/Model/Update.lean) · [Randomized inverse](LatticeGrowth/Probability/RandomizedInversion.lean) · [Boundary decoupling](LatticeGrowth/Model/Decoupling.lean)

Propositions 2.8 and 2.9 give mutual independence along every deterministic down-right path and translation invariance of the entire recentered height field. Corollary 2.10 extends these laws to opposite boundary tilts. The rectangle boundary law gives the mean, both covariance identities and the Rains–EJS exponential-moment formula. Under assumption (M), fields constructed from the same uniforms satisfy the manuscript’s edge and gap comparisons. [Down-right paths](LatticeGrowth/Model/DownRight.lean) · [Stationarity](LatticeGrowth/Model/Stationarity.lean) · [Opposite tilts](LatticeGrowth/Model/StationaryTilts.lean) · [Coupled comparisons](LatticeGrowth/Model/TiltMonotonicity.lean) · [Moments](LatticeGrowth/Stationary/Moments.lean) · [Rains–EJS](LatticeGrowth/Stationary/RainsEJS.lean)

**Variance and boundary tilts.** With exponential moments near zero, differentiating the stationary mean height in either boundary tilt gives the covariance with that boundary height. Under (M) and finite second moments, both covariances are nonnegative, giving $\operatorname{Var}(H_{m,n}) \ge |m\operatorname{Var}(X)-n\operatorname{Var}(Y)|$ at every endpoint. The lower bound also holds throughout the interior opposite-tilt domain with the corresponding tilted variances. [Boundary response](LatticeGrowth/Stationary/BoundaryResponse.lean) · [Variance lower bound](LatticeGrowth/Stationary/VarianceLower.lean) · [Opposite tilts](LatticeGrowth/Stationary/TiltedVarianceLower.lean)

**Backward paths.** For any fixed array of down-step probabilities, the edge products define a probability law on complete paths. Lean verifies the boundary-payoff representation and comparison, a coupling that orders both exit coordinates, and the exit translations. For a random array, stationarity of its joint law gives the manuscript’s exit duality in distribution. [Path law and recursion](LatticeGrowth/Path/Finite.lean) · [Ordered exits](LatticeGrowth/Path/ExitOrder.lean) · [Translation and duality](LatticeGrowth/Path/ExitTranslation.lean)

**The model’s transition probabilities.** Under (M), the attainable gaps form a closed set. Interpolating the chosen quantile across its gaps gives a measurable upper Dini slope in $[0,1]$. At a finite greatest gap the model uses the left slope. Regular conditional-quantile versions yield the same routing rule, even at exceptional gaps. On the common-uniform coupling, the entire transition field is stationary under every admissible opposite tilt, and the two exit translations and exit duality hold for the resulting quenched path law. [Slope construction](LatticeGrowth/Analysis/UpdateSlope.lean) · [Isolated and accumulation points](LatticeGrowth/Analysis/GapSlopeLimits.lean) · [Stationary path law](LatticeGrowth/Stationary/DiniPaths.lean)

**Convex updates and exit comparison.** Microscopic convexity (C) implies (M) for the chosen conditional quantile on every attainable gap. Its selected one-sided derivative is nondecreasing and defines a supporting line. Increasing the bottom tilt and decreasing the left tilt orders the horizontal and vertical exit tails in opposite directions. For any two supported boundary inputs with shared bulk uniforms, their endpoint height difference lies between the expected boundary differences under the two respective path laws. [Convexity implies monotonicity](LatticeGrowth/Analysis/ConvexMonotonicity.lean) · [Supporting slopes](LatticeGrowth/Analysis/SupportingSlope.lean) · [Tilted exits](LatticeGrowth/Stationary/PathTiltComparison.lean) · [Boundary perturbations](LatticeGrowth/Stationary/BoundaryComparison.lean)

**Variance and exit lengths.** Under (C) and finite fourth moments, the expected exit length on either axis determines the stationary height variance up to an explicit error. The vertical formula adds the boundary variance imbalance and has error of order $\sqrt n$. The horizontal formula subtracts the imbalance and has error of order $\sqrt m$. On either axis both formulas are exact. The error constants can be chosen uniformly over compact subsets of the interior opposite-tilt domain. [Signed identities and bounds](docs/results.md#variance-and-exit-lengths) · [Stationary proof](LatticeGrowth/Stationary/VarianceExit.lean) · [Coupled opposite tilts](LatticeGrowth/Stationary/TiltedVarianceExit.lean)

**Edwards–Wilkinson variance.** Under affine regression and finite second moments, Lean verifies the two-neighbor variance recursion and its exact solution at every endpoint, given by $\operatorname{Var}(H_{m,n})=(a+b)\mathbb E|B_{m+n}-n|$, where $a,b$ are the boundary variances and $B_L$ has the binomial law with success probability $a/(a+b)$. For nondegenerate boundary laws the proof also gives the sharp characteristic-direction estimate, with the paper’s leading constant and a uniform error of order $(1+(ma-nb)^2)/\sqrt{m+n}$. [Sharp estimate](LatticeGrowth/EW/Characteristic.lean) · [Conditional regression](LatticeGrowth/EW/AffineRegression.lean) · [Exact variance](LatticeGrowth/EW/Variance.lean)

| Main target | Conclusion | Paper labels |
| --- | --- | --- |
| Edwards–Wilkinson (checked) | Under affine regression and finite second moments, an exact binomial formula for stationary variance and a sharp characteristic asymptotic of order $\sqrt{m+n}$. | `prop:EW-variance`, `cor:EW-characteristic` |
| Stationary KPZ tails | Under polymer convexity and exponential moments near zero, matching upper and lower bounds for the upper tail on the $N^{1/3}$ fluctuation scale. | `thm:tails` |
| Stationary KPZ variance | Under approximate polymer convexity and exponential moments near zero, variance of order $N^{2/3}$ in the characteristic window. | `thm:variance` |
| Point-source growth | Under polymer convexity, boundary integrability and a nonempty interior opposite-tilt domain, a mean-square error bound of order $L^{2/3}$ about the shape in compact characteristic sectors, followed by an almost-sure and L² law of large numbers. | `bf:thm:main`, `bf:cor:lln` |

Here N is the scale of a stationary endpoint and L is the sum of the two displacement coordinates from the point source. The program includes the product invariant law, Rains–EJS identity, boundary decoupling, nonlinearity dichotomy and cumulant characterization of affine regression. Model-specific examples and conjectures are outside the proof schedule. The [theorem contracts](docs/results.md) give exact hypotheses, inequalities, constants and quantifiers.

## Start a contribution

1. Read the [pinned manuscript and reading-copy instructions](manuscript/README.md). The tag `manuscript-v4-b` identifies the supplied working draft.
2. Choose a [proof package](docs/work-packages.md) and check the [open issues](https://github.com/kolodziejek/lattice-growth-lean/issues). TILT, ORTH and MGF have independent starting points. The remaining WALK task is the fourth-moment dyadic bound for point-source growth. The variance–exit identities are available for the stationary KPZ upper bound. The stationary KPZ tail and variance bounds and the point-source results remain open.
3. Use the [shared mathematical interfaces](docs/foundations.md) and [contribution workflow](CONTRIBUTING.md). The [agent brief](AGENTS.md) includes a portable prompt and return format for external proof models.

## Build and check

Install Lean's toolchain manager [elan](https://github.com/leanprover/elan). From the repository root run

```sh
lake exe cache get
scripts/check.sh
```

The cache command downloads precompiled mathlib dependencies. CI narrows the download to the imported modules. Lake uses Lean 4.35.0, mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, and the committed dependency manifest. The check verifies the source hashes, builds the library and inspects the transitive axioms of every project declaration in the root import closure. It also checks that every library module is reachable from the root.

## License and manuscript

The formalization code and project documentation use the repository's existing [Apache License 2.0](LICENSE). The draft and bibliography retain their own notices. See the [source record](manuscript/README.md) for attribution and the scope of the manuscript's open-access statement.
