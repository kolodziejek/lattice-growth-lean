# Lattice growth in Lean

This project formalizes the main results of *KPZ and Edwards-Wilkinson scale fluctuation bounds for a generalized class of lattice growth models* by Bartosz Kołodziejek, Evan Sorensen and Xiaolin Zeng. The authors construct a stationary lattice growth rule from two boundary laws. The formalization follows how assumptions on that rule lead to different fluctuation scales.

**Current proof status.** Lean checks the deterministic height construction, both boundary recursions, the paired square update, preservation of admissible edge supports, uniqueness, and invariance under extensions of the update outside attainable gaps. The probabilistic construction, structural results and four fluctuation targets below are open. [Checked declarations](LatticeGrowth/Height.lean)

| Main target | Conclusion | Paper labels |
| --- | --- | --- |
| Edwards–Wilkinson | Under affine regression and finite second moments, an exact binomial formula for stationary variance and a sharp characteristic asymptotic of order $\sqrt{m+n}$. | `prop:EW-variance`, `cor:EW-characteristic` |
| Stationary KPZ tails | Under polymer convexity and exponential moments near zero, matching upper and lower bounds for the upper tail on the $N^{1/3}$ fluctuation scale. | `thm:tails` |
| Stationary KPZ variance | Under approximate polymer convexity and exponential moments near zero, variance of order $N^{2/3}$ in the characteristic window. | `thm:variance` |
| Point-source growth | Under polymer convexity, boundary integrability and a nonempty interior opposite-tilt domain, a mean-square error bound of order $L^{2/3}$ about the shape in compact characteristic sectors, followed by an almost-sure and L² law of large numbers. | `bf:thm:main`, `bf:cor:lln` |

Here N is the scale of a stationary endpoint and L is the sum of the two displacement coordinates from the point source. The program includes the product invariant law, Rains–EJS identity, boundary decoupling, nonlinearity dichotomy and cumulant characterization of affine regression. Model-specific examples and conjectures are outside the proof schedule. The [theorem contracts](docs/results.md) give exact hypotheses, inequalities, constants and quantifiers.

## Start a contribution

1. Read the [pinned manuscript and reading-copy instructions](manuscript/README.md). The tag `manuscript-v4-b` identifies the supplied working draft.
2. Choose a [proof package](docs/work-packages.md) and check the [open issues](https://github.com/kolodziejek/lattice-growth-lean/issues). QNT, FIB, ENV and PATH are the first four independent assignments.
3. Use the [shared mathematical interfaces](docs/foundations.md) and [contribution workflow](CONTRIBUTING.md). The [agent brief](AGENTS.md) includes a portable prompt and return format for external proof models.

## Build and check

Install Lean's toolchain manager [elan](https://github.com/leanprover/elan). From the repository root run

```sh
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Tactic.Abel
scripts/check.sh
```

The cache command fetches the compiled mathlib imports used by the initial library. `lake exe cache get` fetches the full mathlib cache when working across additional modules. Lake uses Lean 4.35.0, mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, and the committed dependency manifest. The check verifies the source hashes, builds the library and inspects the transitive axioms of every project declaration in the root import closure. It also checks that every library module is reachable from the root.

## License and manuscript

The formalization code and project documentation use the repository's existing [Apache License 2.0](LICENSE). The draft and bibliography retain their own notices. See the [source record](manuscript/README.md) for attribution and the scope of the manuscript's open-access statement.
