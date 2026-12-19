# Verifying the lattice-growth results

## Palomar verification

[PALOMAR-2026-12-19-000089, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000089&version=1) was registered on 19 December 2026. The [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49781574347) passed on 16 December for all eight declarations in the [pinned comparison configuration](https://github.com/kolodziejek/lattice-growth-lean/blob/4545ce2e6a7de7c01c07ed89fa5ac7096815016d/comparator.json). To reproduce the checks on the registered source, start with a fresh checkout.

```sh
git clone https://github.com/kolodziejek/lattice-growth-lean.git
cd lattice-growth-lean
git switch --detach 4545ce2e6a7de7c01c07ed89fa5ac7096815016d
```

## What the comparison checks

[Challenge.lean](../Challenge.lean) defines the model directly using mathlib. It fixes a Markov kernel for the conditional distribution of the first boundary increment given the difference. It requires the kernel to be supported on the correct fiber at every attainable gap, including negligible gaps. All eight theorem statements use this choice wherever an update is needed.

[Solution.lean](../Solution.lean) imports the project library. Its eight theorems have the same names and types as the declarations in the Challenge. [comparator.json](../comparator.json) lists all eight names, specifies the three standard axioms and leaves no definitions unspecified.

Two identifications explain the passage from the statements to the library.

- **Heights.** The Challenge builds one column at a time by natural-number recursion. The library uses recursion on the sum of the coordinates. The proof `grid_eq` applies uniqueness for the same boundary values and interior rule. For growth from a single source the first uniform at the origin is unused. The absolute real representative is zero on the exterior axes. Along each ray in the law of large numbers both coordinates are eventually positive.
- **Slopes.** The Challenge takes the upper one-sided Dini slope of the conditional quantile directly. The library extends across gaps by affine interpolation. Approximate polymer convexity assumes a convex gap set. For an ordered pair $v<w$, the interpolation and the quantile agree throughout $[v,w]$, so their right slopes agree at $v$. At $v=w$ the comparison factor is one. The lemma `apc_of_slopeAt` supplies the exact library hypothesis.

The point-source result uses the full open domain of opposite tilts. It does not impose exponential moments near zero. The Gaussian and gamma characterizations use special cases proved in the repository. See the [statement guide](results.md) and [proof dependencies](work-packages.md).

## Build and audit

Install [elan](https://github.com/leanprover/elan) and run these commands from the repository root.

```sh
lake exe cache get
scripts/check-lean.sh
```

The check builds the library and solution, runs [the axiom audit](../scripts/Audit.lean) and compiles the independent statements. The audit checks that every Lean module under `LatticeGrowth/` is reachable from the library root. It checks dependencies of the library, including private declarations, and of the solution against the three permitted axioms, `propext`, `Classical.choice` and `Quot.sound`.

The eight `sorry` warnings in `Challenge.lean` mark the independent statements listed in [comparator.json](../comparator.json). The library and solution do not import that file.

### Manuscript checks

In a checkout containing the [pinned manuscript](https://github.com/kolodziejek/lattice-growth-lean/tree/main/manuscript), `scripts/check.sh` runs the same Lean checks after verifying both source files against their SHA-256 manifest and checking that the TeX digest appears in [formalization.yaml](../formalization.yaml). The GitHub workflow also compares the files with the manuscript tag.

### Kernel replay

After building, replay the library and solution through Lean’s kernel.

```sh
lake env leanchecker -v LatticeGrowth
lake env leanchecker -v Solution
```

### Independent comparison

On Linux with Python 3, Bubblewrap and unprivileged user namespaces enabled, run

```sh
python3 scripts/compare.py
```

[The comparison script](../scripts/compare.py) runs Lake Comparator on the eight pairs of statements and proofs. It creates a temporary configuration that enables NanoDa and con-ron from the pinned Lean toolchain. The committed configuration remains unchanged.

The [results guide](results.md) and [source mapping](../formalization.yaml) describe the mathematical correspondence. When reviewing a theorem, compare its hypotheses, definitions and quantifiers with the manuscript, including the assumptions of the surrounding section.
