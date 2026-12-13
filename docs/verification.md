# Verifying the lattice-growth results

## What the comparison checks

[Challenge.lean](../Challenge.lean) defines the model directly using mathlib. It fixes a Markov kernel for the conditional distribution of the first boundary increment given the difference. It requires the kernel to be supported on the correct fiber at every attainable gap, including negligible gaps. All eight theorem statements use this choice wherever an update is needed.

[Solution.lean](../Solution.lean) imports the project library. Its eight theorems have the same names and types as the declarations in the Challenge. [comparator.json](../comparator.json) lists all eight names, specifies the three standard axioms and leaves no definitions unspecified.

Two identifications explain the passage from the statements to the library.

- **Heights.** The Challenge builds one column at a time by natural-number recursion. The library uses recursion on the sum of the coordinates. The proof `grid_eq` applies uniqueness for the same boundary values and interior rule. For growth from a single source the first uniform at the origin is unused. The absolute real representative is zero on the exterior axes. Along each ray in the law of large numbers both coordinates are eventually positive.
- **Slopes.** The Challenge takes the upper one-sided Dini slope of the conditional quantile directly. The library extends across gaps by affine interpolation. Approximate polymer convexity assumes a convex gap set. For an ordered pair $v<w$, the interpolation and the quantile agree throughout $[v,w]$, so their right slopes agree at $v$. At $v=w$ the comparison factor is one. The lemma `apc_of_slopeAt` supplies the exact library hypothesis.

The point-source result uses the full open domain of opposite tilts. It does not impose exponential moments near zero. The Gaussian and gamma characterizations use special cases proved in the repository. See the [statement guide](results.md) and [proof dependencies](work-packages.md).

## Local checks

With the pinned dependencies available, run

```sh
scripts/check-lean.sh
lake env leanchecker -v LatticeGrowth
```

The first command builds the proof modules, checks axiom dependencies and the import closure, then compiles the separate Challenge. The eight intentional `sorry` warnings belong exclusively to that last step. The audit inspects private declarations as well as the public interface. The second command replays the library through Lean's kernel.

For an independent check of the compared statements and their proofs, use a Linux host with Python 3, Bubblewrap and support for unprivileged user namespaces.

```sh
python3 scripts/compare.py
```

The script uses the project's pinned Lake Comparator with NanoDa and con-ron from the same toolchain. It generates an ephemeral local configuration. The committed configuration has no external kernel commands. A local comparison supplies evidence about the exact files tested. Palomar conducts its own verification and editorial review on a public commit.

## Registry metadata

The project, [Comparator configuration](../comparator.json) and [v0.4 metadata](../formalization.yaml) all use the default repository-root paths. The metadata records the manuscript authors separately from responsibility for the formalization. It also documents automation, review status, scope and proof changes.

For registration, use the full commit hash of the **public** source repository. A source-only release that omits the private working manuscript has its own commit hash. Keep the manuscript digest in the metadata for identification. See the [Palomar submission guide](https://palomar-registry.org/how-to-submit) and [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).
