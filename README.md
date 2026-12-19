# Lattice growth in Lean 4

[![Palomar registration](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000089.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000089)

This repository formalizes eight principal results of [*KPZ and Edwards-Wilkinson scale fluctuation bounds for a generalized class of lattice growth models*](https://arxiv.org/abs/2612.24334) by Bartosz Kołodziejek, Evan Sorensen and Xiaolin Zeng.

The proofs and statement numbers correspond to [arXiv:2612.24334v1](https://arxiv.org/abs/2612.24334v1) (15 December 2026). The [manuscript index](https://github.com/kolodziejek/lattice-growth-lean/tree/main/manuscript) links each TeX statement to its Lean proof.

[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000089&version=1) records the verification of all eight statements at [commit `4545ce2`](https://github.com/kolodziejek/lattice-growth-lean/tree/4545ce2e6a7de7c01c07ed89fa5ac7096815016d).

[Model and assumptions](docs/foundations.md) · [Precise statements](docs/results.md) · [Proof index](docs/work-packages.md) · [Verification](docs/verification.md) · [Cite this as](#cite-this-as) · [Contributing](https://github.com/kolodziejek/lattice-growth-lean/blob/main/CONTRIBUTING.md)

## Eight checked statements

Each row links an independent statement to its proof. The [source record](formalization.yaml) maps the manuscript labels to the underlying [library](LatticeGrowth.lean) declarations.

| Manuscript | Result | What Lean proves | Statement | Proof |
| --- | --- | --- | --- | --- |
| Proposition 7.2 | Nonlinearity | Under convexity, the coefficient vanishes exactly for Gaussian or oppositely signed shifted gamma pairs of common scale, up to simultaneous reflection | [`dichotomy`](Challenge.lean#L217) | [Proof](Solution.lean#L149) |
| Proposition 8.2 | Affine regression | Equivalence with proportional centered cumulant-generating functions and vanishing higher cumulant combinations | [`regression`](Challenge.lean#L207) | [Proof](Solution.lean#L137) |
| Proposition 8.4 | Edwards–Wilkinson variance | An exact binomial formula at every endpoint under affine regression | [`ewVariance`](Challenge.lean#L193) | [Proof](Solution.lean#L116) |
| Corollary 8.5 | Characteristic asymptotic | The sharp square-root term and a uniform error bound | [`ewCharacteristic`](Challenge.lean#L199) | [Proof](Solution.lean#L126) |
| Theorem 9.1 | Stationary upper tail | Matching exponential bounds in $t^{3/2}$ at height deviation $tN^{1/3}$ | [`upperTail`](Challenge.lean#L240) | [Proof](Solution.lean#L178) |
| Theorem 10.1 | Stationary KPZ variance | Matching bounds of order $N^{2/3}$ throughout the characteristic window | [`kpzVariance`](Challenge.lean#L228) | [Proof](Solution.lean#L162) |
| Theorem 11.5 | Point-source growth | Mean-square error about the shape and variance are both at most $CL^{2/3}$ in compact characteristic sectors | [`pointSource`](Challenge.lean#L254) | [Proof](Solution.lean#L196) |
| Corollary 11.9 | Law of large numbers | Convergence to the shape in $L^2$ and almost surely along each fixed characteristic ray | [`lawOfLargeNumbers`](Challenge.lean#L271) | [Proof](Solution.lean#L215) |

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan). The checkout selects Lean 4.35.0 and pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). From the repository root run

```sh
lake exe cache get
scripts/check-lean.sh
```

The check builds the library and solution with warnings as errors, audits their dependencies and compiles the separate statement file. **Only `Challenge.lean` contains deliberate proof holes**, one per statement. It imports mathlib directly. The proved solution never imports the challenge. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [verification guide](docs/verification.md) covers the manuscript checksums, Lean kernel replay and independent comparison on Linux.

## Cite this as

**Lean formalization**<br>
Bartosz Kołodziejek (2026). *Lean 4 formalization of “KPZ and Edwards-Wilkinson scale fluctuation bounds for a generalized class of lattice growth models”*. [PALOMAR-2026-12-19-000089, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000089&version=1).

**Paper**<br>
Bartosz Kołodziejek, Evan Sorensen and Xiaolin Zeng (2026). *KPZ and Edwards-Wilkinson scale fluctuation bounds for a generalized class of lattice growth models*. [arXiv:2612.24334v1](https://arxiv.org/abs/2612.24334v1).

GitHub’s **Cite this repository** menu provides BibTeX and APA citations for the formalization from [CITATION.cff](CITATION.cff).

## Source and credit

Bartosz Kołodziejek directed the formalization. OpenAI Codex and Carbon 4 agents developed and checked the Lean proofs. The [project metadata](formalization.yaml) records the automated review and differences between the formal proofs and the manuscript.

The formalization and project documentation are licensed under [Apache-2.0](LICENSE). The [paper](https://arxiv.org/abs/2612.24334v1) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
