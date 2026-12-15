# Lattice growth in Lean 4

This repository formalizes eight principal results of *KPZ and Edwards-Wilkinson scale fluctuation bounds for a generalized class of lattice growth models* by Bartosz Kołodziejek, Evan Sorensen and Xiaolin Zeng.

The proofs correspond to the [manuscript prepared for arXiv on 15 December 2026](formalization.yaml), pinned as `manuscript-v6-arxiv1`. All statement numbers below refer to that version.

How can the same construction produce two different fluctuation scales? Start with independent random increments on the bottom and left edges of the quadrant. At each new site, subtract the western height from the southern height. Given this difference, draw a new horizontal increment from the corresponding conditional law and add it to the western height. The choice of boundary laws determines the conditional update.

Along characteristic directions, affine regression gives stationary variance of order $N^{1/2}$. Approximate polymer convexity gives variance of order $N^{2/3}$ under the stated moment assumptions. With exact polymer convexity the proofs also control the upper tail and growth from a single source.

[Model and assumptions](docs/foundations.md) · [Precise statements](docs/results.md) · [Proof index](docs/work-packages.md) · [Verification](docs/verification.md)

## Eight checked statements

The links pair each independent statement with its proof in the namespace `LatticeGrowth.Palomar`. The [library](LatticeGrowth.lean) contains the supporting lemmas. The [source record](formalization.yaml) maps the manuscript labels to the underlying declarations.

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

Here $N$ measures stationary endpoint scale and $L$ is the sum of the displacement coordinates from $(1,1)$. Both upper-tail bounds concern the same upper-tail event. The point-source result includes the squared bias. A matching point-source variance lower bound, a limiting distribution, model-specific examples, supplementary comparisons and conjectures are outside this formalization.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan). The checkout selects Lean 4.35.0 and pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). From the repository root run

```sh
lake exe cache get
scripts/check-lean.sh
```

The check builds the library and solution with warnings as errors, audits their dependencies and compiles the separate statement file. **Only `Challenge.lean` contains deliberate proof holes**, one per statement. It imports mathlib directly. The proved solution never imports the challenge. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For independent comparison on Linux with Bubblewrap, run `python3 scripts/compare.py`. See [how verification works](docs/verification.md) for the distinction between the local checks and a Palomar registry run.

## Source and credit

Bartosz Kołodziejek directed the formalization. OpenAI Codex and Carbon 4 agents developed and checked the Lean proofs. The metadata describes the automated review and the differences between the formal proofs and the manuscript.

The formalization and project documentation are licensed under [Apache-2.0](LICENSE). The manuscript and bibliography retain their own rights.
