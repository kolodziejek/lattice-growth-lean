# Manuscript formalized in Lean

**KPZ and Edwards-Wilkinson scale fluctuation bounds for a generalized class of lattice growth models**

Bartosz Kołodziejek, Evan Sorensen and Xiaolin Zeng

[arXiv:2612.24334v1](https://arxiv.org/abs/2612.24334v1) · [PDF](https://arxiv.org/pdf/2612.24334v1) · [DOI](https://doi.org/10.48550/arXiv.2612.24334)

The [eight formalized results](../README.md#eight-checked-statements) follow the numbering of the first arXiv version, submitted on 15 December 2026. The tag [`manuscript-v6-arxiv1`](https://github.com/kolodziejek/lattice-growth-lean/tree/manuscript-v6-arxiv1/manuscript/v6-arxiv1) identifies the exact [TeX source](v6-arxiv1/manuscript.tex) and [bibliography](v6-arxiv1/Biblio.bib).

The pinned TeX file is byte-for-byte identical to `main_v6_arXiv1.tex` in the [arXiv v1 source archive](https://arxiv.org/src/2612.24334v1). The repository includes the BibTeX database for rebuilding the bibliography.

## Build the paper

To check the [SHA-256 manifest](v6-arxiv1/SHA256SUMS) and typeset the 90-page paper with TeX Live, run from the repository root

```sh
shasum -a 256 -c manuscript/v6-arxiv1/SHA256SUMS
cd manuscript/v6-arxiv1
out="$(mktemp -d)"
latexmk -pdf -halt-on-error -outdir="$out" manuscript.tex
echo "$out/manuscript.pdf"
```

## From the paper to Lean

The numbers and pages below come from the compiled TeX. Links in the first column open the statement in the pinned source. Use the surrounding section assumptions as well as the displayed statement. The [results guide](../docs/results.md) describes the hypotheses and the [source record](../formalization.yaml) gives the precise differences in scope.

| Result | Page | TeX label | Lean proof |
| --- | ---: | --- | --- |
| [Proposition 7.2](v6-arxiv1/manuscript.tex#L3189-L3220) | 37 | `prop:cumulant-dichotomy` | [`dichotomy`](../Solution.lean#L149) |
| [Proposition 8.2](v6-arxiv1/manuscript.tex#L3695-L3710) | 42 | `prop:EW-affine-regression` | [`regression`](../Solution.lean#L137) |
| [Proposition 8.4](v6-arxiv1/manuscript.tex#L3777-L3797) | 43 | `prop:EW-variance` | [`ewVariance`](../Solution.lean#L116) |
| [Corollary 8.5](v6-arxiv1/manuscript.tex#L3866-L3875) | 43 | `cor:EW-characteristic` | [`ewCharacteristic`](../Solution.lean#L126) |
| [Theorem 9.1](v6-arxiv1/manuscript.tex#L4126-L4150) | 46 | `thm:tails` | [`upperTail`](../Solution.lean#L178) |
| [Theorem 10.1](v6-arxiv1/manuscript.tex#L4631-L4645) | 50 | `thm:variance` | [`kpzVariance`](../Solution.lean#L162) |
| [Theorem 11.5](v6-arxiv1/manuscript.tex#L5398-L5410) | 58 | `bf:thm:main` | [`pointSource`](../Solution.lean#L196) |
| [Corollary 11.9](v6-arxiv1/manuscript.tex#L5890-L5901) | 63 | `bf:cor:lln` | [`lawOfLargeNumbers`](../Solution.lean#L215) |

## Rights

The Apache-2.0 licence covers the formalization and project documentation. The authors released the paper under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
