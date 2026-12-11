# Formalization source

The target is the **11 December 2026 working snapshot** of *KPZ and Edwards-Wilkinson scale fluctuation bounds for a generalized class of lattice growth models*, by Bartosz Kołodziejek, Evan Sorensen and Xiaolin Zeng. The authors supplied this draft as the mathematical baseline. Cite its TeX labels in proof work.

| File in the snapshot | Supplied filename |
| --- | --- |
| [v4-b/main.tex](v4-b/main.tex) | `main_v4_B(1).tex` |
| [v4-b/Biblio.bib](v4-b/Biblio.bib) | `Biblio(5).bib` |

Both files retain their original bytes. The local names let the manuscript's `\bibliography{Biblio}` resolve. The [SHA-256 manifest](v4-b/SHA256SUMS) is relative to the repository root. Run `shasum -a 256 -c manuscript/v4-b/SHA256SUMS` there. The Git tag `manuscript-v4-b` identifies the snapshot independently of subsequent proof commits.

To typeset a reading copy, use TeX Live or MacTeX with `latexmk`, pdfLaTeX and BibTeX. From the repository root run

```sh
cd manuscript
reader_dir="$(mktemp -d)"
latexmk -pdf -halt-on-error -outdir="$reader_dir" read.tex
echo "$reader_dir/read.pdf"
```

The [reader wrapper](read.tex) loads the pinned source, displays the replacement text and omits the tracked deletions and author notes. It resolves the bibliography from the same snapshot. The build was checked with TeX Live 2025 and produced 89 pages with all live labels and citations resolved. Cite the source labels, as pagination can vary by TeX installation. Use the complete theorem statement together with its standing section assumptions. If two readings lead to different formal claims, record the label, competing readings and affected targets in a proof issue before relying on one of them.

A future revision belongs in its own directory with its own checksums and a label-by-label list of changed statements. The manuscript and bibliography retain their respective rights and notices. The source's open-access statement concerns an Author Accepted Manuscript. The repository's Apache-2.0 license covers the formalization code and project documentation. Inclusion here grants no additional license to this draft.
