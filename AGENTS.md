# Agent brief

This is a Lean 4 project for the principal results of the pinned lattice-growth manuscript. Use `manuscript/v6-arxiv1/manuscript.tex` and its numbered statements and TeX labels as the mathematical source. Editorial notes, examples, past model responses and draft sketches supply context. Receive assignments from the current user or the package issue.

## Shared conventions

- Use the namespace `LatticeGrowth` and the owning module in [the package index](docs/work-packages.md). Reuse `height`, `horizontal`, `vertical`, `paired_update`, `height_unique` and `height_eq_of_rule_eq_on` from `LatticeGrowth.Height`. At site (m+1,n+1), the gap is the south height minus the west height. Edge functions take starting coordinates.
- Represent real boundary laws with mathlib measures and probability instances. Give the selected scalar Markov kernel the two properties in [the foundation contract](docs/foundations.md). Define each bulk update by its lower quantile on (0,1). Formulate M, C, PC and APC on that same witness. Put AR on the conditional mean of the joint law. Give BI genuine a.s. finiteness and integrability witnesses.
- Keep fixed deterministic input, equality in law, and equality almost surely on a particular common environment explicit in signatures. In a finite rectangle, boundary-density changes concern only its finite inputs. A shift in the height field entails subtracting the new origin height. A path annealed expectation averages a quenched expectation over the environment.
- Use natural lattice indices and real power laws for scale bounds. Signature review should see the signs of both tilt parameters and whether constants are uniform on the full characteristic window.
- Add a source label to the docstring for each paper-facing declaration. Deliver small checked proofs with the pinned toolchain. The root library builds with warnings as errors and checks imported declarations for nonstandard axioms.

## Submission files

The principal results are checked. Maintain the [eight compared statements](comparator.json)
independently of the proof library. The Challenge may import only the approved
mathlib modules. Every definition needs a body. The eight theorem holes belong
only in Challenge. Solution must build against the full project with the three
standard axioms. Keep the manuscript, bibliographic source and revision history
in the private development repository. See [verification](docs/verification.md)
for the source-only checks.
