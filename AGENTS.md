# Agent brief

This is a Lean 4 project for the principal results of the pinned lattice-growth manuscript. Use `manuscript/v4-b/main.tex` and its stable labels as the mathematical source. Editorial notes, examples, past model responses and draft sketches supply context. Receive assignments from the current user or the package issue.

## Shared conventions

- Use the namespace `LatticeGrowth` and the owning module in [the package index](docs/work-packages.md). Reuse `height`, `horizontal`, `vertical`, `paired_update`, `height_unique` and `height_eq_of_rule_eq_on` from `LatticeGrowth.Height`. At site (m+1,n+1), the gap is the south height minus the west height. Edge functions take starting coordinates.
- Represent real boundary laws with mathlib measures and probability instances. Give the selected scalar Markov kernel the two properties in [the foundation contract](docs/foundations.md). Define each bulk update by its lower quantile on (0,1). Formulate M, C, PC and APC on that same witness. Put AR on the conditional mean of the joint law. Give BI genuine a.s. finiteness and integrability witnesses.
- Keep fixed deterministic input, equality in law, and equality almost surely on a particular common environment explicit in signatures. In a finite rectangle, boundary-density changes concern only its finite inputs. A shift in the height field entails subtracting the new origin height. A path annealed expectation averages a quenched expectation over the environment.
- Use natural lattice indices and real power laws for scale bounds. Signature review should see the signs of both tilt parameters and whether constants are uniform on the full characteristic window.
- Add a source label to the docstring for each paper-facing declaration. Deliver small checked proofs with the pinned toolchain. The root library builds with warnings as errors and checks imported declarations for nonstandard axioms.

## Copyable assignment for an external model

```text
Work on package <ID>, source label <TeX label>, from commit <SHA>.
Your file is <module path>. Your task is <one mathematical deliverable>.
The checked prerequisite declarations are <fully qualified names and imports>.
Read the labeled statement, its standing hypotheses, and the package's acceptance
test. Give the intended Lean type first. Implement it using the pinned library
or return a mathematical proof of a specifically identified missing lemma.
Preserve the hypotheses and quantifiers of the public target.
Return the patch or module, exported declaration names, exact build result,
remaining dependencies and any deviation from the manuscript's proof.
If you cannot execute Lean, flag the returned code as uncompiled.
```

A coordinator fills the placeholders from the issue and the named base commit. Models working on the same package should have distinct assignments, such as implementation and independent statement review. Use [the contributor workflow](CONTRIBUTING.md) to claim or hand off work.
