# Contributing to Lattice Growth

Contributions include corrections to the mathematics, simpler Lean proofs, new supporting lemmas and improvements to the documentation. The [manuscript index](manuscript/README.md) links each of the eight principal results to its TeX statement and Lean proof.

## Report a problem

For a possible mismatch, open an [issue](https://github.com/kolodziejek/lattice-growth-lean/issues) with the result number, TeX label and Lean declaration. Include the relevant standing assumptions and explain which implication, hypothesis or range differs. A small counterexample is especially useful.

For a build failure, include the commit, operating system, command and first error. For a small correction, you can open a pull request directly.

## Find the proof

Start with the [results guide](docs/results.md) for precise statements or the [proof index](docs/work-packages.md) for supporting lemmas. For example, Proposition 8.4 has three useful entry points.

| File | What to look for |
| --- | --- |
| [Challenge.lean](Challenge.lean#L193) | `ewVariance` states the exact variance formula independently of the library. |
| [LatticeGrowth/EW/Variance.lean](LatticeGrowth/EW/Variance.lean#L101) | `heightVariance_eq_binomial` proves the formula. |
| [Solution.lean](Solution.lean#L116) | `ewVariance` applies the library proof to the independently defined model. |

## Build and check

Install [elan](https://github.com/leanprover/elan). The checkout selects Lean and pins the dependencies. From the repository root, fetch the mathlib cache and build the module you are changing. For the example above, run

```sh
lake exe cache get
lake build LatticeGrowth.EW.Variance
```

Run the full check before submitting a proof change.

```sh
scripts/check.sh
```

This verifies the manuscript checksums, builds the library and solution, audits their dependencies and compiles the independent statements. The eight `sorry` warnings in `Challenge.lean` are intentional. The [verification guide](docs/verification.md) explains the axiom audit, kernel replay and independent comparison.

## Make a change

- Start from `main` and keep the change focused. For overlapping work, agree on the shared lemma and its signature in an issue or draft pull request.
- Put proofs in the relevant `LatticeGrowth` module. Import new modules so they are reachable from [LatticeGrowth.lean](LatticeGrowth.lean). Include the manuscript number and TeX label in the docstring for a result from the paper.
- Preserve the hypotheses when simplifying a proof. If an argument needs a stronger assumption, state it in a separate lemma and explain the difference.
- Keep `Challenge.lean` independent of the proof library. Pair each statement with a theorem of the same name and type in `Solution.lean`. All definitions must have bodies. The library and solution may depend only on `propext`, `Classical.choice` and `Quot.sound`.
- If a statement changes, check the [comparison list](comparator.json), [source mapping](formalization.yaml), result numbers and links. Keep the pinned manuscript intact when changing Lean code.

In the pull request, summarize the change, identify any affected results and report the checks you ran. Explain any change in mathematical scope or proof strategy, and credit external contributions.
