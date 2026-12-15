# Contributing a proof

## Scope and reproducibility

The principal-results milestone is complete. For maintenance, start from the
[proof index](docs/work-packages.md) and compare the affected declarations
with the [pinned 15 December manuscript](manuscript/README.md). The source hashes
in this private checkout are checked by `scripts/check.sh`. The distributable
formalization can be verified separately with `scripts/check-lean.sh`.

Keep the declarations in `Challenge.lean` self-contained and independent of
the proof library. Its deliberate holes are restricted to the eight theorem
bodies in `comparator.json`. Use `Solution.lean` to prove the corresponding
statements. Changes to a compared statement must also update the
[metadata](formalization.yaml), README links and [verification guide](docs/verification.md).

## Claim and coordinate

Use one issue per independently reviewable result. Search the [open and closed issues](https://github.com/kolodziejek/lattice-growth-lean/issues?q=is%3Aissue) for the package ID and source label. Claim an existing issue before starting. If the project has only a package row for the result, open a proof-task issue for that row or for one named lemma within it. Mark the intended module, exact TeX label, base commit and prerequisite PRs. Two workers can split a package at a named lemma by agreeing on its statement and file ownership in the issue.

An unassigned issue whose named dependencies are available is ready. An assigned issue or a claim comment records the current worker. A linked open PR means review is in progress. Close a proof issue with the PR that supplies its checked declaration. A status comment with the smallest missing lemma and a reusable branch is a handoff for a blocked proof. For a model without GitHub access, the coordinator claims and updates the issue on its behalf.

Branch from current `main` for independent work. For a dependent proof, name the prerequisite PR and its commit in your draft PR, then rebase after it lands. Keep each author in a separate checkout. The package owns its new file. Register that file with a single import in the library root or an already imported module. Keep shared root imports sorted when resolving conflicts. Pin changes belong in a dedicated integration PR.

## Specify and prove

- Read the complete labeled statement in the pinned source, including section assumptions. Put its label in a docstring and the proposed Lean signature in the issue or draft PR. Identify the source's quantifiers, types, moment requirements and use of almost-sure equality. If this is a helper, name its first consumer.
- Reuse the compiled declarations and mathlib at the project pin. An external theorem can enter the proof through an existing checked declaration or a local proof against its published hypotheses. Give the source, module and theorem name. Keep a proposed shortcut explicit until checked.
- For a suspected mismatch, give a minimal counterexample or the missing hypothesis, its exact label, and the targets affected. A proof with a stronger hypothesis can be submitted as an intermediate lemma. Keep the original public target open until its stated generality is proved.
- Use small, compilable PRs. For a long proof, deliver a genuine intermediate lemma with a mathematically useful signature. Keep conjectural signatures and unfinished arguments in the issue, so downstream builds import only checked mathematics.

## Verify and review

Run `scripts/check.sh` from the repository root. To work on one module, use `lake build LatticeGrowth.Path.Finite` once that module exists. Add a `#print axioms` check for the exported declaration in a temporary importing file when investigating a reported dependency. The repository audit allows only `propext`, `Classical.choice` and `Quot.sound`.

The reviewer compares the elaborated type and its definitions to the pinned source. Check the direction of the implication, sign and scale, order of quantifiers, domain restrictions, law vs. coupling, independence and integrability. Look through structure fields and local hypotheses for any instance of the desired conclusion. For probabilistic results, check that real-valued integrals, derivatives, variance and infima are used on their intended domains. Green CI establishes the formal proof of its Lean statement. This mathematical review establishes correspondence with the manuscript.

The PR handoff names the exported declarations, gives the verification command and outcome, records deviations from the paper's proof and identifies which package can now consume the work. On aggregate results, link every imported intermediate PR. Before declaring a headline theorem complete, the integrator checks its public type against the [result contract](docs/results.md), records the declaration in the README and reruns the build and audit.

## Public release preparation

This private repository includes the manuscript and earlier editorial history.
Keep it private. After committing and verifying the release, export a clean
directory with `python3 scripts/export-source.py ../lattice-growth-release`.
This copies the checked code, documentation, build pins, metadata and license
from HEAD. It excludes the manuscript, bibliography, issue templates, local
artifacts and Git history. Check the exported directory independently before
publication. A future public repository should start from those files with
fresh history and use its own full commit hash for Palomar.

## Offline contributors

A coordinator can give a model the [agent brief](AGENTS.md), its single issue, the relevant source sections and the checked imports. A full portable source snapshot can be made from an integrated commit:

```sh
git archive --format=zip --prefix=lattice-growth-lean/ -o ../lattice-growth-lean-source.zip HEAD
```

Give the model the base commit and package ID with the snapshot. It can return a unified diff, a working Lean module or a mathematical proof of a specifically identified missing lemma. The integrator applies and checks code against that commit, then against current main. Preserve author credit and provenance for any code or proof imported from outside the repository.
