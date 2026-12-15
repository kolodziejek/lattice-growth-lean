# Working on the Lean formalization

Read [CONTRIBUTING.md](CONTRIBUTING.md) for the build and review workflow. Use the [manuscript index](manuscript/README.md) to find the numbered result, its TeX label and its proof. The [proof index](docs/work-packages.md) lists supporting modules.

## Mathematical conventions

- Use the namespace `LatticeGrowth`. Reuse `height`, `horizontal`, `vertical`, `paired_update`, `height_unique` and `height_eq_of_rule_eq_on` from [Height.lean](LatticeGrowth/Height.lean). The input gap at an interior site is the south height minus the west height. Edge indices refer to starting coordinates.
- Represent real boundary laws with mathlib measures and probability instances. Use the [supported conditional kernel](docs/foundations.md#conditional-law-and-support) and its lower quantile on (0,1). Use the same version for M, C, PC and APC. Formulate AR using the conditional mean of the joint law. BI requires almost-sure finiteness and square integrability of both rewards.
- Distinguish deterministic identities, equality in law and almost-sure equality under a common coupling. A finite rectangle uses a likelihood ratio for its own boundary inputs. A shift of the height field subtracts the height at the new origin. Annealed path expectations average quenched expectations over the environment.
- Use natural lattice indices and real powers for scale bounds. Check both tilt signs, the order of quantifiers and uniformity of constants over the characteristic window.

## Verification

Run `scripts/check.sh` after proof changes. Keep the eight statements in [Challenge.lean](Challenge.lean) independent of library imports. Only their theorem bodies may use `sorry`. Check [Solution.lean](Solution.lean) and the [comparison configuration](comparator.json) when editing those statements. See [verification](docs/verification.md) for the individual checks.
