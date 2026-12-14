# Pierre Lamy (`pierre427`) — 14 December 2026 Yang–Mills bridges and analytic estimates

[All submissions and assessments](../../README.md)

This package collects formalized Lean 4.32.0 bridges, obstruction theorems, and finite-volume / multiscale analytic estimates for 4D pure SU(2) Yang–Mills theory, exported from `pierre427/solveyangmillsmakenomistakes` at commit `67a73125d2d89a2a5c7f855c3fa81ad669e0b321`.

| Component | Directory | Toolchain & Upstream Pin | Scope |
|---|---|---|---|
| October Wightman gap bridge | [submission/october_bridge/](submission/october_bridge/README.md) | Lean 4.32.0 · `OpenAI-YM-20261028@3456e5e7` | Exact equivalence `massGap_iff_fieldWord_firstDiff` and selected-chamber Gram attachment (4 modules) |
| Curated `MathIR/YM` analytic core | [submission/math_ir/](submission/math_ir/) | Lean 4.32.0 · `mathlib4@81a5d257c8` | Unconditional 4D SU(2) Wilson, Balaban multiscale/block-spin, Casimir/N-ality, and Cornell/Bachas/Sommer bridges (586 modules) |
| November gap reduction & obstructions | [submission/november_bridge/](submission/november_bridge/README.md) | Lean 4.32.0 · `OpenAI-YM-20261104@c1bb5a5566` + `math_ir` | Four-offset gap reduction, constant/oscillation obstructions, level-zero contrast split, and 4D SU(2) cube-seed doubling criterion (101 modules + out-of-gate `PublishedReceipts`) |

## Scope and open obligations

- Every included Lean module compiles with zero `sorry` / `admit` and uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- This package does **not** claim an unconditional proof of the 4D Yang–Mills mass gap. See [docs/scope-and-obligations.md](docs/scope-and-obligations.md) for the exact separation between formalized conditional theorems, proved obstructions, retired routes, and the open `(S2)` UV comparison + `(S1)` IR weak-coupling lattice seed obligations.

## Reproduction and evidence

From this package root (`submissions/pierre427-20261214/`):

```sh
python3 scripts/verify.py integrity
python3 scripts/verify.py all
```

See [docs/rerun.md](docs/rerun.md) for prerequisites and per-package commands, and [evidence/README.md](evidence/README.md) for dated build receipts.
