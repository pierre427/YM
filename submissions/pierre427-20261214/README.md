# Pierre Lamy (`pierre427`) — 14 December 2026 Yang–Mills bridges and analytic estimates

[All submissions and assessments](../../README.md)

This package collects formalized Lean 4.32.0 bridges, obstruction theorems, and finite-volume / multiscale analytic estimates for 4D pure SU(2) Yang–Mills theory, exported from `pierre427/solveyangmillsmakenomistakes` at commit `67a73125d2d89a2a5c7f855c3fa81ad669e0b321`.

It is staged as a sequence of incremental, independently compiling packages:

| Component | Directory | Toolchain & Upstream Pin | Scope |
|---|---|---|---|
| October Wightman gap bridge | [submission/october_bridge/](submission/october_bridge/README.md) | Lean 4.32.0 · `OpenAI-YM-20261028@3456e5e7` | Exact equivalence `massGap_iff_fieldWord_firstDiff` and selected-chamber Gram attachment |

## Scope and open obligations

- Every included Lean module compiles with zero `sorry` / `admit` and uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The October Wightman bridge establishes conditional equivalences and selected-chamber Gram identifications against the pinned `ym_core` submission. It does **not** by itself prove a mass gap for the intended 4D Wilson continuum limit; establishing a common positive decay rate through the mesh-then-volume limits remains open.

## Reproduction

From this package root (`submissions/pierre427-20261214/`):

```sh
python3 scripts/verify.py integrity
python3 scripts/verify.py build october_bridge
```

See [docs/rerun.md](docs/rerun.md) for prerequisites and full build instructions, and [evidence/](evidence/) for dated build receipts.
