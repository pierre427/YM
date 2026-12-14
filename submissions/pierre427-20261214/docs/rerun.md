# Reproduction instructions

## Prerequisites

- [elan](https://github.com/leanprover/elan) with `leanprover/lean4:v4.32.0`
- Git and Python 3.10+

## Integrity and sorry-freedom check

From `submissions/pierre427-20261214/`:

```sh
python3 scripts/verify.py integrity
```

This verifies the SHA-256 of all 708 packaged submission files against `provenance/manifest.json` and checks that no `.lean` file contains `sorry` or `admit` outside comments.

## Lean builds

Build all three packages in dependency order:

```sh
python3 scripts/verify.py all
```

Or build an individual package:

```sh
python3 scripts/verify.py build october_bridge
python3 scripts/verify.py build math_ir
python3 scripts/verify.py build november_bridge
```

`submission/october_bridge` and `submission/november_bridge` must remain separate Lake packages because their pinned upstream vendor libraries (`ym_core` and `yang_mills`) share Lean module names. `PublishedReceipts/PublishedNativeReadout.lean` is kept outside the default `NovemberBridge` build target due to its ~37,600-module vendor closure.
