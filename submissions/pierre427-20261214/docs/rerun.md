# Reproduction instructions

## Prerequisites

- [elan](https://github.com/leanprover/elan) with `leanprover/lean4:v4.32.0`
- Git and Python 3.10+

## Integrity and sorry-freedom check

From `submissions/pierre427-20261214/`:

```sh
python3 scripts/verify.py integrity
```

## Lean build

From `submissions/pierre427-20261214/`:

```sh
python3 scripts/verify.py build october_bridge
```

Or directly inside `submission/october_bridge/`:

```sh
lake build OctoberBridge
```
