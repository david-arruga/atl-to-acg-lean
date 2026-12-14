# Reproducing the verification

[Home](../README.md) · [Results](RESULTS.md) · [Reading guide](READING_GUIDE.md)

## Requirements

Install Git, [elan](https://lean-lang.org/install/) and Python 3.11 or later.
Run all commands from the extracted package root, beside `lakefile.toml`.
`lean-toolchain` selects Lean 4.33.1. `lake-manifest.json` fixes the public
dependencies. Preserve these files when reproducing this version.

Lake downloads the public dependencies. No separate project checkout is required.

## Inspect the package

```bash
python3 -B scripts/check_package.py
python3 -B -m unittest discover -s scripts -p 'test_*.py' -v
```

The first command validates source hashes, import/target coverage, local guide
links and dependency declarations. The tests exercise verification helpers.
Neither command proves a mathematical theorem.

## Build and inspect the proofs

```bash
lake exe cache get
python3 -B scripts/verify_claims.py --scope all
```

The full build checks all 72 library modules. Inspection runs separately:

| Entry point | Axiom reports |
|---|---:|
| [Compilation](../Lean/Verification/Compilation.lean) | 12 |
| [Finite decision and cost](../Lean/Verification/FiniteDecision.lean) | 5 |
| [Supporting declarations](../Lean/Verification/Library.lean) | 854 |

For the first entry alone, use `--scope compiler`. The full inventory has 871
distinct names. The [supporting list](LIBRARY_AXIOMS.json) is disjoint from
the two main lists. Each name must produce exactly one report, with dependencies
drawn from `propext`, `Classical.choice` and `Quot.sound`. Unexpected axioms,
including `sorryAx`, cause failure. The checker records source hashes, dependency
revisions, logs and a structured report. The power plant reductions illustrate
four transitions; they are separate from the axiom checks.

CI runs these commands on a source archive without the Git history or local
build products. It may reuse cached public dependencies.

## Interpretation

Successful checking establishes the selected formal statements under their
definitions and hypotheses. The inspected dependencies are transitive, but this
is not an individual report for every declaration in the entire dependency tree.
The [result contract](RESULTS.md) distinguishes semantic correctness, representation
assumptions and source-operation counts from physical runtime and other claims.
