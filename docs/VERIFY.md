# Reproducing the verification

[Home](../README.md) · [Results](RESULTS.md) · [Reading guide](READING_GUIDE.md)

## Requirements

Install Git, [elan](https://lean-lang.org/install/) and Python 3.11 or later.
Run all commands from the extracted package root, beside `lakefile.toml`.
`lean-toolchain` selects Lean 4.33.1. `lake-manifest.json` fixes the public
dependencies. Preserve these files when reproducing this version.

The package does not require its original Git history, remote branches, an old
release or any private access token. Internet access is needed to obtain the
public Lean toolchain, dependencies and optional mathlib cache.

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

The build checks the mathematical sources and their imports. The inspection
checks 17 selected declarations (12 for compilation and five finite-decision/cost declarations); every required report must occur
exactly once and use only `propext`, `Classical.choice` and `Quot.sound`.
Missing reports, `sorryAx`, project-specific axioms and native-evaluation axioms
are rejected. Source hashes and actual public dependency revisions are checked.
The script writes logs and a structured report and returns a nonzero exit code
on failure. Existing non-fatal linter warnings do not indicate missing proofs.

The CI workflow extracts a source archive into a fresh directory without `.git`,
checks that package and runs these proof commands there. It uses no private
dependency credential or project build cache. Public dependency caches may be
used; downloading a cache is not itself proof verification.

## Interpretation

Successful checking establishes the selected formal statements under their
definitions and hypotheses. The inspected dependencies are transitive, but this
is not an individual report for every declaration in the entire dependency tree.
The [result contract](RESULTS.md) distinguishes semantic correctness, representation
assumptions and source-operation counts from physical runtime and other claims.

If the package check fails, inspect the reported file or dependency difference.
Do not weaken the allowlist or regenerate hashes merely to conceal a failure.
Intentional mathematical changes require their own review and verification.
