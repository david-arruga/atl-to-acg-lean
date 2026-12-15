# Reproducing the verification

[Home](../README.md) · [Results](RESULTS.md) · [Reading guide](READING_GUIDE.md)

## Requirements

Install Git, [elan](https://lean-lang.org/install/) and Python 3.11 or later.
Run all commands from the extracted package root, beside `lakefile.toml`.
`lean-toolchain` selects Lean 4.33.1. `lake-manifest.json` fixes the public
dependencies. Preserve these files when reproducing this version.

Lake downloads the public dependencies. No separate project checkout is required.

## Inspect the compiler with Lake

For just the semantic compiler and its executable representation, run the
following commands from the root of the source tree.

```bash
lake exe cache get
lake build ATLExecutable
lake env lean Lean/Verification/Compilation.lean
```

The inspection file prints the scope, the run-based contract, theorem signatures
and 12 axiom reports. In particular, look for `ATLCompilation.compile_accepts_iff`.
To inspect the same theorem in your editor, open a Lean file in the project
with the following contents.

```lean
import ATLCompilation

#check @ATLCompilation.compile_accepts_iff
#print axioms ATLCompilation.compile_accepts_iff
```

This route uses Lean's own reports. The full check below also traverses the
compiled declarations independently.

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

The full script runs `lake build` for all 72 library modules, then inspects
three entry points. On success, the process exits with code zero and writes
a `report.json` with status `passed` under `.lake/verification/` by default.
Use `--output-dir` to select a new evidence directory.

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

## Checking transitive dependencies

Lean 4.33.1 can omit dependencies in the cached reports of imported
inductive types when a type and its constructors refer to one another
([Lean issue #15226](https://github.com/leanprover/lean4/issues/15226)).
A shorter printed list need not imply a weaker logical dependency.

The verifier also runs [CheckDependencies.lean](../scripts/CheckDependencies.lean).
It imports the compiled modules without loading the axiom-report extension,
reads references in types, bodies and constructors, and traces each reachable
axiom back to the selected declarations. Cycles are visited without assigning
a partial list to a declaration. Both checks use the same allowlist.

The evidence directory includes `selected-names.json` and `dependencies.json`.
The structured report preserves the printed results separately from
`graph_axioms`. An incomplete printed list is recorded under
`incomplete_imported_reports`. A missing declaration, a reported dependency
absent from the graph or an unapproved axiom fails verification. This is a
second dependency calculation using Lean's environment, not a second kernel.

## Interpretation

Successful checking establishes the selected formal statements under their
definitions and hypotheses. The inspected dependencies are transitive, but this
is not an individual report for every declaration in the entire dependency tree.
The [result contract](RESULTS.md) distinguishes semantic correctness, representation
assumptions and source-operation counts from physical runtime and other claims.
