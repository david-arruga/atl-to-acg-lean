# Contributing

Use a focused branch and a pull request. Explain any change in definitions,
assumptions, representations or cost models. Documentation changes must remain
consistent with the formal statements they describe.

Run `python3 -B scripts/check_package.py` for package and navigation checks, and
the commands in [the verification guide](docs/VERIFY.md) for proof changes.
Do not introduce proof holes or new project axioms to obtain a successful build.
When intentionally changing mathematical sources, review the result and update
its source manifest together; the manifest is an integrity record, not a proof.
