# Contributing

Open a focused pull request from a separate branch. Identify the statements
affected by a change and explain any new assumptions, representation choices
or operation costs. Keep editorial changes separate from changes to proofs,
theorem statements and dependency versions.

## Verification

Run the [package checks and Lean verification](docs/VERIFY.md) and record
the revision and commands in the pull request. Report source checks, Lean
results and experimental observations separately. Do not introduce proof
holes or project axioms to discharge proof obligations.

When a verification input changes, review the source diff and update its
SHA-256 entry in [the source manifest](provenance/source-manifest.json).
A matching hash identifies the reviewed input; it does not validate a proof.
Keep development notes in the review and explain the mathematical results
and their assumptions in the reading guide.
