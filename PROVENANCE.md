# Source provenance

Author: David Arruga.

The original distribution (v1.0.0) used the Lean sources from revision
`45482bc7fa381fa1ef2ad2ae1986d911c66dbe14`. The current edition groups inspection commands in
`Lean/Verification/` and revises the English documentation. The plant example
uses `simulatePlantStep`; the two-loop counterexample is named
`GamesRegression.determinacy_without_play_consistency_false`. These two auxiliary
identifiers have changed. Helper lemmas omit unused instance arguments;
the Büchi and co-Büchi recurrence characterizations use `Finite` rather than
a supplied `Fintype` enumeration. The compilation and model-checking results
retain their mathematical content. The build does not fetch the original revision.

`provenance/source-manifest.json` records SHA-256 hashes for the supplied Lean
files and build configurations. The package checker verifies their integrity,
but hashes are not a substitute for checking the proofs with Lean.
