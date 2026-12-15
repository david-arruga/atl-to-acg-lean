# Source provenance

Author: David Arruga.

## Version 2.0.1

This documentation release preserves the imports, declarations, proofs and
dependency revisions of [2.0.0](https://github.com/david-arruga/atl-to-acg-lean/releases/tag/v2.0.0).
Existing Lean users can keep their imports unchanged.

- The [main theorem](Lean/ATLCompilation.lean#L3208-L3211) and its hypotheses
  now appear at the start of the [README](README.md).
- The [proof map](docs/PROJECT_MAP.md) and [thematic index](docs/MODULE_INDEX.md)
  link the mathematical argument, the executable decision procedure and their modules.
- The [reading guide](docs/READING_GUIDE.md) and source comments clarify
  assumptions, transition choices and the use of the indexed Büchi solver.
- The [literature guide](docs/REFERENCES.md) relates four publications to the
  formalization. The [verification guide](docs/VERIFY.md) includes a short
  inspection route using Lake.

## Version 2.0.0

The [first distribution](https://github.com/david-arruga/atl-to-acg-lean/releases/tag/v1.0.0)
used the Git tag `v1.0.0` and the Lake package version `0.1.0`. Starting with
2.0.0, the root [Lake package](lakefile.toml) and [citation metadata](CITATION.cff)
use the same version. The major version change marks a source compatibility
break for Lean users.

### Updating imports and calls

Keep `import ATLCompilation` for the semantic result. To inspect the finite
decision certificate as well, use the following imports in a Lean file.

```lean
import ATLCompilation
import ACGFiniteExplicitDecisionBound

#check ATLCompilation.compile_accepts_iff
#check ACGFiniteExplicitDecisionBound.input_polynomial_certificate
```

| In 1.0.0 | In 2.0.0 |
| --- | --- |
| `simularPaso` | [`simulatePlantStep`](Lean/CGS.lean) |
| `GamesRegression.old_determinacy_statement_false` | [`GamesRegression.determinacy_without_play_consistency_false`](Lean/Games.lean) |

In [Automata.lean](Lean/Automata.lean), `buchi_iff_recurrentState_of_fintype`
and `cobuchi_iff_Inf_of_fintype` now require `[Finite Q]`. The older signatures
required `[Fintype Q]`. If a call supplies instance arguments explicitly with
`@`, check their positions against the new signature. Some helper lemmas
also omit unused instance arguments.

The [verification guide](docs/VERIFY.md) lists the three inspection files and
explains the independent dependency check. The [result inventory](docs/RESULTS.md)
separates the semantic theorem from the finite decision and cost bounds.

## Source history

The initial import used Lean sources from development revision
`45482bc7fa381fa1ef2ad2ae1986d911c66dbe14`. The build does not
fetch the original revision. The current edition groups inspection commands in
`Lean/Verification/` and revises the English documentation. The compilation
and model-checking results retain their mathematical content.

`provenance/source-manifest.json` records SHA-256 hashes for the supplied Lean
files and build configurations. The package checker verifies their integrity,
but hashes are not a substitute for checking the proofs with Lean.
