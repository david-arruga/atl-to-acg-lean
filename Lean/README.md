# Lean sources

[Project home](../README.md) · [Conceptual tour](../docs/READING_GUIDE.md) · [Results](../docs/RESULTS.md) · [Verify](../docs/VERIFY.md)

The library contains 72 modules. Three inspection files in
`Verification/` print theorem signatures, sample evaluations and axiom dependencies.
Run the commands in [the verification guide](../docs/VERIFY.md) from the repository root.

## Start with the central contribution

[Initial-state theorem](ATLCompilation.lean#L3208) · [Run-based theorem](ATLCompilation.lean#L3153) · [Inspect with Lake](../docs/VERIFY.md#inspect-the-compiler-with-lake)

To browse by topic, use the [module index](../docs/MODULE_INDEX.md).
It groups the source tree by mathematical role and links each direct project import.

| Source | Read it for |
|---|---|
| [CGS.lean](CGS.lean) and [ATL.lean](ATL.lean) | System states, legal actions, history-dependent strategies and ATL truth. |
| [ACG.lean](ACG.lean) | Automata, runs and the acceptance/game correspondences. |
| **[ATLCompilation.lean](ATLCompilation.lean)** | **The ATL-to-ACG construction and soundness/completeness.** |
| **[ATLExecutable.lean](ATLExecutable.lean)** | **The executable occurrence representation and its proven correspondence.** |
| [Verification/Compilation.lean](Verification/Compilation.lean) | Printed statements and the 12 selected compiler axiom reports. |

The [conceptual guide](../docs/READING_GUIDE.md) explains closure, strategies,
transition cases, Büchi and both correctness directions before the code details.
The [module map](../docs/PROJECT_MAP.md) groups the later arena/solver/cost modules;
the [complete index](../docs/MODULE_INDEX.md) lists every file and its imports.

## Additional finite-model application

[ACGFiniteInputDecision.lean](ACGFiniteInputDecision.lean#L57) contains the complete
coded decision procedure and its certificate. [ACGFiniteExplicitDecisionBound.lean](ACGFiniteExplicitDecisionBound.lean#L175)
and [ACGFiniteDecisionPolynomialGrowth.lean](ACGFiniteDecisionPolynomialGrowth.lean#L99)
contain the input-only counter bound and fixed-model growth corollary.
[Verification/FiniteDecision.lean](Verification/FiniteDecision.lean) inspects the
five additional advertised declarations. These extend rather than replace the
semantic compilation theorem.

[Verification/Library.lean](Verification/Library.lean) contains the power plant
examples and 854 further axiom queries. These checks are independent of the
choice of examples. See [the results inventory](../docs/RESULTS.md) for the
hypotheses and scope of each theorem family.
