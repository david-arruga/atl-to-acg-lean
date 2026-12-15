# Repository map and reading order

[Home](../README.md) · [Reading guide](READING_GUIDE.md) · [Results](RESULTS.md) · [Verification](VERIFY.md)

For the main result, open [the equivalence](../Lean/ATLCompilation.lean#L3208-L3211)
and follow the first route below. For an executable answer, start at
[the decision certificate](../Lean/ACGFiniteInputDecision.lean#L102) and follow
the second. The [thematic index](MODULE_INDEX.md) links all 72 library modules,
three inspection files and their direct project imports.

## Mathematical route: the central ATL-to-ACG theorem

| Order | Source | Role |
|---|---|---|
| 1 | [CGS.lean](../Lean/CGS.lean) | States, legal local/joint/coalition moves, transition outcomes and scope. |
| 2 | [ATL.lean](../Lean/ATL.lean) | Formula syntax, histories and satisfaction; strategy data is defined in CGS. |
| 3 | [Automata.lean](../Lean/Automata.lean), [Games.lean](../Lean/Games.lean), [ACG.lean](../Lean/ACG.lean) | Automata/game infrastructure, ACG runs and acceptance-game correspondence. |
| 4 | **[ATLCompilation.lean](../Lean/ATLCompilation.lean)** | **Normalization, explicit compilation, soundness, completeness and the semantic main theorems.** |
| 5 | **[ATLExecutable.lean](../Lean/ATLExecutable.lean)** | **Executable occurrence representation, two-way run correspondence, output size and symbolic-compilation counter.** |

### Following the central proof

1. Read [the strategy semantics](../Lean/ATL.lean#L290) alongside the
   [strategic atoms](../Lean/ACG.lean#L28) and [transition rules](../Lean/ATLCompilation.lean#L166).
2. Pick a [temporal case](READING_GUIDE.md#8-why-the-translation-is-correct).
   [`finite_correct`](../Lean/ATLCompilation.lean#L3089) assembles the cases.
   [`compile_correct`](../Lean/ATLCompilation.lean#L3153) uses normalization
   to return to the original input.
3. Follow [history-dependent acceptance](../Lean/ATLCompilation.lean#L3172)
   to [positional acceptance](../Lean/ATLCompilation.lean#L3198) and the
   [initial-state theorem](../Lean/ATLCompilation.lean#L3208).
4. Compare [formula labels](../Lean/ATLCompilation.lean#L3607) and
   [executable references](../Lean/ATLExecutable.lean#L1449).

The first three steps establish the semantic result independently of a finite solver.

## Additional route: decision on an explicitly finite model

To trace one call, begin at [`decideInputTimed`](../Lean/ACGFiniteInputDecision.lean#L57).
It [compiles the program](../Lean/ACGFiniteInputDecision.lean#L17) and calls
[`runProgramTimed`](../Lean/ACGFiniteProgramDecision.lean#L136), which
[prepares the arena and initial index](../Lean/ACGFiniteProgramDecision.lean#L92)
and [reads the initial bit](../Lean/ACGFiniteProgramDecision.lean#L36) from the
[indexed solver](../Lean/BuchiSolverIndexedCost.lean#L161).
The [nonzero initial index example](../Lean/ACGFiniteInputDecisionRegression.lean#L29)
shows why the lookup matters.

| Group | Representative modules | What to look for |
|---|---|---|
| Transition supports | [ACGMinimalSupports](../Lean/ACGMinimalSupports.lean), [ACGExecutableTransition](../Lean/ACGExecutableTransition.lean) | Minimal supports and the compiled transition shapes. |
| Finite model and arena | [ACGFiniteMoves](../Lean/ACGFiniteMoves.lean), [ACGFiniteArena](../Lean/ACGFiniteArena.lean), [ACGFiniteEnumeration](../Lean/ACGFiniteEnumeration.lean), [ACGFiniteAdjacency](../Lean/ACGFiniteAdjacency.lean) | Legal moves, vertex enumeration, totality, owner/edge correspondence. |
| Strategy/acceptance transport | [ACGFiniteStrategyTransport](../Lean/ACGFiniteStrategyTransport.lean), [ACGFiniteAcceptTransport](../Lean/ACGFiniteAcceptTransport.lean), [ACGFiniteRejectWinning](../Lean/ACGFiniteRejectWinning.lean), [ACGFinitePipeline](../Lean/ACGFinitePipeline.lean) | How the finite solver-facing arena inherits the semantic interpretation. |
| Generic Büchi solver | [BuchiSolver](../Lean/BuchiSolver.lean), [BuchiSolverCorrectness](../Lean/BuchiSolverCorrectness.lean), [BuchiAttractorIndexed](../Lean/BuchiAttractorIndexed.lean), [BuchiSolverIndexed](../Lean/BuchiSolverIndexed.lean) | Attractors, elimination, indexed execution and winning regions. |
| Direct adjacency | [ACGFiniteDirectSuccessors](../Lean/ACGFiniteDirectSuccessors.lean), [ACGFiniteDirectAdjacency](../Lean/ACGFiniteDirectAdjacency.lean), [ACGFiniteDirectSolver](../Lean/ACGFiniteDirectSolver.lean) | An alternative row construction linked to the same game and answer. |
| Global construction and packing | [ACGFiniteGlobalRowsCost](../Lean/ACGFiniteGlobalRowsCost.lean), [ACGFiniteMetadataPacking](../Lean/ACGFiniteMetadataPacking.lean), [ACGFinitePackedArena](../Lean/ACGFinitePackedArena.lean) | Generated rows, indices, owners, Büchi mask and complete solver input. |
| Complete decision | [ACGFiniteProgramDecision](../Lean/ACGFiniteProgramDecision.lean), **[ACGFiniteInputDecision](../Lean/ACGFiniteInputDecision.lean)** | Composition of the decision procedure and its cost certificate. |
| Input-only cost bound | [ACGFiniteExplicitDecisionBound](../Lean/ACGFiniteExplicitDecisionBound.lean), [ACGFiniteDecisionPolynomialGrowth](../Lean/ACGFiniteDecisionPolynomialGrowth.lean) | Elimination of generated-object parameters and the fixed-CGS cubic corollary. |
| Concrete regressions | [ACGFiniteGlobalRowsRegression](../Lean/ACGFiniteGlobalRowsRegression.lean), [ACGFinitePackedArenaRegression](../Lean/ACGFinitePackedArenaRegression.lean), [ACGFiniteInputDecisionRegression](../Lean/ACGFiniteInputDecisionRegression.lean) | Small checked examples; not substitutes for universal proofs. |

Names ending in `Size`, `Volume`, `Cost` or `Bound` identify size estimates, counter instrumentation or inequalities. The distinction must be checked in the declaration: a vertex-count lemma alone is not a construction-time theorem. Some files are proof-only; others define the timed implementation and prove its value correspondence.

`HistoricalGameDisjoint.lean` establishes facts about history-dependent game
strategies used in the acceptance correspondence.
