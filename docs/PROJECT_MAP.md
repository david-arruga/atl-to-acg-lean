# Repository map and reading order

[Home](../README.md) · [Reading guide](READING_GUIDE.md) · [Results](RESULTS.md) · [Verification](VERIFY.md)

The library contains 72 proof modules and three inspection entry points.
[MODULE_INDEX.md](MODULE_INDEX.md) lists these 75 files and their direct project imports.

## Mathematical route: the central ATL-to-ACG theorem

| Order | Source | Role |
|---|---|---|
| 1 | [CGS.lean](../Lean/CGS.lean) | States, legal local/joint/coalition moves, transition outcomes and scope. |
| 2 | [ATL.lean](../Lean/ATL.lean) | Formula syntax, histories and satisfaction; strategy data is defined in CGS. |
| 3 | [Automata.lean](../Lean/Automata.lean), [Games.lean](../Lean/Games.lean), [ACG.lean](../Lean/ACG.lean) | Automata/game infrastructure, ACG runs and acceptance-game correspondence. |
| 4 | **[ATLCompilation.lean](../Lean/ATLCompilation.lean)** | **Normalization, explicit compilation, soundness, completeness and the semantic main theorems.** |
| 5 | **[ATLExecutable.lean](../Lean/ATLExecutable.lean)** | **Executable occurrence representation, two-way run correspondence, output size and symbolic-compilation counter.** |

The central stopping point is `ATLCompilation.compile_correct` / `compile_accepts_iff`, followed by `formula_compile_run_correct` and the executable bridges. The later finite solver is not needed to define the semantic contribution.

The semantic compiler connects CGS/ATL semantics with ACG acceptance. The
executable representation is then related to that compiler; finite arena and
solver modules extend the result to a decision procedure. The tables here give
a reading order; the [module index](MODULE_INDEX.md) gives actual direct imports.

## Additional route: decision on an explicitly finite model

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
