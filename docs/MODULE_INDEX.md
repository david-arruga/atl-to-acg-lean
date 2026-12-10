# Complete Lean module index

[Home](../README.md) · [Conceptual tour](READING_GUIDE.md) · [Results](RESULTS.md) · [Module map](PROJECT_MAP.md) · [Verify](VERIFY.md)

All project Lean source files are under `Lean/`. Logical module and theorem names
are unchanged: `import ATLCompilation` still imports `Lean/ATLCompilation.lean`.
The 72 library modules below are explicit default Lake targets. The two
`Verification.*` files are inspection entry points executed by the reader checker.
External imports come from the pinned Lean toolchain or mathlib dependencies;
these are installed by Lake, not missing project scripts.

For a mathematical question, first use [the conceptual map](PROJECT_MAP.md) and
[the statement inventory](RESULTS.md). This exhaustive path/import index is for
locating every file, following dependencies or giving another reader or assistant
a navigable source snapshot. It is not a promise that an AI will read or correctly
interpret every file. Proof checking and reading hypotheses remain necessary.

The package checker validates the source inventory, local imports and build targets.

| Logical module | Source file | Direct project imports |
|---|---|---|
| `ACG` | [Lean/ACG.lean](../Lean/ACG.lean) | `Games` |
| `ACGExecutableTransition` | [Lean/ACGExecutableTransition.lean](../Lean/ACGExecutableTransition.lean) | `ATLExecutable`, `ACGMinimalSupports` |
| `ACGFiniteATLDecisionCertificate` | [Lean/ACGFiniteATLDecisionCertificate.lean](../Lean/ACGFiniteATLDecisionCertificate.lean) | `ACGFiniteInitialIndex`, `ACGFiniteATLSolverCost` |
| `ACGFiniteATLSolverCost` | [Lean/ACGFiniteATLSolverCost.lean](../Lean/ACGFiniteATLSolverCost.lean) | `ACGFiniteInputSolverCost` |
| `ACGFiniteAcceptTransport` | [Lean/ACGFiniteAcceptTransport.lean](../Lean/ACGFiniteAcceptTransport.lean) | `ACGFiniteStrategyTransport` |
| `ACGFiniteAdjacency` | [Lean/ACGFiniteAdjacency.lean](../Lean/ACGFiniteAdjacency.lean) | `ACGFiniteEnumeration`, `BuchiAttractorAdjacency` |
| `ACGFiniteArena` | [Lean/ACGFiniteArena.lean](../Lean/ACGFiniteArena.lean) | `ACGFiniteMoves` |
| `ACGFiniteArenaRoundtrip` | [Lean/ACGFiniteArenaRoundtrip.lean](../Lean/ACGFiniteArenaRoundtrip.lean) | `ACGFiniteAdjacency` |
| `ACGFiniteAtomPreparationCost` | [Lean/ACGFiniteAtomPreparationCost.lean](../Lean/ACGFiniteAtomPreparationCost.lean) | `ACGFiniteProgramSupportCost` |
| `ACGFiniteDecisionPolynomialGrowth` | [Lean/ACGFiniteDecisionPolynomialGrowth.lean](../Lean/ACGFiniteDecisionPolynomialGrowth.lean) | `ACGFiniteExplicitDecisionBound` |
| `ACGFiniteDirectAdjacency` | [Lean/ACGFiniteDirectAdjacency.lean](../Lean/ACGFiniteDirectAdjacency.lean) | `ACGFiniteDirectSuccessors`, `ACGFiniteEdgeLocal`, `BuchiAttractorAdjacency` |
| `ACGFiniteDirectIndexCost` | [Lean/ACGFiniteDirectIndexCost.lean](../Lean/ACGFiniteDirectIndexCost.lean) | `ACGFiniteDirectSolver` |
| `ACGFiniteDirectRowCost` | [Lean/ACGFiniteDirectRowCost.lean](../Lean/ACGFiniteDirectRowCost.lean) | `ACGFiniteListCost` |
| `ACGFiniteDirectSolver` | [Lean/ACGFiniteDirectSolver.lean](../Lean/ACGFiniteDirectSolver.lean) | `ACGFiniteDirectAdjacency`, `ACGFiniteATLDecisionCertificate` |
| `ACGFiniteDirectSuccessors` | [Lean/ACGFiniteDirectSuccessors.lean](../Lean/ACGFiniteDirectSuccessors.lean) | `ACGFiniteAdjacency` |
| `ACGFiniteEdgeFamilies` | [Lean/ACGFiniteEdgeFamilies.lean](../Lean/ACGFiniteEdgeFamilies.lean) | `ACGFiniteEdgeSize` |
| `ACGFiniteEdgeLocal` | [Lean/ACGFiniteEdgeLocal.lean](../Lean/ACGFiniteEdgeLocal.lean) | `ACGFiniteAdjacency`, `ACGFiniteMoveVolume` |
| `ACGFiniteEdgeSize` | [Lean/ACGFiniteEdgeSize.lean](../Lean/ACGFiniteEdgeSize.lean) | `ACGFiniteVertexSize`, `ACGFiniteEdgeLocal`, `BuchiAttractorAdjacencyCost` |
| `ACGFiniteEnumeration` | [Lean/ACGFiniteEnumeration.lean](../Lean/ACGFiniteEnumeration.lean) | `ACGFiniteArena` |
| `ACGFiniteEnumerationSize` | [Lean/ACGFiniteEnumerationSize.lean](../Lean/ACGFiniteEnumerationSize.lean) | `ACGFiniteEnumeration` |
| `ACGFiniteExplicitDecisionBound` | [Lean/ACGFiniteExplicitDecisionBound.lean](../Lean/ACGFiniteExplicitDecisionBound.lean) | `ACGFiniteRowBudgetEnvelope`, `ACGFiniteInputSolverCost` |
| `ACGFiniteGlobalCostPrimitives` | [Lean/ACGFiniteGlobalCostPrimitives.lean](../Lean/ACGFiniteGlobalCostPrimitives.lean) | `ACGFiniteLocalRowPreparationCost` |
| `ACGFiniteGlobalEnumeration` | [Lean/ACGFiniteGlobalEnumeration.lean](../Lean/ACGFiniteGlobalEnumeration.lean) | `ACGFiniteGlobalCostPrimitives` |
| `ACGFiniteGlobalEnumerationCost` | [Lean/ACGFiniteGlobalEnumerationCost.lean](../Lean/ACGFiniteGlobalEnumerationCost.lean) | `ACGFiniteGlobalEnumeration` |
| `ACGFiniteGlobalRowsCost` | [Lean/ACGFiniteGlobalRowsCost.lean](../Lean/ACGFiniteGlobalRowsCost.lean) | `ACGFiniteGlobalEnumerationCost` |
| `ACGFiniteGlobalRowsRegression` | [Lean/ACGFiniteGlobalRowsRegression.lean](../Lean/ACGFiniteGlobalRowsRegression.lean) | `ACGFiniteGlobalRowsCost` |
| `ACGFiniteInitialIndex` | [Lean/ACGFiniteInitialIndex.lean](../Lean/ACGFiniteInitialIndex.lean) | `ACGFinitePipeline` |
| `ACGFiniteInputDecision` | [Lean/ACGFiniteInputDecision.lean](../Lean/ACGFiniteInputDecision.lean) | `ACGFiniteProgramDecision` |
| `ACGFiniteInputDecisionRegression` | [Lean/ACGFiniteInputDecisionRegression.lean](../Lean/ACGFiniteInputDecisionRegression.lean) | `ACGFiniteInputDecision`, `ACGFiniteGlobalRowsRegression` |
| `ACGFiniteInputSolverCost` | [Lean/ACGFiniteInputSolverCost.lean](../Lean/ACGFiniteInputSolverCost.lean) | `ACGFiniteSolverPipelineCost` |
| `ACGFiniteListCost` | [Lean/ACGFiniteListCost.lean](../Lean/ACGFiniteListCost.lean) | `ACGFiniteDirectIndexCost` |
| `ACGFiniteLocalRowPreparationCost` | [Lean/ACGFiniteLocalRowPreparationCost.lean](../Lean/ACGFiniteLocalRowPreparationCost.lean) | `ACGFiniteAtomPreparationCost` |
| `ACGFiniteMetadataPacking` | [Lean/ACGFiniteMetadataPacking.lean](../Lean/ACGFiniteMetadataPacking.lean) | `ACGFiniteVectorPackingCost` |
| `ACGFiniteMoveVolume` | [Lean/ACGFiniteMoveVolume.lean](../Lean/ACGFiniteMoveVolume.lean) | `ACGFiniteEnumeration` |
| `ACGFiniteMoves` | [Lean/ACGFiniteMoves.lean](../Lean/ACGFiniteMoves.lean) | `ACGExecutableTransition` |
| `ACGFinitePackedArena` | [Lean/ACGFinitePackedArena.lean](../Lean/ACGFinitePackedArena.lean) | `ACGFiniteMetadataPacking` |
| `ACGFinitePackedArenaRegression` | [Lean/ACGFinitePackedArenaRegression.lean](../Lean/ACGFinitePackedArenaRegression.lean) | `ACGFinitePackedArena`, `ACGFiniteGlobalRowsRegression` |
| `ACGFinitePipeline` | [Lean/ACGFinitePipeline.lean](../Lean/ACGFinitePipeline.lean) | `ACGFiniteSolverCorrectness` |
| `ACGFinitePreparationPrimitives` | [Lean/ACGFinitePreparationPrimitives.lean](../Lean/ACGFinitePreparationPrimitives.lean) | `ACGFinitePreparedRowsCost` |
| `ACGFinitePreparedRowsCost` | [Lean/ACGFinitePreparedRowsCost.lean](../Lean/ACGFinitePreparedRowsCost.lean) | `ACGFiniteDirectRowCost` |
| `ACGFiniteProgramDecision` | [Lean/ACGFiniteProgramDecision.lean](../Lean/ACGFiniteProgramDecision.lean) | `ACGFinitePackedArena` |
| `ACGFiniteProgramSupportCost` | [Lean/ACGFiniteProgramSupportCost.lean](../Lean/ACGFiniteProgramSupportCost.lean) | `ACGFiniteSupportPreparationCost` |
| `ACGFiniteRejectTransport` | [Lean/ACGFiniteRejectTransport.lean](../Lean/ACGFiniteRejectTransport.lean) | `ACGFiniteStrategyTransport`, `HistoricalGameDisjoint` |
| `ACGFiniteRejectWinning` | [Lean/ACGFiniteRejectWinning.lean](../Lean/ACGFiniteRejectWinning.lean) | `ACGFiniteRejectTransport` |
| `ACGFiniteRowBudgetEnvelope` | [Lean/ACGFiniteRowBudgetEnvelope.lean](../Lean/ACGFiniteRowBudgetEnvelope.lean) | `ACGFiniteInputDecision` |
| `ACGFiniteSolverCorrectness` | [Lean/ACGFiniteSolverCorrectness.lean](../Lean/ACGFiniteSolverCorrectness.lean) | `BuchiSolverIndexed`, `ACGFiniteAcceptTransport`, `ACGFiniteRejectWinning` |
| `ACGFiniteSolverPipelineCost` | [Lean/ACGFiniteSolverPipelineCost.lean](../Lean/ACGFiniteSolverPipelineCost.lean) | `ACGFiniteEdgeFamilies`, `BuchiSolverIndexedCost` |
| `ACGFiniteStatePruning` | [Lean/ACGFiniteStatePruning.lean](../Lean/ACGFiniteStatePruning.lean) | `ACGFiniteArenaRoundtrip` |
| `ACGFiniteStrategyTransport` | [Lean/ACGFiniteStrategyTransport.lean](../Lean/ACGFiniteStrategyTransport.lean) | `ACGFiniteStatePruning` |
| `ACGFiniteSupportPreparationCost` | [Lean/ACGFiniteSupportPreparationCost.lean](../Lean/ACGFiniteSupportPreparationCost.lean) | `ACGFinitePreparationPrimitives` |
| `ACGFiniteUsedAtoms` | [Lean/ACGFiniteUsedAtoms.lean](../Lean/ACGFiniteUsedAtoms.lean) | `ACGFiniteEnumeration` |
| `ACGFiniteVectorPackingCost` | [Lean/ACGFiniteVectorPackingCost.lean](../Lean/ACGFiniteVectorPackingCost.lean) | `ACGFiniteGlobalRowsCost` |
| `ACGFiniteVertexSize` | [Lean/ACGFiniteVertexSize.lean](../Lean/ACGFiniteVertexSize.lean) | `ACGFiniteEnumerationSize`, `ACGFiniteMoveVolume` |
| `ACGMinimalSupports` | [Lean/ACGMinimalSupports.lean](../Lean/ACGMinimalSupports.lean) | `Automata` |
| `ATL` | [Lean/ATL.lean](../Lean/ATL.lean) | `CGS` |
| `ATLCompilation` | [Lean/ATLCompilation.lean](../Lean/ATLCompilation.lean) | `ACG` |
| `ATLExecutable` | [Lean/ATLExecutable.lean](../Lean/ATLExecutable.lean) | `ATLCompilation` |
| `Automata` | [Lean/Automata.lean](../Lean/Automata.lean) | `ATL` |
| `BuchiAttractorAdjacency` | [Lean/BuchiAttractorAdjacency.lean](../Lean/BuchiAttractorAdjacency.lean) | `BuchiAttractorQueueCorrectness` |
| `BuchiAttractorAdjacencyCost` | [Lean/BuchiAttractorAdjacencyCost.lean](../Lean/BuchiAttractorAdjacencyCost.lean) | `BuchiAttractorAdjacency` |
| `BuchiAttractorCost` | [Lean/BuchiAttractorCost.lean](../Lean/BuchiAttractorCost.lean) | `BuchiAttractorQueueCost` |
| `BuchiAttractorIndexed` | [Lean/BuchiAttractorIndexed.lean](../Lean/BuchiAttractorIndexed.lean) | `BuchiAttractorAdjacency` |
| `BuchiAttractorQueue` | [Lean/BuchiAttractorQueue.lean](../Lean/BuchiAttractorQueue.lean) | `BuchiSolver` |
| `BuchiAttractorQueueCorrectness` | [Lean/BuchiAttractorQueueCorrectness.lean](../Lean/BuchiAttractorQueueCorrectness.lean) | `BuchiAttractorQueue` |
| `BuchiAttractorQueueCost` | [Lean/BuchiAttractorQueueCost.lean](../Lean/BuchiAttractorQueueCost.lean) | `BuchiAttractorIndexed`, `BuchiAttractorAdjacencyCost` |
| `BuchiSolver` | [Lean/BuchiSolver.lean](../Lean/BuchiSolver.lean) | `Games` |
| `BuchiSolverCorrectness` | [Lean/BuchiSolverCorrectness.lean](../Lean/BuchiSolverCorrectness.lean) | `BuchiSolver` |
| `BuchiSolverIndexed` | [Lean/BuchiSolverIndexed.lean](../Lean/BuchiSolverIndexed.lean) | `BuchiSolverCorrectness`, `BuchiAttractorIndexed` |
| `BuchiSolverIndexedCost` | [Lean/BuchiSolverIndexedCost.lean](../Lean/BuchiSolverIndexedCost.lean) | `BuchiSolverIndexed`, `BuchiAttractorCost` |
| `CGS` | [Lean/CGS.lean](../Lean/CGS.lean) | — |
| `Games` | [Lean/Games.lean](../Lean/Games.lean) | `Automata` |
| `HistoricalGameDisjoint` | [Lean/HistoricalGameDisjoint.lean](../Lean/HistoricalGameDisjoint.lean) | `Games` |
| `Verification.Compilation` | [Lean/Verification/Compilation.lean](../Lean/Verification/Compilation.lean) | `ATLExecutable` |
| `Verification.FiniteDecision` | [Lean/Verification/FiniteDecision.lean](../Lean/Verification/FiniteDecision.lean) | `ACGFiniteDecisionPolynomialGrowth` |
