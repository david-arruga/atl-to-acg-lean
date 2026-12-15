# Complete Lean module index

[Home](../README.md) · [Proof map](PROJECT_MAP.md) · [Results](RESULTS.md) · [Verify](VERIFY.md)

Choose a topic, then follow a module name to its source. The second column
links to the project modules imported by that file. Lean and Mathlib imports
are omitted. The first nine groups cover the 72 library modules. Three further
files inspect the compiled library.

[Semantics and compilation](#semantics-and-compilation) · [Büchi games](#b%C3%BCchi-games)

[Transitions and finite arenas](#transitions-and-finite-arenas) · [Strategies and acceptance](#strategies-and-acceptance)

[Game size and solver cost](#game-size-and-solver-cost) · [Successors and row costs](#successors-and-row-costs)

[Enumeration and packing](#enumeration-and-packing) · [Decision and bounds](#decision-and-bounds)

[Examples](#examples) · [Inspection](#inspection)

## Semantics and compilation

| Module | Direct project imports |
| --- | --- |
| [`CGS`](../Lean/CGS.lean) | — |
| [`ATL`](../Lean/ATL.lean) | [`CGS`](../Lean/CGS.lean) |
| [`Automata`](../Lean/Automata.lean) | [`ATL`](../Lean/ATL.lean) |
| [`Games`](../Lean/Games.lean) | [`Automata`](../Lean/Automata.lean) |
| [`ACG`](../Lean/ACG.lean) | [`Games`](../Lean/Games.lean) |
| [`ATLCompilation`](../Lean/ATLCompilation.lean) | [`ACG`](../Lean/ACG.lean) |
| [`ATLExecutable`](../Lean/ATLExecutable.lean) | [`ATLCompilation`](../Lean/ATLCompilation.lean) |

## Büchi games

| Module | Direct project imports |
| --- | --- |
| [`BuchiSolver`](../Lean/BuchiSolver.lean) | [`Games`](../Lean/Games.lean) |
| [`BuchiSolverCorrectness`](../Lean/BuchiSolverCorrectness.lean) | [`BuchiSolver`](../Lean/BuchiSolver.lean) |
| [`BuchiAttractorQueue`](../Lean/BuchiAttractorQueue.lean) | [`BuchiSolver`](../Lean/BuchiSolver.lean) |
| [`BuchiAttractorQueueCorrectness`](../Lean/BuchiAttractorQueueCorrectness.lean) | [`BuchiAttractorQueue`](../Lean/BuchiAttractorQueue.lean) |
| [`BuchiAttractorQueueCost`](../Lean/BuchiAttractorQueueCost.lean) | [`BuchiAttractorIndexed`](../Lean/BuchiAttractorIndexed.lean), [`BuchiAttractorAdjacencyCost`](../Lean/BuchiAttractorAdjacencyCost.lean) |
| [`BuchiAttractorAdjacency`](../Lean/BuchiAttractorAdjacency.lean) | [`BuchiAttractorQueueCorrectness`](../Lean/BuchiAttractorQueueCorrectness.lean) |
| [`BuchiAttractorAdjacencyCost`](../Lean/BuchiAttractorAdjacencyCost.lean) | [`BuchiAttractorAdjacency`](../Lean/BuchiAttractorAdjacency.lean) |
| [`BuchiAttractorIndexed`](../Lean/BuchiAttractorIndexed.lean) | [`BuchiAttractorAdjacency`](../Lean/BuchiAttractorAdjacency.lean) |
| [`BuchiAttractorCost`](../Lean/BuchiAttractorCost.lean) | [`BuchiAttractorQueueCost`](../Lean/BuchiAttractorQueueCost.lean) |
| [`BuchiSolverIndexed`](../Lean/BuchiSolverIndexed.lean) | [`BuchiSolverCorrectness`](../Lean/BuchiSolverCorrectness.lean), [`BuchiAttractorIndexed`](../Lean/BuchiAttractorIndexed.lean) |
| [`BuchiSolverIndexedCost`](../Lean/BuchiSolverIndexedCost.lean) | [`BuchiSolverIndexed`](../Lean/BuchiSolverIndexed.lean), [`BuchiAttractorCost`](../Lean/BuchiAttractorCost.lean) |

## Transitions and finite arenas

| Module | Direct project imports |
| --- | --- |
| [`ACGMinimalSupports`](../Lean/ACGMinimalSupports.lean) | [`Automata`](../Lean/Automata.lean) |
| [`ACGExecutableTransition`](../Lean/ACGExecutableTransition.lean) | [`ATLExecutable`](../Lean/ATLExecutable.lean), [`ACGMinimalSupports`](../Lean/ACGMinimalSupports.lean) |
| [`ACGFiniteMoves`](../Lean/ACGFiniteMoves.lean) | [`ACGExecutableTransition`](../Lean/ACGExecutableTransition.lean) |
| [`ACGFiniteArena`](../Lean/ACGFiniteArena.lean) | [`ACGFiniteMoves`](../Lean/ACGFiniteMoves.lean) |
| [`ACGFiniteEnumeration`](../Lean/ACGFiniteEnumeration.lean) | [`ACGFiniteArena`](../Lean/ACGFiniteArena.lean) |
| [`ACGFiniteUsedAtoms`](../Lean/ACGFiniteUsedAtoms.lean) | [`ACGFiniteEnumeration`](../Lean/ACGFiniteEnumeration.lean) |
| [`ACGFiniteAdjacency`](../Lean/ACGFiniteAdjacency.lean) | [`ACGFiniteEnumeration`](../Lean/ACGFiniteEnumeration.lean), [`BuchiAttractorAdjacency`](../Lean/BuchiAttractorAdjacency.lean) |
| [`ACGFiniteArenaRoundtrip`](../Lean/ACGFiniteArenaRoundtrip.lean) | [`ACGFiniteAdjacency`](../Lean/ACGFiniteAdjacency.lean) |
| [`ACGFiniteStatePruning`](../Lean/ACGFiniteStatePruning.lean) | [`ACGFiniteArenaRoundtrip`](../Lean/ACGFiniteArenaRoundtrip.lean) |

## Strategies and acceptance

| Module | Direct project imports |
| --- | --- |
| [`HistoricalGameDisjoint`](../Lean/HistoricalGameDisjoint.lean) | [`Games`](../Lean/Games.lean) |
| [`ACGFiniteStrategyTransport`](../Lean/ACGFiniteStrategyTransport.lean) | [`ACGFiniteStatePruning`](../Lean/ACGFiniteStatePruning.lean) |
| [`ACGFiniteAcceptTransport`](../Lean/ACGFiniteAcceptTransport.lean) | [`ACGFiniteStrategyTransport`](../Lean/ACGFiniteStrategyTransport.lean) |
| [`ACGFiniteRejectTransport`](../Lean/ACGFiniteRejectTransport.lean) | [`ACGFiniteStrategyTransport`](../Lean/ACGFiniteStrategyTransport.lean), [`HistoricalGameDisjoint`](../Lean/HistoricalGameDisjoint.lean) |
| [`ACGFiniteRejectWinning`](../Lean/ACGFiniteRejectWinning.lean) | [`ACGFiniteRejectTransport`](../Lean/ACGFiniteRejectTransport.lean) |
| [`ACGFiniteSolverCorrectness`](../Lean/ACGFiniteSolverCorrectness.lean) | [`BuchiSolverIndexed`](../Lean/BuchiSolverIndexed.lean), [`ACGFiniteAcceptTransport`](../Lean/ACGFiniteAcceptTransport.lean), [`ACGFiniteRejectWinning`](../Lean/ACGFiniteRejectWinning.lean) |
| [`ACGFinitePipeline`](../Lean/ACGFinitePipeline.lean) | [`ACGFiniteSolverCorrectness`](../Lean/ACGFiniteSolverCorrectness.lean) |
| [`ACGFiniteInitialIndex`](../Lean/ACGFiniteInitialIndex.lean) | [`ACGFinitePipeline`](../Lean/ACGFinitePipeline.lean) |

## Game size and solver cost

| Module | Direct project imports |
| --- | --- |
| [`ACGFiniteMoveVolume`](../Lean/ACGFiniteMoveVolume.lean) | [`ACGFiniteEnumeration`](../Lean/ACGFiniteEnumeration.lean) |
| [`ACGFiniteEnumerationSize`](../Lean/ACGFiniteEnumerationSize.lean) | [`ACGFiniteEnumeration`](../Lean/ACGFiniteEnumeration.lean) |
| [`ACGFiniteVertexSize`](../Lean/ACGFiniteVertexSize.lean) | [`ACGFiniteEnumerationSize`](../Lean/ACGFiniteEnumerationSize.lean), [`ACGFiniteMoveVolume`](../Lean/ACGFiniteMoveVolume.lean) |
| [`ACGFiniteEdgeLocal`](../Lean/ACGFiniteEdgeLocal.lean) | [`ACGFiniteAdjacency`](../Lean/ACGFiniteAdjacency.lean), [`ACGFiniteMoveVolume`](../Lean/ACGFiniteMoveVolume.lean) |
| [`ACGFiniteEdgeSize`](../Lean/ACGFiniteEdgeSize.lean) | [`ACGFiniteVertexSize`](../Lean/ACGFiniteVertexSize.lean), [`ACGFiniteEdgeLocal`](../Lean/ACGFiniteEdgeLocal.lean), [`BuchiAttractorAdjacencyCost`](../Lean/BuchiAttractorAdjacencyCost.lean) |
| [`ACGFiniteEdgeFamilies`](../Lean/ACGFiniteEdgeFamilies.lean) | [`ACGFiniteEdgeSize`](../Lean/ACGFiniteEdgeSize.lean) |
| [`ACGFiniteSolverPipelineCost`](../Lean/ACGFiniteSolverPipelineCost.lean) | [`ACGFiniteEdgeFamilies`](../Lean/ACGFiniteEdgeFamilies.lean), [`BuchiSolverIndexedCost`](../Lean/BuchiSolverIndexedCost.lean) |
| [`ACGFiniteInputSolverCost`](../Lean/ACGFiniteInputSolverCost.lean) | [`ACGFiniteSolverPipelineCost`](../Lean/ACGFiniteSolverPipelineCost.lean) |
| [`ACGFiniteATLSolverCost`](../Lean/ACGFiniteATLSolverCost.lean) | [`ACGFiniteInputSolverCost`](../Lean/ACGFiniteInputSolverCost.lean) |
| [`ACGFiniteATLDecisionCertificate`](../Lean/ACGFiniteATLDecisionCertificate.lean) | [`ACGFiniteInitialIndex`](../Lean/ACGFiniteInitialIndex.lean), [`ACGFiniteATLSolverCost`](../Lean/ACGFiniteATLSolverCost.lean) |

## Successors and row costs

| Module | Direct project imports |
| --- | --- |
| [`ACGFiniteDirectSuccessors`](../Lean/ACGFiniteDirectSuccessors.lean) | [`ACGFiniteAdjacency`](../Lean/ACGFiniteAdjacency.lean) |
| [`ACGFiniteDirectAdjacency`](../Lean/ACGFiniteDirectAdjacency.lean) | [`ACGFiniteDirectSuccessors`](../Lean/ACGFiniteDirectSuccessors.lean), [`ACGFiniteEdgeLocal`](../Lean/ACGFiniteEdgeLocal.lean), [`BuchiAttractorAdjacency`](../Lean/BuchiAttractorAdjacency.lean) |
| [`ACGFiniteDirectSolver`](../Lean/ACGFiniteDirectSolver.lean) | [`ACGFiniteDirectAdjacency`](../Lean/ACGFiniteDirectAdjacency.lean), [`ACGFiniteATLDecisionCertificate`](../Lean/ACGFiniteATLDecisionCertificate.lean) |
| [`ACGFiniteDirectIndexCost`](../Lean/ACGFiniteDirectIndexCost.lean) | [`ACGFiniteDirectSolver`](../Lean/ACGFiniteDirectSolver.lean) |
| [`ACGFiniteListCost`](../Lean/ACGFiniteListCost.lean) | [`ACGFiniteDirectIndexCost`](../Lean/ACGFiniteDirectIndexCost.lean) |
| [`ACGFiniteDirectRowCost`](../Lean/ACGFiniteDirectRowCost.lean) | [`ACGFiniteListCost`](../Lean/ACGFiniteListCost.lean) |
| [`ACGFinitePreparedRowsCost`](../Lean/ACGFinitePreparedRowsCost.lean) | [`ACGFiniteDirectRowCost`](../Lean/ACGFiniteDirectRowCost.lean) |
| [`ACGFinitePreparationPrimitives`](../Lean/ACGFinitePreparationPrimitives.lean) | [`ACGFinitePreparedRowsCost`](../Lean/ACGFinitePreparedRowsCost.lean) |
| [`ACGFiniteSupportPreparationCost`](../Lean/ACGFiniteSupportPreparationCost.lean) | [`ACGFinitePreparationPrimitives`](../Lean/ACGFinitePreparationPrimitives.lean) |
| [`ACGFiniteProgramSupportCost`](../Lean/ACGFiniteProgramSupportCost.lean) | [`ACGFiniteSupportPreparationCost`](../Lean/ACGFiniteSupportPreparationCost.lean) |
| [`ACGFiniteAtomPreparationCost`](../Lean/ACGFiniteAtomPreparationCost.lean) | [`ACGFiniteProgramSupportCost`](../Lean/ACGFiniteProgramSupportCost.lean) |
| [`ACGFiniteLocalRowPreparationCost`](../Lean/ACGFiniteLocalRowPreparationCost.lean) | [`ACGFiniteAtomPreparationCost`](../Lean/ACGFiniteAtomPreparationCost.lean) |

## Enumeration and packing

| Module | Direct project imports |
| --- | --- |
| [`ACGFiniteGlobalCostPrimitives`](../Lean/ACGFiniteGlobalCostPrimitives.lean) | [`ACGFiniteLocalRowPreparationCost`](../Lean/ACGFiniteLocalRowPreparationCost.lean) |
| [`ACGFiniteGlobalEnumeration`](../Lean/ACGFiniteGlobalEnumeration.lean) | [`ACGFiniteGlobalCostPrimitives`](../Lean/ACGFiniteGlobalCostPrimitives.lean) |
| [`ACGFiniteGlobalEnumerationCost`](../Lean/ACGFiniteGlobalEnumerationCost.lean) | [`ACGFiniteGlobalEnumeration`](../Lean/ACGFiniteGlobalEnumeration.lean) |
| [`ACGFiniteGlobalRowsCost`](../Lean/ACGFiniteGlobalRowsCost.lean) | [`ACGFiniteGlobalEnumerationCost`](../Lean/ACGFiniteGlobalEnumerationCost.lean) |
| [`ACGFiniteVectorPackingCost`](../Lean/ACGFiniteVectorPackingCost.lean) | [`ACGFiniteGlobalRowsCost`](../Lean/ACGFiniteGlobalRowsCost.lean) |
| [`ACGFiniteMetadataPacking`](../Lean/ACGFiniteMetadataPacking.lean) | [`ACGFiniteVectorPackingCost`](../Lean/ACGFiniteVectorPackingCost.lean) |
| [`ACGFinitePackedArena`](../Lean/ACGFinitePackedArena.lean) | [`ACGFiniteMetadataPacking`](../Lean/ACGFiniteMetadataPacking.lean) |

## Decision and bounds

| Module | Direct project imports |
| --- | --- |
| [`ACGFiniteProgramDecision`](../Lean/ACGFiniteProgramDecision.lean) | [`ACGFinitePackedArena`](../Lean/ACGFinitePackedArena.lean) |
| [`ACGFiniteInputDecision`](../Lean/ACGFiniteInputDecision.lean) | [`ACGFiniteProgramDecision`](../Lean/ACGFiniteProgramDecision.lean) |
| [`ACGFiniteRowBudgetEnvelope`](../Lean/ACGFiniteRowBudgetEnvelope.lean) | [`ACGFiniteInputDecision`](../Lean/ACGFiniteInputDecision.lean) |
| [`ACGFiniteExplicitDecisionBound`](../Lean/ACGFiniteExplicitDecisionBound.lean) | [`ACGFiniteRowBudgetEnvelope`](../Lean/ACGFiniteRowBudgetEnvelope.lean), [`ACGFiniteInputSolverCost`](../Lean/ACGFiniteInputSolverCost.lean) |
| [`ACGFiniteDecisionPolynomialGrowth`](../Lean/ACGFiniteDecisionPolynomialGrowth.lean) | [`ACGFiniteExplicitDecisionBound`](../Lean/ACGFiniteExplicitDecisionBound.lean) |

## Examples

| Module | Direct project imports |
| --- | --- |
| [`ACGFiniteGlobalRowsRegression`](../Lean/ACGFiniteGlobalRowsRegression.lean) | [`ACGFiniteGlobalRowsCost`](../Lean/ACGFiniteGlobalRowsCost.lean) |
| [`ACGFinitePackedArenaRegression`](../Lean/ACGFinitePackedArenaRegression.lean) | [`ACGFinitePackedArena`](../Lean/ACGFinitePackedArena.lean), [`ACGFiniteGlobalRowsRegression`](../Lean/ACGFiniteGlobalRowsRegression.lean) |
| [`ACGFiniteInputDecisionRegression`](../Lean/ACGFiniteInputDecisionRegression.lean) | [`ACGFiniteInputDecision`](../Lean/ACGFiniteInputDecision.lean), [`ACGFiniteGlobalRowsRegression`](../Lean/ACGFiniteGlobalRowsRegression.lean) |

## Inspection

| Module | Direct project imports |
| --- | --- |
| [`Verification.Compilation`](../Lean/Verification/Compilation.lean) | [`ATLExecutable`](../Lean/ATLExecutable.lean) |
| [`Verification.FiniteDecision`](../Lean/Verification/FiniteDecision.lean) | [`ACGFiniteDecisionPolynomialGrowth`](../Lean/ACGFiniteDecisionPolynomialGrowth.lean) |
| [`Verification.Library`](../Lean/Verification/Library.lean) | [`ACGFiniteDecisionPolynomialGrowth`](../Lean/ACGFiniteDecisionPolynomialGrowth.lean), [`ACGFiniteInputDecisionRegression`](../Lean/ACGFiniteInputDecisionRegression.lean), [`ACGFinitePackedArenaRegression`](../Lean/ACGFinitePackedArenaRegression.lean), [`ACGFiniteUsedAtoms`](../Lean/ACGFiniteUsedAtoms.lean) |
