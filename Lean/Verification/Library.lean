import ACGFiniteDecisionPolynomialGrowth
import ACGFiniteInputDecisionRegression
import ACGFinitePackedArenaRegression
import ACGFiniteUsedAtoms

/-!
# Library inspection

The signatures and sample transitions below illustrate the input model. The axiom
queries cover results beyond the compilation and finite-decision entry points.
-/

/-! ### Concurrent games and ATL -/

#check CGS
#check CoalitionMove
#check CounterMove
#check CounterStrategy
#check IsSuccessor
#check JointDecision
#check Move
#check Strategy
#check combineMoves
#check counterMoveOutcome
#check goranko_van_drimmelen
#check moveOutcome
#check plantTau
#check restrictJoint

-- These four judgments are propositions, not proofs of satisfaction.
#check (PowerPlantCGS, PlantState.start) ⊨ formula_valve_safe
#check (PowerPlantCGS, PlantState.start) ⊨ formula_reactor_recovery
#check (PowerPlantCGS, PlantState.start) ⊨ formula_valve_cannot_block_efficient
#check (PowerPlantCGS, PlantState.start) ⊨ formula_dual_reactor_efficient

/-! ### Power plant transitions -/

-- Expected state: efficient.
#reduce simulatePlantStep PlantState.start 1 2

-- Expected state: danger.
#reduce simulatePlantStep PlantState.efficient 1 2

-- Expected state: underpowered.
#reduce simulatePlantStep PlantState.danger 2 1

-- Expected state: start.
#reduce simulatePlantStep PlantState.shutdown 2 1

/-! ### ACG -/

#print axioms acg_box_coverage_iff
#print axioms acg_diamond_coverage_iff_counterMove
#print axioms acg_diamond_quantifier_duality
#print axioms acg_accepts_top_by_run
#print axioms acg_rejects_bot_by_run
#print axioms acg_positional_implies_history
#print axioms acg_box_response_iff
#print axioms acg_diamond_response_iff
#print axioms ACGRunOps.buchi_child
#print axioms ACGRunOps.buchi_graft
#print axioms ACGRunOps.child_accepts
#print axioms ACGRunOps.acceptance_root_condition
#print axioms ACGRunOps.accepts_graft
#print axioms ACGRunOps.accepts_silent_iff
#print axioms ACGRunOps.accepts_and_iff
#print axioms ACGRunOps.accepts_or_iff
#print axioms ACGRunOps.accepts_box_iff
#print axioms ACGRunOps.accepts_diamond_iff
#print axioms ACGRunGame.atom_round_iff_coverage
#print axioms ACGRunGame.state_round_iff_coverage
#print axioms ACGRunGame.valid_run_node_round
#print axioms ACGRunGame.top_play_wins
#print axioms ACGRunGame.bot_play_loses
#print axioms ACGRunGame.buchi_sampling_iff
#print axioms ACGRunGame.state_sampling_buchi_iff
#print axioms ACGRunGame.advance_child
#print axioms ACGRunGame.safe_acc_move
#print axioms ACGRunGame.safe_rej_move
#print axioms ACGRunGame.runStrategy_valid
#print axioms ACGRunGame.runStrategy_invariant
#print axioms ACGRunGame.runStrategy_nextSafe
#print axioms ACGRunGame.runStrategy_state_arrival
#print axioms ACGRunGame.runStrategy_avoids_bot
#print axioms ACGRunGame.phase_drop
#print axioms ACGRunGame.nonsink_future_state
#print axioms ACGRunGame.trace_stays_between_states
#print axioms ACGRunGame.runStrategy_wins
#print axioms ACGRunGame.run_implies_history
#print axioms ACGHistoryRun.bot_not_winning
#print axioms ACGHistoryRun.winning_state_model
#print axioms ACGHistoryRun.winning_state_finite_model
#print axioms ACGHistoryRun.winning_atom_coverage
#print axioms ACGHistoryRun.history_acceptance_root_condition
#print axioms ACGHistoryRun.reachable_not_bot
#print axioms ACGHistoryRun.winning_atom_segments
#print axioms ACGHistoryRun.round_progress
#print axioms ACGHistoryRun.state_round_support
#print axioms ACGHistoryRun.atom_finite_labels
#print axioms ACGHistoryRun.transition_finite_labels
#print axioms ACGHistoryRun.child_family_exists
#print axioms ACGHistoryRun.unfoldedRun_valid
#print axioms ACGHistoryRun.branch_history_exists
#print axioms ACGHistoryRun.BranchHistory.length_bounds
#print axioms ACGHistoryRun.BranchHistory.histories_nested
#print axioms ACGHistoryRun.BranchHistory.prefix_extension
#print axioms ACGHistoryRun.BranchHistory.common_play
#print axioms ACGHistoryRun.BranchHistory.buchi
#print axioms ACGHistoryRun.unfoldedRun_accepting
#print axioms ACGHistoryRun.history_implies_run
#print axioms ACGHistoryRun.history_iff_run
#print axioms acg_positional_implies_run_from
#print axioms acg_accepts_of_progress_certificate
#print axioms finite_strategic_atoms
#print axioms acg_arena_finitely_branching
#print axioms acg_history_iff_positional_from
#print axioms acg_positional_iff_run_from

/-! ### ACGExecutableTransition -/

#print axioms ACGExecutableTransition.Atom.decode_injective
#print axioms ACGExecutableTransition.literalValue_correct
#print axioms ACGExecutableTransition.evaluate_correct
#print axioms ACGExecutableTransition.supports_exact
#print axioms ACGExecutableTransition.supports_coverage
#print axioms ACGExecutableTransition.supports_decoded_exact
#print axioms ACGExecutableTransition.decodeCoal_injective
#print axioms ACGExecutableTransition.boolean_supports_decoded_exact
#print axioms ACGExecutableTransition.emit_shape_bounds
#print axioms ACGExecutableTransition.emit_supports_bounds
#print axioms ACGExecutableTransition.programSupports_coverage
#print axioms ACGExecutableTransition.programSupports_bounds

/-! ### ACGFiniteATLDecisionCertificate -/

#print axioms ACGFiniteATLDecisionCertificate.atl_solveMaskTimed_iff_models
#print axioms ACGFiniteATLDecisionCertificate.atl_timed_solver_certificate

/-! ### ACGFiniteATLSolverCost -/

#print axioms ACGFiniteATLSolverCost.inputArenaVolumeUpper_encoded_eq
#print axioms ACGFiniteATLSolverCost.solveMaskTimed_atl_bound

/-! ### ACGFiniteAcceptTransport -/

#print axioms ACGFiniteAcceptTransport.accChoose_legal
#print axioms ACGFiniteAcceptTransport.accStep_reject
#print axioms ACGFiniteAcceptTransport.finite_accept_implies_semantic_history
#print axioms ACGFiniteAcceptTransport.finite_accept_implies_semantic

/-! ### ACGFiniteAdjacency -/

#print axioms ACGFiniteAdjacency.vertexAt_mem
#print axioms ACGFiniteAdjacency.mem_succRow
#print axioms ACGFiniteAdjacency.succRow_nodup
#print axioms ACGFiniteAdjacency.succRow_nonempty
#print axioms ACGFiniteAdjacency.adjacency_owner
#print axioms ACGFiniteAdjacency.mem_toArena_succ
#print axioms ACGFiniteAdjacency.indexed_owner_correct
#print axioms ACGFiniteAdjacency.indexed_buchi_correct
#print axioms ACGFiniteAdjacency.indexed_edge_sound

/-! ### ACGFiniteArena -/

#print axioms ACGFiniteArena.successors_closed
#print axioms ACGFiniteArena.successors_nonempty
#print axioms ACGFiniteArena.ownerAcc_correct
#print axioms ACGFiniteArena.buchiBit_correct
#print axioms ACGFiniteArena.successor_sound
#print axioms ACGFiniteArena.silent_successors

/-! ### ACGFiniteArenaRoundtrip -/

#print axioms ACGFiniteArenaRoundtrip.successor_complete_nonstate

/-! ### ACGFiniteAtomPreparationCost -/

#print axioms ACGFiniteAtomPreparationCost.programStatesTimed_value
#print axioms ACGFiniteAtomPreparationCost.programStatesTimed_bound
#print axioms ACGFiniteAtomPreparationCost.atomBlockTimed_value
#print axioms ACGFiniteAtomPreparationCost.atomBlockTimed_length
#print axioms ACGFiniteAtomPreparationCost.atomBlockTimed_bound
#print axioms ACGFiniteAtomPreparationCost.atomCodeTimed_value
#print axioms ACGFiniteAtomPreparationCost.atomCodeTimed_bound

/-! ### ACGFiniteDecisionPolynomialGrowth -/

#print axioms ACGFiniteDecisionPolynomialGrowth.inputPolynomial_cubic_bound
#print axioms ACGFiniteDecisionPolynomialGrowth.decideInputTimed_cubic_formula_bound

/-! ### ACGFiniteDirectAdjacency -/

#print axioms ACGFiniteDirectAdjacency.vertexAt_vertexIndexOf
#print axioms ACGFiniteDirectAdjacency.vertexIndexOf_vertexAt
#print axioms ACGFiniteDirectAdjacency.mem_directSuccRow_iff
#print axioms ACGFiniteDirectAdjacency.directSuccRow_nodup
#print axioms ACGFiniteDirectAdjacency.directSuccRow_nonempty
#print axioms ACGFiniteDirectAdjacency.mem_directAdjacency_succ

/-! ### ACGFiniteDirectIndexCost -/

#print axioms ACGFiniteDirectIndexCost.ListIndex.idxOfTimed_value
#print axioms ACGFiniteDirectIndexCost.ListIndex.idxOfTimed_bound
#print axioms ACGFiniteDirectIndexCost.ListIndex.mapIndicesTimed_value
#print axioms ACGFiniteDirectIndexCost.ListIndex.mapIndicesTimed_bound
#print axioms ACGFiniteDirectIndexCost.ListIndex.indexRowsTimed_value
#print axioms ACGFiniteDirectIndexCost.ListIndex.indexRowsTimed_bound
#print axioms ACGFiniteDirectIndexCost.reindex_row_value
#print axioms ACGFiniteDirectIndexCost.reindex_row_indices_valid
#print axioms ACGFiniteDirectIndexCost.structuralRows_mass
#print axioms ACGFiniteDirectIndexCost.reindex_all_value
#print axioms ACGFiniteDirectIndexCost.reindex_all_bound
#print axioms ACGFiniteDirectIndexCost.initial_lookup_value
#print axioms ACGFiniteDirectIndexCost.initial_lookup_bound

/-! ### ACGFiniteDirectRowCost -/

#print axioms ACGFiniteDirectRowCost.filterSinkTimed_value
#print axioms ACGFiniteDirectRowCost.filterSinkTimed_bound
#print axioms ACGFiniteDirectRowCost.responseSinkTimed_value
#print axioms ACGFiniteDirectRowCost.responseSinkTimed_bound
#print axioms ACGFiniteDirectRowCost.rawJobTimed_value
#print axioms ACGFiniteDirectRowCost.rawJobValue_length_le
#print axioms ACGFiniteDirectRowCost.rawJobTimed_bound
#print axioms ACGFiniteDirectRowCost.runJobTimed_value
#print axioms ACGFiniteDirectRowCost.runJobTimed_bound
#print axioms ACGFiniteDirectRowCost.rawJobValue_jobOf
#print axioms ACGFiniteDirectRowCost.runJobTimed_jobOf
#print axioms ACGFiniteDirectRowCost.runJobTimed_mem_iff
#print axioms ACGFiniteDirectRowCost.runJobTimed_nodup

/-! ### ACGFiniteDirectSolver -/

#print axioms ACGFiniteDirectSolver.directArena_eq
#print axioms ACGFiniteDirectSolver.direct_solveMask_bit_eq
#print axioms ACGFiniteDirectSolver.directSuccRow_length_eq
#print axioms ACGFiniteDirectSolver.direct_edgeCount_eq
#print axioms ACGFiniteDirectSolver.direct_atl_solveMask_iff_models
#print axioms ACGFiniteDirectSolver.direct_atl_timed_certificate

/-! ### ACGFiniteDirectSuccessors -/

#print axioms ACGFiniteDirectSuccessors.mem_successorList_iff
#print axioms ACGFiniteDirectSuccessors.successorList_closed
#print axioms ACGFiniteDirectSuccessors.mem_supportAtomList_iff
#print axioms ACGFiniteDirectSuccessors.mem_responseStateList_iff
#print axioms ACGFiniteDirectSuccessors.mem_diamondResponseStateList_iff

/-! ### ACGFiniteEdgeFamilies -/

#print axioms ACGFiniteEdgeFamilies.raw_outMass_structural_bound
#print axioms ACGFiniteEdgeFamilies.one_le_coalitionCount
#print axioms ACGFiniteEdgeFamilies.raw_outMass_le_nineteen
#print axioms ACGFiniteEdgeFamilies.edgeCount_le_nineteen
#print axioms ACGFiniteEdgeFamilies.stateVertexList_outMass_le
#print axioms ACGFiniteEdgeFamilies.supportVertexList_outMass_le
#print axioms ACGFiniteEdgeFamilies.sink_outMass
#print axioms ACGFiniteEdgeFamilies.raw_outMass_decompose

/-! ### ACGFiniteEdgeLocal -/

#print axioms ACGFiniteEdgeLocal.outDegree_atom_le_joint_succ
#print axioms ACGFiniteEdgeLocal.outDegree_state_le_three
#print axioms ACGFiniteEdgeLocal.outDegree_support_le
#print axioms ACGFiniteEdgeLocal.outDegree_compiled_support_le_three
#print axioms ACGFiniteEdgeLocal.outDegree_silent
#print axioms ACGFiniteEdgeLocal.outDegree_box_le
#print axioms ACGFiniteEdgeLocal.outDegree_diamond_le
#print axioms ACGFiniteEdgeLocal.outDegree_boxChoice_le
#print axioms ACGFiniteEdgeLocal.outDegree_diaChoice_le
#print axioms ACGFiniteEdgeLocal.outDegree_top
#print axioms ACGFiniteEdgeLocal.outDegree_bot
#print axioms ACGFiniteEdgeLocal.vertexAt_injective
#print axioms ACGFiniteEdgeLocal.succRow_length_le_outDegree
#print axioms ACGFiniteEdgeLocal.responseStates_card_le
#print axioms ACGFiniteEdgeLocal.diamondResponseStates_card_le

/-! ### ACGFiniteEdgeSize -/

#print axioms ACGFiniteEdgeSize.rowEntries_le_outMass_indices
#print axioms ACGFiniteEdgeSize.edgeCount_le_vertexList_outMass
#print axioms ACGFiniteEdgeSize.vertexList_outMass_le_raw
#print axioms ACGFiniteEdgeSize.edgeCount_le_raw_outMass

/-! ### ACGFiniteEnumeration -/

#print axioms ACGFiniteEnumeration.mem_minimalSupportList_iff
#print axioms ACGFiniteEnumeration.mem_programStateList
#print axioms ACGFiniteEnumeration.mem_programSupportList_iff
#print axioms ACGFiniteEnumeration.mem_atomCodeList
#print axioms ACGFiniteEnumeration.vertexList_nodup
#print axioms ACGFiniteEnumeration.successors_mem_vertexList

/-! ### ACGFiniteEnumerationSize -/

#print axioms ACGFiniteEnumerationSize.programStateList_length
#print axioms ACGFiniteEnumerationSize.programSupportList_length_le_two
#print axioms ACGFiniteEnumerationSize.coalitionCode_card
#print axioms ACGFiniteEnumerationSize.listing_coalitions_length
#print axioms ACGFiniteEnumerationSize.atomCodeList_length
#print axioms ACGFiniteEnumerationSize.atomCodeList_length_agents

/-! ### ACGFiniteExplicitDecisionBound -/

#print axioms ACGFiniteExplicitDecisionBound.vertexBudget_eq_polynomial
#print axioms ACGFiniteExplicitDecisionBound.vertexPolynomial_mono_r
#print axioms ACGFiniteExplicitDecisionBound.localWidth_mono_r
#print axioms ACGFiniteExplicitDecisionBound.programPolynomial_mono
#print axioms ACGFiniteExplicitDecisionBound.inputPolynomial_expanded
#print axioms ACGFiniteExplicitDecisionBound.programDecisionBudget_le_polynomial
#print axioms ACGFiniteExplicitDecisionBound.compiled_arena_bounds
#print axioms ACGFiniteExplicitDecisionBound.inputDecisionBudget_le_polynomial
#print axioms ACGFiniteExplicitDecisionBound.decideInputTimed_polynomial_bound
#print axioms ACGFiniteExplicitDecisionBound.listing_states_card

/-! ### ACGFiniteGlobalCostPrimitives -/

#print axioms ACGFiniteGlobalCostPrimitives.flatMapTimed_length_le
#print axioms ACGFiniteGlobalCostPrimitives.flatMapTimed_bounds
#print axioms ACGFiniteGlobalCostPrimitives.gridTimed_value
#print axioms ACGFiniteGlobalCostPrimitives.gridTimed_bounds
#print axioms ACGFiniteGlobalCostPrimitives.flattenTimed_value
#print axioms ACGFiniteGlobalCostPrimitives.flattenTimed_cost
#print axioms ACGFiniteGlobalCostPrimitives.listing_moves_le_volume

/-! ### ACGFiniteGlobalEnumeration -/

#print axioms ACGFiniteGlobalEnumeration.supportLeafTimed_value
#print axioms ACGFiniteGlobalEnumeration.rawFamiliesTimed_value
#print axioms ACGFiniteGlobalEnumeration.atomsFromStatesTimed_value
#print axioms ACGFiniteGlobalEnumeration.prepareVerticesTimed_atoms
#print axioms ACGFiniteGlobalEnumeration.prepareVerticesTimed_vertices
#print axioms ACGFiniteGlobalEnumeration.prepareVerticesTimed_nodup

/-! ### ACGFiniteGlobalEnumerationCost -/

#print axioms ACGFiniteGlobalEnumerationCost.supportLeafTimed_bounds
#print axioms ACGFiniteGlobalEnumerationCost.supportStateTimed_bounds
#print axioms ACGFiniteGlobalEnumerationCost.supportFamilyTimed_bounds
#print axioms ACGFiniteGlobalEnumerationCost.choiceLeafTimed_bounds
#print axioms ACGFiniteGlobalEnumerationCost.choiceProgramTimed_bounds
#print axioms ACGFiniteGlobalEnumerationCost.choiceStateTimed_bounds
#print axioms ACGFiniteGlobalEnumerationCost.choiceFamilyTimed_bounds
#print axioms ACGFiniteGlobalEnumerationCost.rawFamiliesTimed_bounds
#print axioms ACGFiniteGlobalEnumerationCost.atomsFromStatesTimed_bound
#print axioms ACGFiniteGlobalEnumerationCost.prepareVerticesTimed_bound

/-! ### ACGFiniteGlobalRowsCost -/

#print axioms ACGFiniteGlobalRowsCost.prepareJobTimed_value
#print axioms ACGFiniteGlobalRowsCost.prepareJobTimed_bound
#print axioms ACGFiniteGlobalRowsCost.prepareJobsTimed_value
#print axioms ACGFiniteGlobalRowsCost.prepareJobsTimed_bound
#print axioms ACGFiniteGlobalRowsCost.canonical_jobs_eq_native
#print axioms ACGFiniteGlobalRowsCost.prepareIndexedRowsTimed_vertices
#print axioms ACGFiniteGlobalRowsCost.prepareIndexedRowsTimed_rows
#print axioms ACGFiniteGlobalRowsCost.prepareIndexedRowsTimed_bound
#print axioms ACGFiniteGlobalRowsCost.prepareIndexedRowsTimed_valid
#print axioms ACGFiniteGlobalRowsCost.global_rows_certificate

/-! ### ACGFiniteGlobalRowsRegression -/

#print axioms ACGFiniteGlobalRowsRegression.concrete_certificate

/-! ### ACGFiniteInitialIndex -/

#print axioms ACGFiniteInitialIndex.initialVertex_mem
#print axioms ACGFiniteInitialIndex.vertexAt_initialIndex
#print axioms ACGFiniteInitialIndex.solveMask_initialIndex_iff_accepts
#print axioms ACGFiniteInitialIndex.atl_solveMask_iff_models

/-! ### ACGFiniteInputDecision -/

#print axioms ACGFiniteInputDecision.compileInputProgramTimed_value
#print axioms ACGFiniteInputDecision.compileInputProgramTimed_bound
#print axioms ACGFiniteInputDecision.compileInputProgramTimed_linear
#print axioms ACGFiniteInputDecision.decideInputTimed_value
#print axioms ACGFiniteInputDecision.decideInputTimed_bound
#print axioms ACGFiniteInputDecision.decideInputTimed_iff_models
#print axioms ACGFiniteInputDecision.atl_decision_certificate

/-! ### ACGFiniteInputDecisionRegression -/

#print axioms ACGFiniteInputDecisionRegression.literal_true
#print axioms ACGFiniteInputDecisionRegression.literal_false
#print axioms ACGFiniteInputDecisionRegression.next_initial_index
#print axioms ACGFiniteInputDecisionRegression.concrete_full_bound

/-! ### ACGFiniteInputSolverCost -/

#print axioms ACGFiniteInputSolverCost.compiled_programStateCount_le_four
#print axioms ACGFiniteInputSolverCost.arenaVolume_compileInput_le
#print axioms ACGFiniteInputSolverCost.solveMaskTimed_input_bound

/-! ### ACGFiniteListCost -/

#print axioms ACGFiniteListCost.traverseTimed_value
#print axioms ACGFiniteListCost.traverseTimed_cost
#print axioms ACGFiniteListCost.traverseTimed_bound
#print axioms ACGFiniteListCost.mapTimed_value
#print axioms ACGFiniteListCost.mapTimed_cost
#print axioms ACGFiniteListCost.filterTimed_value
#print axioms ACGFiniteListCost.filterTimed_cost
#print axioms ACGFiniteListCost.appendTimed_value
#print axioms ACGFiniteListCost.appendTimed_cost
#print axioms ACGFiniteListCost.mapSinkTimed_value
#print axioms ACGFiniteListCost.mapSinkTimed_cost
#print axioms ACGFiniteListCost.containsTimed_value
#print axioms ACGFiniteListCost.containsTimed_bound
#print axioms ACGFiniteListCost.dedupTimed_value
#print axioms ACGFiniteListCost.dedupBudget_mono
#print axioms ACGFiniteListCost.dedupTimed_bound
#print axioms ACGFiniteListCost.mapDedupTimed_value
#print axioms ACGFiniteListCost.mapDedupTimed_bound

/-! ### ACGFiniteLocalRowPreparationCost -/

#print axioms ACGFiniteLocalRowPreparationCost.stateRowTimed_value
#print axioms ACGFiniteLocalRowPreparationCost.stateRowTimed_bound
#print axioms ACGFiniteLocalRowPreparationCost.supportRowTimed_value
#print axioms ACGFiniteLocalRowPreparationCost.supportRowTimed_bound

/-! ### ACGFiniteMetadataPacking -/

#print axioms ACGFiniteMetadataPacking.buchiBitTimed_value
#print axioms ACGFiniteMetadataPacking.buchiBitTimed_bound
#print axioms ACGFiniteMetadataPacking.buchiListTimed_value
#print axioms ACGFiniteMetadataPacking.buchiListTimed_bound
#print axioms ACGFiniteMetadataPacking.packVectorsTimed_owner
#print axioms ACGFiniteMetadataPacking.packVectorsTimed_buchi
#print axioms ACGFiniteMetadataPacking.packVectorsTimed_succ
#print axioms ACGFiniteMetadataPacking.packVectorsTimed_succ_values
#print axioms ACGFiniteMetadataPacking.packVectorsTimed_bound
#print axioms ACGFiniteMetadataPacking.packVectorsTimed_succ_roundtrip

/-! ### ACGFiniteMoveVolume -/

#print axioms ACGFiniteMoveVolume.restrict_merge_left
#print axioms ACGFiniteMoveVolume.restrict_merge_right
#print axioms ACGFiniteMoveVolume.merge_restrict
#print axioms ACGFiniteMoveVolume.coalition_complement_card_mul_eq_joint
#print axioms ACGFiniteMoveVolume.coalition_card_le_joint
#print axioms ACGFiniteMoveVolume.one_le_jointMoveCount
#print axioms ACGFiniteMoveVolume.listing_moves_length
#print axioms ACGFiniteMoveVolume.listing_moves_pair_eq_joint
#print axioms ACGFiniteMoveVolume.states_length_le_moveVolume

/-! ### ACGFiniteMoves -/

#print axioms ACGFiniteMoves.decode_encode_local
#print axioms ACGFiniteMoves.encode_decode_local
#print axioms ACGFiniteMoves.decode_encode_coalition
#print axioms ACGFiniteMoves.encode_decode_coalition
#print axioms ACGFiniteMoves.decode_encode_complement
#print axioms ACGFiniteMoves.encode_decode_complement
#print axioms ACGFiniteMoves.coalitionMoves_semantic_exact
#print axioms ACGFiniteMoves.complementMoves_semantic_exact
#print axioms ACGFiniteMoves.combineCodes_eq_combineMoves
#print axioms ACGFiniteMoves.mem_responseStates_iff
#print axioms ACGFiniteMoves.mem_diamondResponseStates_iff

/-! ### ACGFinitePackedArena -/

#print axioms ACGFinitePackedArena.canonicalRows_length
#print axioms ACGFinitePackedArena.canonicalRows_valid
#print axioms ACGFinitePackedArena.canonicalRows_nodup
#print axioms ACGFinitePackedArena.canonicalRows_nonempty
#print axioms ACGFinitePackedArena.canonicalRows_mass
#print axioms ACGFinitePackedArena.packSizedTimed_value
#print axioms ACGFinitePackedArena.packSizedTimed_bound
#print axioms ACGFinitePackedArena.packKnownTimed_value
#print axioms ACGFinitePackedArena.packKnownTimed_bound
#print axioms ACGFinitePackedArena.prepareArenaTimed_value
#print axioms ACGFinitePackedArena.prepareArenaTimed_bound
#print axioms ACGFinitePackedArena.packed_arena_certificate

/-! ### ACGFinitePackedArenaRegression -/

#print axioms ACGFinitePackedArenaRegression.packed_true_decision
#print axioms ACGFinitePackedArenaRegression.packed_false_decision
#print axioms ACGFinitePackedArenaRegression.concrete_packing_bound

/-! ### ACGFinitePipeline -/

#print axioms ACGFinitePipeline.solveMask_initial_state_iff_accepts
#print axioms ACGFinitePipeline.atl_solveMask_initial_iff_models
#print axioms ACGFinitePipeline.atl_initial_index_exists

/-! ### ACGFinitePreparationPrimitives -/

#print axioms ACGFinitePreparationPrimitives.flatMapTimed_value
#print axioms ACGFinitePreparationPrimitives.flatMapTimed_bound
#print axioms ACGFinitePreparationPrimitives.filterWithTimed_value
#print axioms ACGFinitePreparationPrimitives.filterWithTimed_bound
#print axioms ACGFinitePreparationPrimitives.allTimed_value
#print axioms ACGFinitePreparationPrimitives.allTimed_cost
#print axioms ACGFinitePreparationPrimitives.rangeAccTimed_value
#print axioms ACGFinitePreparationPrimitives.rangeAccTimed_cost
#print axioms ACGFinitePreparationPrimitives.finRangeTimed_value
#print axioms ACGFinitePreparationPrimitives.finRangeTimed_cost

/-! ### ACGFinitePreparedRowsCost -/

#print axioms ACGFinitePreparedRowsCost.runJobsTimed_bound
#print axioms ACGFinitePreparedRowsCost.runJobs_rowJobs_value
#print axioms ACGFinitePreparedRowsCost.rowsThenIndex_value
#print axioms ACGFinitePreparedRowsCost.rowsThenIndex_valid
#print axioms ACGFinitePreparedRowsCost.rowsThenIndex_all_bound
#print axioms ACGFinitePreparedRowsCost.prepared_rows_certificate

/-! ### ACGFiniteProgramDecision -/

#print axioms ACGFiniteProgramDecision.attachInitial_eq
#print axioms ACGFiniteProgramDecision.pointKnownTimed_value
#print axioms ACGFiniteProgramDecision.pointKnownTimed_bound
#print axioms ACGFiniteProgramDecision.preparePointedTimed_value
#print axioms ACGFiniteProgramDecision.preparePointedTimed_bound
#print axioms ACGFiniteProgramDecision.runProgramTimed_value
#print axioms ACGFiniteProgramDecision.solveInitialTimed_canonical_bound
#print axioms ACGFiniteProgramDecision.runProgramTimed_bound
#print axioms ACGFiniteProgramDecision.runProgramTimed_iff_accepts
#print axioms ACGFiniteProgramDecision.atl_program_decision_certificate

/-! ### ACGFiniteProgramSupportCost -/

#print axioms ACGFiniteProgramSupportCost.lookupTimed_value
#print axioms ACGFiniteProgramSupportCost.lookupTimed_bound
#print axioms ACGFiniteProgramSupportCost.programNodeTimed_value
#print axioms ACGFiniteProgramSupportCost.programNodeTimed_bound
#print axioms ACGFiniteProgramSupportCost.programSchemaTimed_value
#print axioms ACGFiniteProgramSupportCost.programSchemaTimed_bound
#print axioms ACGFiniteProgramSupportCost.evaluateTimed_value
#print axioms ACGFiniteProgramSupportCost.evaluateTimed_bound
#print axioms ACGFiniteProgramSupportCost.candidateBudget_emit_le
#print axioms ACGFiniteProgramSupportCost.pruneBudget_mono
#print axioms ACGFiniteProgramSupportCost.supportBudget_emit_le
#print axioms ACGFiniteProgramSupportCost.programSupportTimed_value
#print axioms ACGFiniteProgramSupportCost.programSupportTimed_bound

/-! ### ACGFiniteRejectTransport -/

#print axioms ACGFiniteRejectTransport.related_accept_implies_finite_accept
#print axioms ACGFiniteRejectTransport.related_reject_implies_finite_reject
#print axioms ACGFiniteRejectTransport.related_semantic_buchi_implies_finite
#print axioms ACGFiniteRejectTransport.support_successor_sound_under_model
#print axioms ACGFiniteRejectTransport.indexed_support_move_sound_under_model
#print axioms ACGFiniteRejectTransport.related_accept_successor_exists

/-! ### ACGFiniteRejectWinning -/

#print axioms ACGFiniteRejectWinning.related_finite_accept_implies_semantic_accept
#print axioms ACGFiniteRejectWinning.acceptFollow_spec
#print axioms ACGFiniteRejectWinning.related_reject_move_sound
#print axioms ACGFiniteRejectWinning.rejChoose_legal
#print axioms ACGFiniteRejectWinning.finite_reject_implies_semantic_history
#print axioms ACGFiniteRejectWinning.finite_reject_implies_not_semantic_accept

/-! ### ACGFiniteRowBudgetEnvelope -/

#print axioms ACGFiniteRowBudgetEnvelope.rowEnvelope_polynomial
#print axioms ACGFiniteRowBudgetEnvelope.mapDedupBudget_mono
#print axioms ACGFiniteRowBudgetEnvelope.rowEnvelope_mono
#print axioms ACGFiniteRowBudgetEnvelope.rawBudget_le_envelope
#print axioms ACGFiniteRowBudgetEnvelope.jobBudget_le_envelope
#print axioms ACGFiniteRowBudgetEnvelope.canonical_rawSize_bound
#print axioms ACGFiniteRowBudgetEnvelope.canonical_jobBudget_bound
#print axioms ACGFiniteRowBudgetEnvelope.canonical_jobsBudget_bound

/-! ### ACGFiniteSolverCorrectness -/

#print axioms ACGFiniteSolverCorrectness.solveMask_true_iff_semantic_accept

/-! ### ACGFiniteSolverPipelineCost -/

#print axioms ACGFiniteSolverPipelineCost.arenaSize_pos
#print axioms ACGFiniteSolverPipelineCost.solveMaskTimed_arena_bound
#print axioms ACGFiniteSolverPipelineCost.arenaVolume_agents

/-! ### ACGFiniteStatePruning -/

#print axioms ACGFiniteStatePruning.satisfying_model_has_executable_support

/-! ### ACGFiniteStrategyTransport -/

#print axioms ACGFiniteStrategyTransport.exists_index_of_mem
#print axioms ACGFiniteStrategyTransport.state_index_exists
#print axioms ACGFiniteStrategyTransport.support_index_exists
#print axioms ACGFiniteStrategyTransport.indexed_buchi_semantic_iff
#print axioms ACGFiniteStrategyTransport.indexed_successor_complete_nonstate
#print axioms ACGFiniteStrategyTransport.indexed_reject_not_state
#print axioms ACGFiniteStrategyTransport.indexed_reject_successor_complete
#print axioms ACGFiniteStrategyTransport.indexed_accept_move_sound
#print axioms ACGFiniteStrategyTransport.satisfying_model_has_support_index

/-! ### ACGFiniteSupportPreparationCost -/

#print axioms ACGFiniteSupportPreparationCost.candidateTimed_value
#print axioms ACGFiniteSupportPreparationCost.candidateTimed_bound
#print axioms ACGFiniteSupportPreparationCost.pruneOrderedTimed_value
#print axioms ACGFiniteSupportPreparationCost.pruneOrderedTimed_bound
#print axioms ACGFiniteSupportPreparationCost.minimalSupportTimed_value
#print axioms ACGFiniteSupportPreparationCost.minimalSupportTimed_bound
#print axioms ACGFiniteSupportPreparationCost.minimalSupportTimed_mem_iff

/-! ### ACGFiniteUsedAtoms -/

#print axioms ACGFiniteUsedAtoms.schemaAtomList_length_le_schemaSize
#print axioms ACGFiniteUsedAtoms.mem_schemaAtomList_iff_atoms
#print axioms ACGFiniteUsedAtoms.support_atom_mem_schema
#print axioms ACGFiniteUsedAtoms.programState_usedAtoms_le_five
#print axioms ACGFiniteUsedAtoms.support_atom_mem_programUsedAtomList

/-! ### ACGFiniteVectorPackingCost -/

#print axioms ACGFiniteVectorPackingCost.arrayAccTimed_value
#print axioms ACGFiniteVectorPackingCost.arrayAccTimed_cost
#print axioms ACGFiniteVectorPackingCost.vectorTimed_value
#print axioms ACGFiniteVectorPackingCost.vectorTimed_cost
#print axioms ACGFiniteVectorPackingCost.lengthTimed_value
#print axioms ACGFiniteVectorPackingCost.lengthTimed_cost
#print axioms ACGFiniteVectorPackingCost.finRowTimed_value
#print axioms ACGFiniteVectorPackingCost.finRowTimed_length
#print axioms ACGFiniteVectorPackingCost.finRowTimed_cost
#print axioms ACGFiniteVectorPackingCost.finList_eq_of_vals
#print axioms ACGFiniteVectorPackingCost.finRowTimed_roundtrip
#print axioms ACGFiniteVectorPackingCost.finRowsTimed_value
#print axioms ACGFiniteVectorPackingCost.finRowsTimed_length
#print axioms ACGFiniteVectorPackingCost.finRowsTimed_cost
#print axioms ACGFiniteVectorPackingCost.finRowsTimed_roundtrip

/-! ### ACGFiniteVertexSize -/

#print axioms ACGFiniteVertexSize.vertexList_length_le_eight
#print axioms ACGFiniteVertexSize.vertexList_length_le_agents
#print axioms ACGFiniteVertexSize.stateVertexList_length_le
#print axioms ACGFiniteVertexSize.supportVertexList_length_le
#print axioms ACGFiniteVertexSize.atomVertexList_length_le
#print axioms ACGFiniteVertexSize.boxVertexList_length_le
#print axioms ACGFiniteVertexSize.diaVertexList_length_le
#print axioms ACGFiniteVertexSize.rawVertexList_length_le
#print axioms ACGFiniteVertexSize.vertexList_length_le
#print axioms ACGFiniteVertexSize.vertexList_length_le_moveVolume

/-! ### ACGMinimalSupports -/

#print axioms ACGMinimalSupports.candidateList_spec
#print axioms ACGMinimalSupports.candidateList_complete
#print axioms ACGMinimalSupports.prune_covers
#print axioms ACGMinimalSupports.mem_minimalSupports_iff
#print axioms ACGMinimalSupports.minimalSupports_exact
#print axioms ACGMinimalSupports.eval_iff_minimalSupport
#print axioms ACGMinimalSupports.minimalSupports_antichain
#print axioms ACGMinimalSupports.empty_mem_iff
#print axioms ACGMinimalSupports.minimalSupports_nonempty_iff
#print axioms ACGMinimalSupports.eq_singleton_empty_of_empty_mem
#print axioms ACGMinimalSupports.candidateList_length
#print axioms ACGMinimalSupports.minimalSupports_card_le
#print axioms ACGMinimalSupports.minimalSupports_support_card_le
#print axioms ACGMinimalSupports.minimalSupport_image

/-! ### ATL -/

#print axioms out_paths_nonempty
#print axioms out_paths_prepend_iff
#print axioms out_paths_tail
#print axioms out_paths_extend_first
#print axioms models_ax_iff_strategy
#print axioms history_not_empty
#print axioms pathHistory_getLast
#print axioms out_paths_isSuccessor
#print axioms enforce_implies_cannot_avoid
#print axioms models_dual_ax_iff_counterMove

/-! ### ATLCompilation -/

#print axioms ATLCompilation.negate_correct
#print axioms ATLCompilation.negate_involutive
#print axioms ATLCompilation.normalize_size_le
#print axioms ATLCompilation.input_candidates_bound
#print axioms ATLCompilation.candidates_trans
#print axioms ATLCompilation.delta_targets_closed
#print axioms ATLCompilation.finite_initial_label
#print axioms ATLCompilation.finite_delta_labels
#print axioms ATLCompilation.compile_linear_states
#print axioms ATLCompilation.covered_model_iff
#print axioms ATLCompilation.local_next_positive
#print axioms ATLCompilation.local_next_negative
#print axioms ATLCompilation.finite_local_step
#print axioms ATLCompilation.finite_base_acceptance
#print axioms ATLCompilation.compile_correct_of_base
#print axioms ATLCompilation.compile_top_correct
#print axioms ATLCompilation.compile_bot_correct
#print axioms ATLCompilation.compile_prop_correct
#print axioms ATLCompilation.compile_neg_prop_correct
#print axioms ATLCompilation.finite_conj_acceptance
#print axioms ATLCompilation.finite_disj_acceptance
#print axioms ATLCompilation.finite_next_root_iff
#print axioms ATLCompilation.finite_next_correct_step
#print axioms ATLCompilation.finite_next_base_correct
#print axioms ATLCompilation.compile_ax_prop_correct
#print axioms ATLCompilation.compile_neg_ax_prop_correct
#print axioms ATLCompilation.negate_nodeCount
#print axioms ATLCompilation.nextFragment_targets_decrease
#print axioms ATLCompilation.finite_nextFragment_correct
#print axioms ATLCompilation.normalize_nextOnly
#print axioms ATLCompilation.compile_nextOnly_correct
#print axioms ATLCompilation.pathUntil_prepend_iff
#print axioms ATLCompilation.globally_strategy_after
#print axioms ATLCompilation.until_strategy_after
#print axioms ATLCompilation.globally_positive_step
#print axioms ATLCompilation.until_positive_step
#print axioms ATLCompilation.globally_positive_to_local
#print axioms ATLCompilation.until_positive_to_local
#print axioms ATLCompilation.accepting_branch_until_progress
#print axioms ATLCompilation.accepting_branch_neg_globally_progress
#print axioms ATLCompilation.spliceStrategy_initial
#print axioms ATLCompilation.out_paths_splice_tail
#print axioms ATLCompilation.globally_positive_unfold
#print axioms ATLCompilation.until_positive_unfold
#print axioms ATLCompilation.local_globally_positive
#print axioms ATLCompilation.local_until_positive
#print axioms ATLCompilation.local_globally_negative
#print axioms ATLCompilation.local_until_negative
#print axioms ATLCompilation.local_step_correct
#print axioms ATLCompilation.finite_local_step_correct
#print axioms ATLCompilation.inaccessible_has_predecessor
#print axioms ATLCompilation.buchi_rejecting_root_accessible
#print axioms ATLCompilation.accepting_run_rejecting_accessible
#print axioms ATLCompilation.until_child_is_rejecting
#print axioms ATLCompilation.neg_globally_child_is_rejecting
#print axioms ATLCompilation.accepting_run_rejecting_induction
#print axioms ATLCompilation.run_nodes_prefix
#print axioms ATLCompilation.run_node_accepts
#print axioms ATLCompilation.finite_until_sound
#print axioms ATLCompilation.finite_until_nextFragment_sound
#print axioms ATLCompilation.compile_until_nextOnly_sound
#print axioms ATLCompilation.finite_until_root_iff
#print axioms ATLCompilation.finite_until_complete_of_progress
#print axioms ATLCompilation.until_holds_of_progress
#print axioms ATLCompilation.finite_until_nextFragment_complete_of_progress
#print axioms ATLCompilation.residual_strategies_out
#print axioms ATLCompilation.until_positions_progress
#print axioms ATLCompilation.until_position_accessible
#print axioms ATLCompilation.finite_until_complete
#print axioms ATLCompilation.finite_until_nextFragment_correct
#print axioms ATLCompilation.compile_until_nextOnly_correct
#print axioms ATLCompilation.preservingStrategy_step
#print axioms ATLCompilation.preservingStrategy_invariant
#print axioms ATLCompilation.globally_of_invariant
#print axioms ATLCompilation.finite_globally_acceptance_step
#print axioms ATLCompilation.finite_globally_sound
#print axioms ATLCompilation.finite_globally_nextFragment_sound
#print axioms ATLCompilation.compile_globally_nextOnly_sound
#print axioms ATLCompilation.PersistentRun.nodes_parent
#print axioms ATLCompilation.PersistentRun.nodes_sibling
#print axioms ATLCompilation.PersistentRun.buchi
#print axioms ATLCompilation.PersistentRun.valid
#print axioms ATLCompilation.finite_globally_complete
#print axioms ATLCompilation.finite_globally_nextFragment_correct
#print axioms ATLCompilation.compile_globally_nextOnly_correct
#print axioms ATLCompilation.finite_neg_globally_sound
#print axioms ATLCompilation.finite_neg_globally_nextFragment_sound
#print axioms ATLCompilation.compile_neg_globally_nextOnly_sound
#print axioms ATLCompilation.finite_globally_polarities_disjoint
#print axioms ATLCompilation.finite_neg_globally_root_iff
#print axioms ATLCompilation.finite_neg_globally_complete
#print axioms ATLCompilation.finite_neg_globally_nextFragment_correct
#print axioms ATLCompilation.compile_neg_globally_nextOnly_correct
#print axioms ATLCompilation.finite_globally_acceptance_complement
#print axioms ATLCompilation.finite_neg_until_acceptance_step
#print axioms ATLCompilation.finite_neg_until_sound
#print axioms ATLCompilation.finite_neg_until_nextFragment_sound
#print axioms ATLCompilation.compile_neg_until_nextOnly_sound
#print axioms ATLCompilation.finite_until_polarities_disjoint
#print axioms ATLCompilation.PersistentExit.nodes_parent
#print axioms ATLCompilation.PersistentExit.nodes_sibling
#print axioms ATLCompilation.PersistentExit.tree_stop
#print axioms ATLCompilation.PersistentExit.buchi
#print axioms ATLCompilation.PersistentExit.valid
#print axioms ATLCompilation.finite_neg_until_halt
#print axioms ATLCompilation.finite_neg_until_complete
#print axioms ATLCompilation.finite_neg_until_nextFragment_correct
#print axioms ATLCompilation.compile_neg_until_nextOnly_correct
#print axioms ATLCompilation.nonTemporalRoot_targets_decrease
#print axioms ATLCompilation.finite_nonTemporalRoot_iff
#print axioms ATLCompilation.finite_nonTemporal_correct_of_smaller
#print axioms ATLCompilation.compile_history_complete
#print axioms ATLCompilation.compile_history_correct
#print axioms ATLCompilation.compile_positional_sound
#print axioms ATLCompilation.compile_positional_sound_initial
#print axioms ATLCompilation.compile_positional_correct
#print axioms ATLCompilation.candidates_closed
#print axioms ATLCompilation.candidates_subset_of_closed
#print axioms ATLCompilation.declarativeClosure_iff_candidates
#print axioms ATLCompilation.formulaProjection_surjective
#print axioms ATLCompilation.formulaState_finite
#print axioms ATLCompilation.formulaProjection_stateIndex
#print axioms ATLCompilation.formulaAutomaton_initial
#print axioms ATLCompilation.formulaAutomaton_transition
#print axioms ATLCompilation.formulaAutomaton_buchi
#print axioms ATLCompilation.relabelRun_valid
#print axioms ATLCompilation.relabelRun_accepting
#print axioms ATLCompilation.accepts_map
#print axioms ATLCompilation.indexed_run_implies_formula_run
#print axioms ATLCompilation.formulaProjection_embedding
#print axioms ATLCompilation.formulaEmbedding_initial
#print axioms ATLCompilation.formulaEmbedding_transition
#print axioms ATLCompilation.formulaEmbedding_buchi
#print axioms ATLCompilation.formula_run_implies_indexed_run
#print axioms ATLCompilation.formula_indexed_run_iff
#print axioms ATLCompilation.formulaAutomaton_correct

/-! ### ATLExecutable -/

#print axioms ATLExecutable.emit_size_le
#print axioms ATLExecutable.emit_correct
#print axioms ATLExecutable.acceptingBit_correct
#print axioms ATLExecutable.negRef_involutive
#print axioms ATLExecutable.dualNode_meaning
#print axioms ATLExecutable.dualNode_refsBelow
#print axioms ATLExecutable.build_root_in_bounds
#print axioms ATLExecutable.build_all_refs_in_bounds
#print axioms ATLExecutable.build_counter_exact
#print axioms ATLExecutable.build_count
#print axioms ATLExecutable.build_linear_states
#print axioms ATLExecutable.signedLabel_negRef
#print axioms ATLExecutable.pushNode_label_old
#print axioms ATLExecutable.pushNode_label_root
#print axioms ATLExecutable.pushNode_label_dual
#print axioms ATLExecutable.pushNode_emit_correct
#print axioms ATLExecutable.pushNode_accepting_correct
#print axioms ATLExecutable.build_root_polarity
#print axioms ATLExecutable.addAuxiliary_label_old
#print axioms ATLExecutable.addAuxiliary_label_root
#print axioms ATLExecutable.build_label_old
#print axioms ATLExecutable.build_label_root
#print axioms ATLExecutable.build_label_neg_root
#print axioms ATLExecutable.build_wellFormed
#print axioms ATLExecutable.lookupRow_bound
#print axioms ATLExecutable.lookupRow_refsBelow
#print axioms ATLExecutable.lookupRow_meaning
#print axioms ATLExecutable.store_lookup_meaning
#print axioms ATLExecutable.store_emit_correct
#print axioms ATLExecutable.store_accepting_correct
#print axioms ATLExecutable.build_empty_wellFormed
#print axioms ATLExecutable.lookupRow_exists
#print axioms ATLExecutable.baseNode_lookup
#print axioms ATLExecutable.emit_below
#print axioms ATLExecutable.programNode_below
#print axioms ATLExecutable.programSchema_below
#print axioms ATLExecutable.programSchema_correct
#print axioms ATLExecutable.programAccepting_correct
#print axioms ATLExecutable.compileProgram_initial
#print axioms ATLExecutable.programSchema_size
#print axioms ATLExecutable.resolveRef_correct
#print axioms ATLExecutable.evalWith_map
#print axioms ATLExecutable.evalWith_agrees_below
#print axioms ATLExecutable.programACG_transition
#print axioms ATLExecutable.programACG_buchi
#print axioms ATLExecutable.programACG_initial
#print axioms ATLExecutable.programACG_finite
#print axioms ATLExecutable.program_run_projects
#print axioms ATLExecutable.compiled_run_projects
#print axioms ATLExecutable.program_run_witness_projects
#print axioms ATLExecutable.build_labelsIn
#print axioms ATLExecutable.compiled_label_in_closure
#print axioms ATLExecutable.compiledProjection_transition
#print axioms ATLExecutable.compiled_run_to_closure
#print axioms ATLExecutable.compiled_run_sound
#print axioms ATLExecutable.OccurrenceLift.family_exists
#print axioms ATLExecutable.OccurrenceLift.accepts_lift
#print axioms ATLExecutable.closure_run_to_compiled
#print axioms ATLExecutable.compiled_closure_run_iff
#print axioms ATLExecutable.normalizeInput_meaning
#print axioms ATLExecutable.normalizeInput_size
#print axioms ATLExecutable.input_run_correct
#print axioms ATLExecutable.compileInput_linear_states
#print axioms ATLExecutable.flipCoal_correct
#print axioms ATLExecutable.coalitionCode_finite
#print axioms ATLExecutable.encodeInput_meaning
#print axioms ATLExecutable.encodeCoal_correct
#print axioms ATLExecutable.boolean_input_accepts_iff
#print axioms ATLExecutable.atl_encoded_accepts_iff
#print axioms ATLExecutable.atl_encoded_linear_states
#print axioms ATLExecutable.emitRows_length
#print axioms ATLExecutable.emitRows_contains
#print axioms ATLExecutable.emitRows_members
#print axioms ATLExecutable.programTable_record_correct
#print axioms ATLExecutable.programTable_all_correct
#print axioms ATLExecutable.emitRows_schemaSize
#print axioms ATLExecutable.programTable_length
#print axioms ATLExecutable.normalizeTimed_value
#print axioms ATLExecutable.normalizeTimed_cost
#print axioms ATLExecutable.buildTimed_value
#print axioms ATLExecutable.buildTimed_cost
#print axioms ATLExecutable.emitTimed_value
#print axioms ATLExecutable.emitTimed_cost_le

/-! ### Automata -/

#print axioms evalPosBool_dual
#print axioms evalPosBool_dualWithAtoms
#print axioms buchi_iff_recurrentState_of_fintype
#print axioms cobuchi_iff_Inf_of_fintype
#print axioms ABW_accepts_if_initial_top
#print axioms ABW_rejects_if_initial_bot
#print axioms out_paths_legal
#print axioms evalPosBool_mono
#print axioms no_recurrent_state_in_nat_sequence
#print axioms evalPosBool_finite_support
#print axioms FiniteUnfold.walk_append
#print axioms FiniteUnfold.child_exists_iff
#print axioms FiniteUnfold.child_labels
#print axioms FiniteUnfold.branchState_root
#print axioms FiniteUnfold.branchState_step

/-! ### BuchiAttractorAdjacency -/

#print axioms BuchiSolver.Worklist.scatterPred_get
#print axioms BuchiSolver.Worklist.predecessorRows_get
#print axioms BuchiSolver.Worklist.prepareAdjacency_realizes
#print axioms BuchiSolver.Worklist.attractorAdjacency_correct

/-! ### BuchiAttractorAdjacencyCost -/

#print axioms BuchiSolver.Worklist.AdjacencyCost.filterTimed_value
#print axioms BuchiSolver.Worklist.AdjacencyCost.filterTimed_bounds
#print axioms BuchiSolver.Worklist.AdjacencyCost.scatterTimed_value
#print axioms BuchiSolver.Worklist.AdjacencyCost.scatterTimed_cost
#print axioms BuchiSolver.Worklist.AdjacencyCost.predecessorRowsTimed_value
#print axioms BuchiSolver.Worklist.AdjacencyCost.predecessorRowsTimed_bound
#print axioms BuchiSolver.Worklist.AdjacencyCost.degreeInfo_value
#print axioms BuchiSolver.Worklist.AdjacencyCost.degreeWork_bound
#print axioms BuchiSolver.Worklist.AdjacencyCost.prepareAdjacencyTimed_value
#print axioms BuchiSolver.Worklist.AdjacencyCost.prepareAdjacencyTimed_linear
#print axioms BuchiSolver.Worklist.AdjacencyCost.prepareAdjacencyTimed_realizes

/-! ### BuchiAttractorCost -/

#print axioms BuchiSolver.Worklist.QueueCost.pendingMass_insert
#print axioms BuchiSolver.Worklist.QueueCost.bucketMass_set
#print axioms BuchiSolver.Worklist.QueueCost.scatterPred_mass
#print axioms BuchiSolver.Worklist.QueueCost.predecessorRows_mass
#print axioms BuchiSolver.Worklist.QueueCost.prepareAdjacency_mass
#print axioms BuchiSolver.Worklist.QueueCost.runTimed_bound
#print axioms BuchiSolver.Worklist.QueueCost.runMaskTimed_bound
#print axioms BuchiSolver.Worklist.QueueCost.initialMaskTimed_value
#print axioms BuchiSolver.Worklist.QueueCost.initialMaskTimed_bound
#print axioms BuchiSolver.Worklist.QueueCost.attractorMaskTimed_value
#print axioms BuchiSolver.Worklist.QueueCost.attractorMaskTimed_linear
#print axioms BuchiSolver.Worklist.QueueCost.attractorMaskTimed_spec

/-! ### BuchiAttractorIndexed -/

#print axioms BuchiSolver.Worklist.maskVertices_eq
#print axioms BuchiSolver.Worklist.initialMask_eq
#print axioms BuchiSolver.Worklist.attractorMask_correct
#print axioms BuchiSolver.Worklist.attractorMask_drains

/-! ### BuchiAttractorQueue -/

#print axioms BuchiSolver.Worklist.prepare_realizes
#print axioms BuchiSolver.Worklist.decrementMany_get
#print axioms BuchiSolver.Worklist.markMany_get
#print axioms BuchiSolver.Worklist.advance_marked

/-! ### BuchiAttractorQueueCorrectness -/

#print axioms BuchiSolver.Worklist.initial_inv
#print axioms BuchiSolver.Worklist.countsAfter_spec
#print axioms BuchiSolver.Worklist.advance_inv
#print axioms BuchiSolver.Worklist.finished_correct
#print axioms BuchiSolver.Worklist.run_spec
#print axioms BuchiSolver.Worklist.attractorPrepared_correct
#print axioms BuchiSolver.Worklist.attractorQueue_correct
#print axioms BuchiSolver.Worklist.attractorQueue_drains

/-! ### BuchiAttractorQueueCost -/

#print axioms BuchiSolver.Worklist.QueueCost.reverseTimed_value
#print axioms BuchiSolver.Worklist.QueueCost.reverseTimed_cost
#print axioms BuchiSolver.Worklist.QueueCost.popTimed_value
#print axioms BuchiSolver.Worklist.QueueCost.popTimed_potential
#print axioms BuchiSolver.Worklist.QueueCost.decrementTimed_value
#print axioms BuchiSolver.Worklist.QueueCost.markTimed_value
#print axioms BuchiSolver.Worklist.QueueCost.selectTimed_value
#print axioms BuchiSolver.Worklist.QueueCost.selectTimed_bounds
#print axioms BuchiSolver.Worklist.QueueCost.pushListTimed_value
#print axioms BuchiSolver.Worklist.QueueCost.advanceTimed_value
#print axioms BuchiSolver.Worklist.QueueCost.advanceTimed_potential
#print axioms BuchiSolver.Worklist.QueueCost.runTimed_value

/-! ### BuchiSolver -/

#print axioms BuchiSolver.reduced_rejectClosed
#print axioms BuchiSolver.reduction_decreases
#print axioms BuchiSolver.retained_invariants
#print axioms BuchiSolver.retained_wins
#print axioms BuchiSolver.retained_subset_winning
#print axioms BuchiSolver.mem_attractor_iff_stage
#print axioms BuchiSolver.reachability_policy
#print axioms BuchiSolver.reaches_target
#print axioms BuchiSolver.complement_total
#print axioms BuchiSolver.avoidance_forever
#print axioms BuchiSolver.attractor_correct
#print axioms BuchiSolver.remaining_decreases

/-! ### BuchiSolverCorrectness -/

#print axioms BuchiSolver.not_buchi_of_reject_rank
#print axioms BuchiSolver.RejectCertificate.wins
#print axioms BuchiSolver.deficient_rank_zero
#print axioms BuchiSolver.grow_reject_certificate
#print axioms BuchiSolver.eliminate_reject_certificate
#print axioms BuchiSolver.retained_reject_certificate
#print axioms BuchiSolver.removed_wins
#print axioms BuchiSolver.retained_iff_winning
#print axioms BuchiSolver.not_retained_iff_reject_winning
#print axioms BuchiSolver.solver_correct
#print axioms BuchiSolver.finite_buchi_positional_determinacy

/-! ### BuchiSolverIndexed -/

#print axioms BuchiSolver.Indexed.maskSet_maskDiff
#print axioms BuchiSolver.Indexed.emptyScan_spec
#print axioms BuchiSolver.Indexed.maskEmpty_spec
#print axioms BuchiSolver.Indexed.removalMask_correct
#print axioms BuchiSolver.Indexed.reducedMask_total
#print axioms BuchiSolver.Indexed.reducedMask_closed
#print axioms BuchiSolver.Indexed.eliminate_value_congr
#print axioms BuchiSolver.Indexed.eliminateMask_spec
#print axioms BuchiSolver.Indexed.solveMask_correct
#print axioms BuchiSolver.Indexed.solveMask_finishes
#print axioms BuchiSolver.Indexed.solveMask_regions

/-! ### BuchiSolverIndexedCost -/

#print axioms BuchiSolver.Indexed.Cost.maskDiffTimed_value
#print axioms BuchiSolver.Indexed.Cost.maskDiffTimed_cost
#print axioms BuchiSolver.Indexed.Cost.emptyScanTimed_value
#print axioms BuchiSolver.Indexed.Cost.emptyScanTimed_bound
#print axioms BuchiSolver.Indexed.Cost.maskEmptyTimed_value
#print axioms BuchiSolver.Indexed.Cost.maskEmptyTimed_bound
#print axioms BuchiSolver.Indexed.Cost.removalMaskTimed_value
#print axioms BuchiSolver.Indexed.Cost.removalMaskTimed_bound
#print axioms BuchiSolver.Indexed.Cost.eliminateMaskTimed_value
#print axioms BuchiSolver.Indexed.Cost.eliminateMaskTimed_bound
#print axioms BuchiSolver.Indexed.Cost.solveMaskTimed_value
#print axioms BuchiSolver.Indexed.Cost.solveMaskTimed_bound
#print axioms BuchiSolver.Indexed.Cost.vertices_le_edges
#print axioms BuchiSolver.Indexed.Cost.solveMaskTimed_nm
#print axioms BuchiSolver.Indexed.Cost.solveMaskTimed_spec

/-! ### CGS -/

#print axioms finite_local_moves
#print axioms finite_coalition_moves
#print axioms goranko_van_drimmelen
#print axioms moveOutcome_iff_complement
#print axioms fullCoalition_outcome_iff

/-! ### Games -/

#print axioms pairedPlay_consistent
#print axioms consistent_play_exists_acc
#print axioms consistent_play_exists_rej
#print axioms winningRegions_disjoint
#print axioms positional_win_is_history_win_acc
#print axioms positional_win_is_history_win_rej
#print axioms GamesRegression.determinacy_without_play_consistency_false
#print axioms GameMemory.scan_play_prefix
#print axioms GameMemory.strategy_on_play
#print axioms GameMemory.strategy_valid
#print axioms GameMemory.invariant
#print axioms GameHistory.prepend_buchi_iff
#print axioms GameHistory.prepend_consistent
#print axioms GameHistory.winning_after_edge
#print axioms GameHistory.winning_after_history
#print axioms GameHistory.consistent_play_exists
#print axioms GameHistory.Segment.reach
#print axioms GameHistory.Segment.append
#print axioms GameHistory.prependList_prefix
#print axioms GameHistory.prependList_buchi_iff
#print axioms GameHistory.Reach.to_segment
#print axioms GameHistory.Segment.prepend_consistent
#print axioms GameHistory.Reach.infinite_extension
#print axioms GameHistory.map_prefix_agree
#print axioms GameHistory.range_tail
#print axioms GameHistory.coherent_limit
#print axioms BuchiProgress.buchi_of_descent
#print axioms BuchiProgress.Certificate.strategy_spec
#print axioms BuchiProgress.Certificate.strategy_valid
#print axioms BuchiProgress.Certificate.invariant
#print axioms BuchiProgress.Certificate.wins
#print axioms BuchiProgress.Certificate.winning_region
#print axioms finite_subtype_of_cover
#print axioms BuchiProgress.stage_mono
#print axioms BuchiProgress.historical_acc_closed
#print axioms BuchiProgress.historical_rej_closed
#print axioms BuchiProgress.certificateOfStages
#print axioms BuchiProgress.successors_stage_bound
#print axioms BuchiProgress.outside_successor
#print axioms BuchiProgress.OutsideNode.next_spec
#print axioms BuchiProgress.outside_play
#print axioms BuchiProgress.historical_has_stage
#print axioms BuchiProgress.historicalCertificate
#print axioms BuchiProgress.historical_implies_positional
#print axioms BuchiProgress.historical_iff_positional

/-! ### HistoricalGameDisjoint -/

#print axioms HistoricalGameDisjoint.RejectMemory.strategy_valid
#print axioms HistoricalGameDisjoint.RejectMemory.invariant
#print axioms HistoricalGameDisjoint.pairedPosHistoryState_history
#print axioms HistoricalGameDisjoint.pairedPosHistoryPlay_succ_acc
#print axioms HistoricalGameDisjoint.pairedPosHistoryPlay_succ_rej
#print axioms HistoricalGameDisjoint.pairedPosHistoryPlay_consistent
#print axioms HistoricalGameDisjoint.positionalAcc_historyRej_disjoint
