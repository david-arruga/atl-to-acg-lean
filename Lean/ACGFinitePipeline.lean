import ACGFiniteSolverCorrectness

/-!
Initial-state composition for the finite ATL -> ACG -> Büchi-solver pipeline.

This module first states correctness for any solver index known to represent the
semantic initial state.  It then specializes the result to the encoded ATL
front-end.  The existence theorem uses the already verified concrete vertex
enumeration.  A separate executable lookup for the initial index can later
replace the existential witness; it is deliberately not conflated with the
logical correctness theorem here.
-/
namespace ACGFinitePipeline

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteStrategyTransport ACGFiniteSolverCorrectness

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- At any concrete index representing `(q0,s0)`, the executable solver bit is
true exactly when the compiled ACG accepts the CGS from its initial state. -/
theorem solveMask_initial_state_iff_accepts
    (p : Program P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (i0 : VertexIndex C p E letter)
    (hi0 : vertexAt C p E letter i0 =
      Vertex.state ((programACG decodeCoal flipCoal p).q0, C.s0)) :
    (BuchiSolver.Indexed.solveMask (adjacency C p E letter)
      (buchiVector C p E letter))[i0.val] = true ↔
      AcceptsCGS C (programACG decodeCoal flipCoal p) := by
  rw [solveMask_true_iff_semantic_accept C p E letter hletter i0]
  have hdecode : decodeIndex C p E letter i0 =
      ACGGamePos.statePos (programACG decodeCoal flipCoal p).q0 C.s0 := by
    unfold decodeIndex
    rw [hi0]
    rfl
  rw [hdecode]
  rfl

noncomputable abbrev encodedProgram (f : ATLForm P Agt) : Program P (CoalitionCode Agt) :=
  compileInput (encodeInput encodeCoal f)

/-- Logical end-to-end theorem at a certified concrete initial index:
solver YES iff the original ATL formula holds in the finite CGS initial state. -/
theorem atl_solveMask_initial_iff_models
    (f : ATLForm P Agt)
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (i0 : VertexIndex C (encodedProgram f) E letter)
    (hi0 : vertexAt C (encodedProgram f) E letter i0 =
      Vertex.state
        ((programACG decodeCoal flipCoal (encodedProgram f)).q0, C.s0)) :
    (BuchiSolver.Indexed.solveMask
      (adjacency C (encodedProgram f) E letter)
      (buchiVector C (encodedProgram f) E letter))[i0.val] = true ↔
      models C C.s0 f := by
  rw [solveMask_initial_state_iff_accepts C (encodedProgram f)
    E letter hletter i0 hi0]
  simpa [encodedProgram] using (ATLExecutable.atl_encoded_accepts_iff f C)

/-- The concrete vertex enumeration already contains the initial state, so a
solver index satisfying the end-to-end theorem exists.  This is an existence
result, not yet the executable lookup routine for that index. -/
theorem atl_initial_index_exists
    (f : ATLForm P Agt)
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    ∃ i0 : VertexIndex C (encodedProgram f) E letter,
      vertexAt C (encodedProgram f) E letter i0 =
        Vertex.state
          ((programACG decodeCoal flipCoal (encodedProgram f)).q0, C.s0) ∧
      ((BuchiSolver.Indexed.solveMask
        (adjacency C (encodedProgram f) E letter)
        (buchiVector C (encodedProgram f) E letter))[i0.val] = true ↔
        models C C.s0 f) := by
  obtain ⟨i0, hi0⟩ := state_index_exists C (encodedProgram f) E letter
    (programACG decodeCoal flipCoal (encodedProgram f)).q0 C.s0
  exact ⟨i0, hi0,
    atl_solveMask_initial_iff_models C f E letter hletter i0 hi0⟩

#print axioms solveMask_initial_state_iff_accepts
#print axioms atl_solveMask_initial_iff_models
#print axioms atl_initial_index_exists

end ACGFinitePipeline
