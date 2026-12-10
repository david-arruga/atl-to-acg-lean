import ACGFiniteInputSolverCost

/-!
Abstract-ATL specialization of the solver-only cost theorem.

This layer uses the classical `encodeCoal` bridge only to relate an abstract
`ATLForm` to the already executable Boolean-coalition input interface.  It
must not be read as a claim that arbitrary Prop-valued coalitions are directly
computable.
-/
namespace ACGFiniteATLSolverCost

open ATLCompilation ATLExecutable ACGFiniteEnumeration ACGFiniteEnumerationSize
open ACGFiniteMoveVolume ACGFiniteVertexSize
open ACGFiniteSolverPipelineCost ACGFiniteInputSolverCost

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Formula-size upper volume with the complete Boolean coalition universe made
explicit. -/
def atlArenaVolumeUpper
    (f : ATLForm P Agt) (E : Listing C) : Nat :=
  ((4 * inputSize f) * (2 ^ Fintype.card Agt)) * moveVolume C E

theorem inputArenaVolumeUpper_encoded_eq
    (f : ATLForm P Agt) (E : Listing C) :
    inputArenaVolumeUpper C (encodeInput encodeCoal f) E =
      atlArenaVolumeUpper C f E := by
  simp [inputArenaVolumeUpper, atlArenaVolumeUpper,
    encodeInput_size, coalitionCount, listing_coalitions_length C E]

/-- Solver-only cost for the ACG compiled from an abstract ATL formula.  This
is a logical specialization of the executable-input theorem; adjacency
materialization and the classical coalition encoding itself are not charged. -/
theorem solveMaskTimed_atl_bound
    (f : ATLForm P Agt)
    (E : Listing C) (letter : S → P → Bool) :
    (BuchiSolver.Indexed.Cost.solveMaskTimed
      (ACGFiniteAdjacency.adjacency C
        (compileInput (encodeInput encodeCoal f)) E letter)
      (ACGFiniteAdjacency.buchiVector C
        (compileInput (encodeInput encodeCoal f)) E letter)).2 ≤
      600 * ((8 * atlArenaVolumeUpper C f E + 2) *
        (19 * atlArenaVolumeUpper C f E + 2)) := by
  have h := solveMaskTimed_input_bound C (encodeInput encodeCoal f) E letter
  simpa [inputArenaVolumeUpper_encoded_eq C f E] using h

#print axioms inputArenaVolumeUpper_encoded_eq
#print axioms solveMaskTimed_atl_bound

end ACGFiniteATLSolverCost
