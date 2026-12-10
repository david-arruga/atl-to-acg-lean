import ACGFiniteSolverPipelineCost

/-!
Formula/input-size specialization of the concrete solver cost.

The executable theorem is stated first for `Input P (CoalitionCode Agt)`.
The abstract ATL corollary can then use `encodeInput_size`; that logical
encoding is kept separate from the executable front-end claim.
-/
namespace ACGFiniteInputSolverCost

open ATLExecutable ACGFiniteEnumeration ACGFiniteEnumerationSize
open ACGFiniteMoveVolume ACGFiniteVertexSize ACGFiniteSolverPipelineCost

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- The compiler emits at most four signed program states per input node under
the existing explicit state-count theorem. -/
theorem compiled_programStateCount_le_four
    (f : Input P (CoalitionCode Agt)) :
    programStateCount (compileInput f) ≤ 4 * inputNodeCount f := by
  calc
    programStateCount (compileInput f)
        = 2 * (compileInput f).store.next := by
            exact programStateList_length (p := compileInput f)
    _ ≤ 4 * inputNodeCount f := compileInput_linear_states f

/-- Size-only upper parameter for one concrete compiled input / CGS listing. -/
def inputArenaVolumeUpper
    (f : Input P (CoalitionCode Agt)) (E : Listing C) : Nat :=
  ((4 * inputNodeCount f) * coalitionCount C E) * moveVolume C E

theorem arenaVolume_compileInput_le
    (f : Input P (CoalitionCode Agt)) (E : Listing C) :
    arenaVolume C (compileInput f) E ≤ inputArenaVolumeUpper C f E := by
  have hq := compiled_programStateCount_le_four f
  have h1 := Nat.mul_le_mul_right (coalitionCount C E) hq
  have h2 := Nat.mul_le_mul_right (moveVolume C E) h1
  simpa [arenaVolume, inputArenaVolumeUpper, Nat.mul_assoc] using h2

/-- Solver-only abstract-operation cost after substituting the compiler's
linear state-count bound.  Adjacency construction remains outside this cost. -/
theorem solveMaskTimed_input_bound
    (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    (BuchiSolver.Indexed.Cost.solveMaskTimed
      (ACGFiniteAdjacency.adjacency C (compileInput f) E letter)
      (ACGFiniteAdjacency.buchiVector C (compileInput f) E letter)).2 ≤
      600 * ((8 * inputArenaVolumeUpper C f E + 2) *
        (19 * inputArenaVolumeUpper C f E + 2)) := by
  have hbase := solveMaskTimed_arena_bound C (compileInput f) E letter
  have hx := arenaVolume_compileInput_le C f E
  have h8 :
      8 * arenaVolume C (compileInput f) E + 2 ≤
        8 * inputArenaVolumeUpper C f E + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 8 hx) 2
  have h19 :
      19 * arenaVolume C (compileInput f) E + 2 ≤
        19 * inputArenaVolumeUpper C f E + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 19 hx) 2
  have hp := Nat.mul_le_mul h8 h19
  exact hbase.trans (Nat.mul_le_mul_left 600 hp)

#print axioms compiled_programStateCount_le_four
#print axioms arenaVolume_compileInput_le
#print axioms solveMaskTimed_input_bound

end ACGFiniteInputSolverCost
