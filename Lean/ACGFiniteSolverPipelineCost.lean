import ACGFiniteEdgeFamilies
import BuchiSolverIndexedCost

/-!
Composition of the concrete finite-arena size bounds with the already verified
abstract-operation cost of the indexed Büchi solver.

This file concerns the solver once the adjacency and Büchi vector have been
materialized.  It does NOT charge for constructing `vertexList`, `succRow`,
`adjacency`, labels, or the ATL front end.
-/
namespace ACGFiniteSolverPipelineCost

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteEnumerationSize ACGFiniteMoveVolume ACGFiniteVertexSize
open ACGFiniteEdgeFamilies
open BuchiSolver.Worklist

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- The common size parameter used by the expanded solver-facing arena. -/
def arenaVolume (E : Listing C) : Nat :=
  (programStateCount p * coalitionCount C E) * moveVolume C E

/-- The indexed arena is nonempty because the explicit top sink is listed. -/
theorem arenaSize_pos (E : Listing C) (letter : S → P → Bool) :
    0 < ArenaSize C p E letter := by
  change 0 < (vertexList C p E letter).length
  exact List.length_pos_iff_exists_mem.mpr
    ⟨(Vertex.top : Vertex C p), top_mem_vertexList C p E letter⟩

/-- Concrete solver-cost composition for the actual adjacency used by the
end-to-end correctness theorem. -/
theorem solveMaskTimed_arena_bound
    (E : Listing C) (letter : S → P → Bool) :
    (BuchiSolver.Indexed.Cost.solveMaskTimed
      (adjacency C p E letter) (buchiVector C p E letter)).2 ≤
      600 * ((8 * arenaVolume C p E + 2) *
        (19 * arenaVolume C p E + 2)) := by
  have hbase := BuchiSolver.Indexed.Cost.solveMaskTimed_nm
    (adjacency C p E letter) (buchiVector C p E letter)
    (arenaSize_pos C p E letter)
  have hv :
      ArenaSize C p E letter ≤ 8 * arenaVolume C p E + 2 := by
    simpa [ArenaSize, arenaVolume] using
      vertexList_length_le_eight C p E letter
  have he :
      AdjacencyCost.edgeCount (adjacency C p E letter) ≤
        19 * arenaVolume C p E + 2 := by
    simpa [arenaVolume] using edgeCount_le_nineteen C p E letter
  have hprod := Nat.mul_le_mul hv he
  exact hbase.trans (Nat.mul_le_mul_left 600 hprod)

/-- The complete Boolean coalition factor is explicit in the common volume. -/
theorem arenaVolume_agents (E : Listing C) :
    arenaVolume C p E =
      (programStateCount p * (2 ^ Fintype.card Agt)) * moveVolume C E := by
  simp [arenaVolume, coalitionCount, listing_coalitions_length C E]

#print axioms arenaSize_pos
#print axioms solveMaskTimed_arena_bound
#print axioms arenaVolume_agents

end ACGFiniteSolverPipelineCost
