import ACGFiniteDirectAdjacency
import ACGFiniteATLDecisionCertificate

/-!
Correctness-preserving direct adjacency route.

The vertex numbering, owners and Buchi mask are unchanged. Successor lists
may have a different order, so we prove equality of the represented finite
arenas, NOT equality of the adjacency records or of timed operation counts.
The existing solver correctness theorem then supplies the decision result.
No previous solver or acceptance proof is replaced.
-/
namespace ACGFiniteDirectSolver

open ATLExecutable ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteDirectAdjacency ACGFiniteInitialIndex ACGFinitePipeline
open BuchiSolver BuchiSolver.Worklist BuchiSolver.Indexed

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

private theorem finiteArena_eq_of_fields {n : Nat} (G H : FiniteArena n)
    (ho : G.owner = H.owner) (hs : G.succ = H.succ) : G = H := by
  cases G with
  | mk go gs gt =>
    cases H with
    | mk ho' hs' ht =>
      cases ho
      cases hs
      rfl

/-- Direct enumeration changes order only, not the mathematical graph. -/
theorem directArena_eq
    (E : Listing C) (letter : S → P → Bool) :
    (directAdjacency C p E letter).toArena =
      (adjacency C p E letter).toArena := by
  apply finiteArena_eq_of_fields
  · rfl
  · funext i
    apply Finset.ext
    intro j
    simp only [Adjacency.toArena, List.mem_toFinset,
      mem_directAdjacency_succ, mem_adjacency_succ, iff_self]

/-- Every decision bit is unchanged, without assuming the FIFO order agrees. -/
theorem direct_solveMask_bit_eq
    (E : Listing C) (letter : S → P → Bool)
    (b : Vector Bool (ArenaSize C p E letter))
    (i : VertexIndex C p E letter) :
    (solveMask (directAdjacency C p E letter) b)[i.val] =
      (solveMask (adjacency C p E letter) b)[i.val] := by
  apply Bool.eq_iff_iff.mpr
  calc
    _ ↔ i ∈ maskSet (solveMask (directAdjacency C p E letter) b) :=
      (mem_maskSet _ i).symm
    _ ↔ i ∈ maskSet (solveMask (adjacency C p E letter) b) := by
      rw [solveMask_correct, solveMask_correct, directArena_eq]
    _ ↔ _ := mem_maskSet _ i

/-- Equal row cardinality follows from equal membership and no duplicates. -/
theorem directSuccRow_length_eq
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (directSuccRow C p E letter i).length =
      (succRow C p E letter i).length := by
  have h : (directSuccRow C p E letter i).toFinset =
      (succRow C p E letter i).toFinset := by
    ext j
    simp only [List.mem_toFinset, mem_directSuccRow_iff, mem_succRow, iff_self]
  calc
    _ = (directSuccRow C p E letter i).toFinset.card :=
      (List.toFinset_card_of_nodup (directSuccRow_nodup C p E letter i)).symm
    _ = (succRow C p E letter i).toFinset.card := congrArg Finset.card h
    _ = _ := List.toFinset_card_of_nodup (succRow_nodup C p E letter i)

theorem direct_rowEntries_eq
    (E : Listing C) (letter : S → P → Bool)
    (is : List (VertexIndex C p E letter)) :
    AdjacencyCost.rowEntries (directAdjacency C p E letter) is =
      AdjacencyCost.rowEntries (adjacency C p E letter) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [AdjacencyCost.rowEntries, directAdjacency, directSuccessorVector,
      adjacency, successorVector, Vector.getElem_ofFn, directSuccRow_length_eq] at *
    exact congrArg ((succRow C p E letter i).length + ·) ih

theorem direct_edgeCount_eq
    (E : Listing C) (letter : S → P → Bool) :
    AdjacencyCost.edgeCount (directAdjacency C p E letter) =
      AdjacencyCost.edgeCount (adjacency C p E letter) :=
  direct_rowEntries_eq C p E letter _

/-- ATL satisfaction for the direct route, using the SAME concrete initial index. -/
theorem direct_atl_solveMask_iff_models
    (f : ATLForm P Agt)
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (solveMask
      (directAdjacency C (encodedProgram f) E letter)
      (buchiVector C (encodedProgram f) E letter))[
        (initialIndex C (encodedProgram f) E letter).val] = true ↔
      models C C.s0 f := by
  rw [direct_solveMask_bit_eq C (encodedProgram f) E letter
    (buchiVector C (encodedProgram f) E letter)
    (initialIndex C (encodedProgram f) E letter)]
  exact atl_solveMask_iff_models C f E letter hletter

/-- Direct timed decision and solver-only cost. The proof transports graph
cardinality, not the actual number/order of worklist operations. -/
theorem direct_atl_timed_certificate
    (f : ATLForm P Agt)
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (((Cost.solveMaskTimed
        (directAdjacency C (encodedProgram f) E letter)
        (buchiVector C (encodedProgram f) E letter)).1)[
          (initialIndex C (encodedProgram f) E letter).val] = true ↔
        models C C.s0 f) ∧
    (Cost.solveMaskTimed
        (directAdjacency C (encodedProgram f) E letter)
        (buchiVector C (encodedProgram f) E letter)).2 ≤
      600 * (ArenaSize C (encodedProgram f) E letter *
        AdjacencyCost.edgeCount (adjacency C (encodedProgram f) E letter)) := by
  constructor
  · rw [Cost.solveMaskTimed_value]
    exact direct_atl_solveMask_iff_models C f E letter hletter
  · have h := Cost.solveMaskTimed_nm
      (directAdjacency C (encodedProgram f) E letter)
      (buchiVector C (encodedProgram f) E letter)
      (ACGFiniteSolverPipelineCost.arenaSize_pos C (encodedProgram f) E letter)
    simpa only [direct_edgeCount_eq] using h

#print axioms directArena_eq
#print axioms direct_solveMask_bit_eq
#print axioms directSuccRow_length_eq
#print axioms direct_edgeCount_eq
#print axioms direct_atl_solveMask_iff_models
#print axioms direct_atl_timed_certificate

end ACGFiniteDirectSolver
