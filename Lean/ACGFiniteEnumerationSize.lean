import ACGFiniteEnumeration
import Mathlib.Data.Fintype.BigOperators

/-!
Size facts for the current generic solver-facing arena enumeration.

The current `Listing` contract is intentionally complete for *all* Boolean
coalition codes. These theorems make the resulting agent-count factor explicit
before any thesis-level arena-construction complexity claim is composed.

This module is a size/accounting result. It does not claim a runtime bound for
`vertexList`, adjacency construction, or the whole model-checking pipeline.
-/
namespace ACGFiniteEnumerationSize

open ATLExecutable ACGMinimalSupports ACGExecutableTransition ACGFiniteEnumeration

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

/-- The native program-state list contains the two polarities of every stored
pair, hence exactly twice the allocator counter. -/
theorem programStateList_length :
    (programStateList p).length = 2 * p.store.next := by
  simp [programStateList, List.length_flatMap, Nat.mul_comm]

/-- Filtering a candidate list cannot increase its length. -/
private theorem minimalSupportList_length_le {X : Type} [DecidableEq X]
    (f : PosBool X) :
    (minimalSupportList f).length ≤ (candidateList f).length := by
  unfold minimalSupportList
  exact List.length_filter_le _ _

/-- Each transition emitted by the occurrence compiler has at most two entries
in the native minimal-support list. This is a list bound, not merely a bound on
its deduplicated `Finset`. -/
theorem programSupportList_length_le_two
    (q : ProgramState p) (letter : P → Bool) :
    (programSupportList p q letter).length ≤ 2 := by
  let f := evaluate (resolveRef p) letter (programSchema flipCoal p q)
  calc
    (programSupportList p q letter).length
        = (minimalSupportList f).length := by
            rfl
    _ ≤ (candidateList f).length := minimalSupportList_length_le f
    _ = candidateBound f := candidateList_length f
    _ ≤ 2 := by
      exact (emit_shape_bounds (resolveRef p) letter flipCoal negRef
        (stateRef q) (programNode p q)).1

/-- Boolean coalition codes form the full powerset-sized function space. -/
theorem coalitionCode_card :
    Fintype.card (CoalitionCode Agt) = 2 ^ Fintype.card Agt := by
  change Fintype.card (Agt → Bool) = 2 ^ Fintype.card Agt
  rw [Fintype.card_pi]
  simp

/-- Because `Listing.coalitions` is duplicate-free and complete, its length is
exactly the size of the Boolean coalition universe, hence exponential in the
number of agents when the agent type is part of the asymptotic input. -/
theorem listing_coalitions_length (E : Listing C) :
    E.coalitions.length = 2 ^ Fintype.card Agt := by
  have hset : E.coalitions.toFinset = (Finset.univ : Finset (CoalitionCode Agt)) := by
    ext A
    simp [E.coalitions_complete]
  calc
    E.coalitions.length = E.coalitions.toFinset.card := by
      exact (List.toFinset_card_of_nodup E.coalitions_nodup).symm
    _ = Fintype.card (CoalitionCode Agt) := by simp [hset]
    _ = 2 ^ Fintype.card Agt := coalitionCode_card

/-- Exact list-size accounting for executable strategic atom codes. For each
program state there is one silent atom and two strategic atoms per listed
coalition. -/
theorem atomCodeList_length (E : Listing C) :
    (atomCodeList C p E).length =
      (programStateList p).length * (1 + 2 * E.coalitions.length) := by
  simp [atomCodeList, List.length_flatMap, Nat.mul_add]
  ac_rfl

/-- Agent-count-specialized form of `atomCodeList_length`. -/
theorem atomCodeList_length_agents (E : Listing C) :
    (atomCodeList C p E).length =
      (programStateList p).length * (1 + 2 * (2 ^ Fintype.card Agt)) := by
  rw [atomCodeList_length C p E, listing_coalitions_length C E]

#print axioms programStateList_length
#print axioms programSupportList_length_le_two
#print axioms coalitionCode_card
#print axioms listing_coalitions_length
#print axioms atomCodeList_length
#print axioms atomCodeList_length_agents

end ACGFiniteEnumerationSize
