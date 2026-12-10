import ACGFinitePreparationPrimitives

/-!
Prepare the ordered support list from a positive Boolean transition, rather
than taking that list as an input. Candidate generation and all pruning scans
really run. The right operand of a conjunction is computed once and shared.

Finset union and subset queries have explicit abstract prices. Their internal
machine costs are NOT proved constant here. No minimality or completed-support
oracle is used. Pruning scans the candidate LIST and preserves its order and
multiplicity, exactly as minimalSupportList (which is not a deduplicated list).
The new implementation is extensionally equal, not trace-equal, to that reference.
-/
namespace ACGFiniteSupportPreparationCost

open ACGMinimalSupports ACGFiniteEnumeration ACGFiniteListCost
open ACGFinitePreparationPrimitives

variable {X : Type} [DecidableEq X]

/-- kUnion prices one actual Finset union. All list construction is charged. -/
def candidateTimed (kUnion : Nat) : PosBool X → List (Finset X) × Nat
  | .top => ([∅], 3)
  | .bot => ([], 1)
  | .var x => ([{x}], 3)
  | .and f g =>
      let a := candidateTimed kUnion f
      let b := candidateTimed kUnion g
      let r := flatMapTimed (fun H => mapTimed kUnion (fun K => H ∪ K) b.1) a.1
      (r.1, a.2 + b.2 + r.2 + 3)
  | .or f g =>
      let a := candidateTimed kUnion f
      let b := candidateTimed kUnion g
      let r := appendTimed a.1 b.1
      (r.1, a.2 + b.2 + r.2 + 3)

@[simp] theorem candidateTimed_value (kUnion : Nat) (f : PosBool X) :
    (candidateTimed kUnion f).1 = candidateList f := by
  induction f <;> simp_all [candidateTimed, candidateList]

/-- Specification only; evaluating this budget is not part of the algorithm. -/
def candidateBudget (kUnion : Nat) : PosBool X → Nat
  | .top | .var _ => 3
  | .bot => 1
  | .and f g => candidateBudget kUnion f + candidateBudget kUnion g + 4 +
      (1 + (kUnion + 3) * candidateBound g + 3 * candidateBound g + 4) * candidateBound f
  | .or f g => candidateBudget kUnion f + candidateBudget kUnion g + 4 + 3 * candidateBound f

theorem candidateTimed_bound (kUnion : Nat) (f : PosBool X) :
    (candidateTimed kUnion f).2 ≤ candidateBudget kUnion f := by
  induction f with
  | top => exact Nat.le_refl _
  | bot => exact Nat.le_refl _
  | var x => exact Nat.le_refl _
  | and f g ihf ihg =>
      have h := flatMapTimed_bound
        (fun H : Finset X => mapTimed kUnion (fun K => H ∪ K) (candidateTimed kUnion g).1)
        (1 + (kUnion + 3) * candidateBound g) (candidateBound g)
        (candidateTimed kUnion f).1
        (by intro H _; simp [mapTimed_cost, candidateList_length])
        (by intro H _; simp [candidateList_length])
      simp only [candidateTimed_value, candidateList_length] at h
      simp only [candidateTimed, candidateBudget, candidateTimed_value]
      omega
  | or f g ihf ihg =>
      simp only [candidateTimed, candidateBudget, appendTimed_cost,
        candidateTimed_value, candidateList_length]
      omega

/-- Each query performs at most two subset checks and one implication test.
Charging both subset checks is a safe overcharge on a false antecedent. -/
def minimalTestTimed (kSubset : Nat) (xs : List (Finset X)) (H : Finset X) : Bool × Nat :=
  allTimed (2 * kSubset + 2) (fun K => decide (K ⊆ H → H ⊆ K)) xs

def pruneOrderedTimed (kSubset : Nat) (xs : List (Finset X)) : List (Finset X) × Nat :=
  filterWithTimed (minimalTestTimed kSubset xs) xs

@[simp] theorem pruneOrderedTimed_value (kSubset : Nat) (xs : List (Finset X)) :
    (pruneOrderedTimed kSubset xs).1 =
      xs.filter (fun H => decide (H ∈ prune xs.toFinset)) := by
  rw [pruneOrderedTimed, filterWithTimed_value]
  apply List.filter_congr
  intro H hH
  apply Bool.eq_iff_iff.mpr
  simp only [minimalTestTimed, allTimed_value, List.all_eq_true,
    decide_eq_true_eq, prune, Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h => ⟨hH, h⟩, fun h => h.2⟩

def pruneBudget (kSubset n : Nat) : Nat := 1 + (5 + (2 * kSubset + 5) * n) * n

theorem pruneOrderedTimed_bound (kSubset : Nat) (xs : List (Finset X)) :
    (pruneOrderedTimed kSubset xs).2 ≤ pruneBudget kSubset xs.length := by
  have h := filterWithTimed_bound (minimalTestTimed kSubset xs)
    (1 + (2 * kSubset + 2 + 3) * xs.length) xs
    (by intro H _; exact Nat.le_of_eq (allTimed_cost _ _ _))
  change (filterWithTimed (minimalTestTimed kSubset xs) xs).2 ≤ _
  unfold pruneBudget
  nlinarith

/-- Full candidate generation followed by pruning of the ACTUAL candidate list. -/
def minimalSupportTimed (kUnion kSubset : Nat) (f : PosBool X) : List (Finset X) × Nat :=
  let c := candidateTimed kUnion f
  let r := pruneOrderedTimed kSubset c.1
  (r.1, c.2 + r.2 + 1)

@[simp] theorem minimalSupportTimed_value (kUnion kSubset : Nat) (f : PosBool X) :
    (minimalSupportTimed kUnion kSubset f).1 = minimalSupportList f := by
  simp only [minimalSupportTimed, pruneOrderedTimed_value, candidateTimed_value]
  rfl

def supportBudget (kUnion kSubset : Nat) (f : PosBool X) : Nat :=
  candidateBudget kUnion f + pruneBudget kSubset (candidateBound f) + 1

theorem minimalSupportTimed_bound (kUnion kSubset : Nat) (f : PosBool X) :
    (minimalSupportTimed kUnion kSubset f).2 ≤ supportBudget kUnion kSubset f := by
  have hc := candidateTimed_bound kUnion f
  have hp := pruneOrderedTimed_bound kSubset (candidateTimed kUnion f).1
  simp only [candidateTimed_value, candidateList_length] at hp
  simp only [minimalSupportTimed, supportBudget, candidateTimed_value]
  omega

/-- The bridge is to the existing semantic minimal supports, not a new notion. -/
theorem minimalSupportTimed_mem_iff (kUnion kSubset : Nat) (f : PosBool X) (H : Finset X) :
    H ∈ (minimalSupportTimed kUnion kSubset f).1 ↔ IsMinimalSupport f H := by
  rw [minimalSupportTimed_value, mem_minimalSupportList_iff, mem_minimalSupports_iff]

example : (minimalSupportTimed 1 1 (.or (.var 0) (.var 0) : PosBool Nat)).1 =
    [{0}, {0}] := by decide
example : (minimalSupportTimed 1 1 (.or .top (.var 0) : PosBool Nat)).1 = [∅] := by decide
example : (minimalSupportTimed 1 1 (.and (.var 0) (.var 0) : PosBool Nat)).1 = [{0}] := by decide
example : minimalSupportTimed 1 1 (.bot : PosBool Nat) = ([], 3) := by decide

#print axioms candidateTimed_value
#print axioms candidateTimed_bound
#print axioms pruneOrderedTimed_value
#print axioms pruneOrderedTimed_bound
#print axioms minimalSupportTimed_value
#print axioms minimalSupportTimed_bound
#print axioms minimalSupportTimed_mem_iff

end ACGFiniteSupportPreparationCost
