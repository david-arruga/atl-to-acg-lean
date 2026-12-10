import ACGFiniteDirectSolver

/-!
Cost of REINDEXING PREPARED structural successor rows.

The executable functions below receive an already materialized vertex list
and rows. They actually perform each linear lookup and construct the output
index lists. Erasing the counters gives the indices used by directSuccRow.

The parameter k prices ONE Boolean equality query in an ABSTRACT operation
model. A list case, list constructor and natural increment have unit prices.
No constant-time implementation of equality on the structured Vertex type
is claimed. No bit complexity, backend allocation/GC or physical runtime is
certified. Proof attachment and Fin bounds are erased by the representation.

Preparing vertexList, structural successor rows (including their dedup),
source-position lookups, owner/Buchi vectors and vector packaging are NOT
charged here. They are distinct remaining construction obligations. This
module is not a complete arena-construction or model-checker cost theorem.
-/
namespace ACGFiniteDirectIndexCost

namespace ListIndex

variable {α : Type} [BEq α]

/-- First occurrence lookup, with the same early stop as List.idxOf.
Empty: 1. Hit: k+2. Miss: recursive cost+k+3. -/
def idxOfTimed (k : Nat) (x : α) : List α → Nat × Nat
  | [] => (0, 1)
  | y :: ys =>
    if y == x then (0, k + 2)
    else
      let tail := idxOfTimed k x ys
      (tail.1 + 1, tail.2 + k + 3)

theorem idxOfTimed_value (k : Nat) (x : α) (xs : List α) :
    (idxOfTimed k x xs).1 = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases h : (y == x) <;> simp [idxOfTimed, List.idxOf_cons, h, ih]

theorem idxOfTimed_bound (k : Nat) (x : α) (xs : List α) :
    (idxOfTimed k x xs).2 ≤ 1 + (k + 3) * xs.length := by
  induction xs with
  | nil => simp [idxOfTimed]
  | cons y ys ih =>
    cases h : (y == x) <;>
      simp only [idxOfTimed, h, Bool.false_eq_true, if_false, if_true,
        List.length_cons, Nat.mul_add, Nat.mul_one] at * <;> omega

/-- Reindex one prepared row. Each target is looked up once. -/
def mapIndicesTimed (k : Nat) (vertices : List α) : List α → List Nat × Nat
  | [] => ([], 1)
  | x :: xs =>
    let head := idxOfTimed k x vertices
    let tail := mapIndicesTimed k vertices xs
    (head.1 :: tail.1, head.2 + tail.2 + 3)

theorem mapIndicesTimed_value (k : Nat) (vertices xs : List α) :
    (mapIndicesTimed k vertices xs).1 = xs.map (vertices.idxOf ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapIndicesTimed, idxOfTimed_value, ih]

theorem mapIndicesTimed_bound (k : Nat) (vertices xs : List α) :
    (mapIndicesTimed k vertices xs).2 ≤
      1 + xs.length * (4 + (k + 3) * vertices.length) := by
  induction xs with
  | nil => simp [mapIndicesTimed]
  | cons x xs ih =>
    have hx := idxOfTimed_bound k x vertices
    simp only [mapIndicesTimed, List.length_cons]
    rw [Nat.add_mul xs.length 1 (4 + (k + 3) * vertices.length), Nat.one_mul]
    omega

/-- Number of entries in already prepared rows, used only by the proof. -/
def rowMass : List (List α) → Nat
  | [] => 0
  | xs :: xss => xs.length + rowMass xss

/-- Reindex prepared rows without scanning all possible destination indices. -/
def indexRowsTimed (k : Nat) (vertices : List α) :
    List (List α) → List (List Nat) × Nat
  | [] => ([], 1)
  | xs :: xss =>
    let head := mapIndicesTimed k vertices xs
    let tail := indexRowsTimed k vertices xss
    (head.1 :: tail.1, head.2 + tail.2 + 3)

theorem indexRowsTimed_value (k : Nat) (vertices : List α) (rows : List (List α)) :
    (indexRowsTimed k vertices rows).1 =
      rows.map (fun xs => xs.map (vertices.idxOf ·)) := by
  induction rows with
  | nil => rfl
  | cons xs xss ih => simp [indexRowsTimed, mapIndicesTimed_value, ih]

theorem indexRowsTimed_bound (k : Nat) (vertices : List α) (rows : List (List α)) :
    (indexRowsTimed k vertices rows).2 ≤
      1 + 4 * rows.length + rowMass rows * (4 + (k + 3) * vertices.length) := by
  induction rows with
  | nil => simp [indexRowsTimed, rowMass]
  | cons xs xss ih =>
    have hx := mapIndicesTimed_bound k vertices xs
    simp only [indexRowsTimed, List.length_cons, rowMass]
    rw [Nat.mul_add 4 xss.length 1, Nat.mul_one,
      Nat.add_mul xs.length (rowMass xss) (4 + (k + 3) * vertices.length)]
    omega

-- Kernel-checked computation examples, not asymptotic evidence by sampling.
example : idxOfTimed 1 (7 : Nat) [] = (0, 1) := by decide
example : idxOfTimed 1 (7 : Nat) [7, 7] = (0, 3) := by decide
example : idxOfTimed 1 (9 : Nat) [1, 2, 3] = (3, 13) := by decide
example : idxOfTimed 1 (3 : Nat) [1, 2, 3] = (2, 11) := by decide
example : indexRowsTimed 1 ([10, 20, 30] : List Nat) [[20, 10], [30]] =
    ([[1, 0], [2]], 39) := by decide

end ListIndex

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteDirectSuccessors ACGFiniteDirectAdjacency ACGFiniteDirectSolver
open ACGFiniteInitialIndex BuchiSolver.Worklist

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Exact value bridge: the timed output is the existing direct row's indices. -/
theorem reindex_row_value
    (k : Nat) (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (ListIndex.mapIndicesTimed k (vertexList C p E letter)
      (successorList C p E letter (vertexAt C p E letter i))).1 =
        (directSuccRow C p E letter i).map Fin.val := by
  rw [ListIndex.mapIndicesTimed_value]
  simp only [directSuccRow, List.map_map, Function.comp_def, vertexIndexOf]
  exact List.attach_map_val.symm

/-- Each computed natural index has the checked Fin bound; no fallback index
is used for a structural successor. -/
theorem reindex_row_indices_valid
    (k : Nat) (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) (j : Nat)
    (hj : j ∈ (ListIndex.mapIndicesTimed k (vertexList C p E letter)
      (successorList C p E letter (vertexAt C p E letter i))).1) :
    j < ArenaSize C p E letter := by
  rw [reindex_row_value] at hj
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
  exact v.isLt

/-- Proof-level description of the prepared structural rows. Their generation
is deliberately outside indexRowsTimed's input boundary. -/
def structuralRows
    (E : Listing C) (letter : S → P → Bool)
    (is : List (VertexIndex C p E letter)) : List (List (Vertex C p)) :=
  is.map fun i => successorList C p E letter (vertexAt C p E letter i)

theorem structuralRows_mass
    (E : Listing C) (letter : S → P → Bool)
    (is : List (VertexIndex C p E letter)) :
    ListIndex.rowMass (structuralRows C p E letter is) =
      AdjacencyCost.rowEntries (directAdjacency C p E letter) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simpa only [structuralRows, List.map_cons, ListIndex.rowMass,
      AdjacencyCost.rowEntries, directAdjacency, directSuccessorVector,
      Vector.getElem_ofFn, directSuccRow, List.length_map, List.length_attach] using
      congrArg ((successorList C p E letter (vertexAt C p E letter i)).length + ·) ih

/-- Values of ALL reindexed rows match the direct adjacency, in source order. -/
theorem reindex_all_value
    (k : Nat) (E : Listing C) (letter : S → P → Bool)
    (is : List (VertexIndex C p E letter)) :
    (ListIndex.indexRowsTimed k (vertexList C p E letter)
      (structuralRows C p E letter is)).1 =
        is.map (fun i => (directSuccRow C p E letter i).map Fin.val) := by
  rw [ListIndex.indexRowsTimed_value]
  simp only [structuralRows, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  exact (ListIndex.mapIndicesTimed_value k _ _).symm.trans
    (reindex_row_value C p k E letter i)

/-- Prepared-row reindexing cost, expressed using the SAME n,m as the verified
solver input. This is O(n + (1+k)*n*m) for nonempty n, not a full arena bound. -/
theorem reindex_all_bound
    (k : Nat) (E : Listing C) (letter : S → P → Bool) :
    (ListIndex.indexRowsTimed k (vertexList C p E letter)
      (structuralRows C p E letter (List.finRange (ArenaSize C p E letter)))).2 ≤
        1 + 4 * ArenaSize C p E letter +
          AdjacencyCost.edgeCount (adjacency C p E letter) *
            (4 + (k + 3) * ArenaSize C p E letter) := by
  have h := ListIndex.indexRowsTimed_bound k (vertexList C p E letter)
    (structuralRows C p E letter (List.finRange (ArenaSize C p E letter)))
  rw [structuralRows_mass] at h
  change _ ≤ 1 + 4 * (structuralRows C p E letter
    (List.finRange (ArenaSize C p E letter))).length +
      AdjacencyCost.edgeCount (directAdjacency C p E letter) *
        (4 + (k + 3) * ArenaSize C p E letter) at h
  simpa only [structuralRows, List.length_map, List.length_finRange,
    direct_edgeCount_eq] using h

/-- The actual initial lookup is also instrumented; it is not free. -/
theorem initial_lookup_value
    (k : Nat) (E : Listing C) (letter : S → P → Bool) :
    (ListIndex.idxOfTimed k (initialVertex C p) (vertexList C p E letter)).1 =
      (initialIndex C p E letter).val := by
  exact ListIndex.idxOfTimed_value k _ _

theorem initial_lookup_bound
    (k : Nat) (E : Listing C) (letter : S → P → Bool) :
    (ListIndex.idxOfTimed k (initialVertex C p) (vertexList C p E letter)).2 ≤
      1 + (k + 3) * ArenaSize C p E letter :=
  ListIndex.idxOfTimed_bound k _ _

#print axioms ListIndex.idxOfTimed_value
#print axioms ListIndex.idxOfTimed_bound
#print axioms ListIndex.mapIndicesTimed_value
#print axioms ListIndex.mapIndicesTimed_bound
#print axioms ListIndex.indexRowsTimed_value
#print axioms ListIndex.indexRowsTimed_bound
#print axioms reindex_row_value
#print axioms reindex_row_indices_valid
#print axioms structuralRows_mass
#print axioms reindex_all_value
#print axioms reindex_all_bound
#print axioms initial_lookup_value
#print axioms initial_lookup_bound

end ACGFiniteDirectIndexCost
