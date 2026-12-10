import ACGFiniteVertexSize
import ACGFiniteEdgeLocal
import BuchiAttractorAdjacencyCost

/-!
Global edge-count accounting for the actual adjacency consumed by `solveMask`.

The first bridge in this file is representation-exact: it bounds
`BuchiSolver.Worklist.AdjacencyCost.edgeCount (adjacency ...)`, not an abstract
or reduced game.  Later the structural vertex families are bounded separately.
-/
namespace ACGFiniteEdgeSize

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteMoveVolume ACGFiniteVertexSize ACGFiniteEdgeLocal
open BuchiSolver.Worklist

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Total structural outgoing degree carried by a concrete vertex list. -/
def outMass (letter : S → P → Bool) (xs : List (Vertex C p)) : Nat :=
  (xs.map (outDegree C p letter)).sum


private theorem sublist_sum_le {xs ys : List Nat} (h : xs.Sublist ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
      exact ih.trans (by
        simp only [List.sum_cons]
        exact Nat.le_add_left _ _)
  | cons_cons a h ih =>
      simpa only [List.sum_cons] using Nat.add_le_add_left ih a

/-- Row entries of the exact indexed adjacency are pointwise bounded by the
structural outgoing degrees of their decoded vertices. -/
theorem rowEntries_le_outMass_indices
    (E : Listing C) (letter : S → P → Bool)
    (is : List (VertexIndex C p E letter)) :
    AdjacencyCost.rowEntries (adjacency C p E letter) is ≤
      (is.map (fun i => outDegree C p letter (vertexAt C p E letter i))).sum := by
  induction is with
  | nil => simp [AdjacencyCost.rowEntries]
  | cons i is ih =>
      have hi := succRow_length_le_outDegree C p E letter i
      simp only [AdjacencyCost.rowEntries, List.map_cons, List.sum_cons]
      have hrow :
          (adjacency C p E letter).succ[i.val].length =
            (succRow C p E letter i).length := by
        simp [adjacency, successorVector]
      rw [hrow]
      exact Nat.add_le_add hi ih

/-- Exact solver edge count is bounded by structural out-degree mass on the
actual duplicate-free solver vertex list. -/
theorem edgeCount_le_vertexList_outMass
    (E : Listing C) (letter : S → P → Bool) :
    AdjacencyCost.edgeCount (adjacency C p E letter) ≤
      outMass C p letter (vertexList C p E letter) := by
  unfold AdjacencyCost.edgeCount
  have h := rowEntries_le_outMass_indices C p E letter
    (List.finRange (vertexList C p E letter).length)
  have henum :
      (List.finRange (vertexList C p E letter).length).map
          (fun i => vertexAt C p E letter i) =
        vertexList C p E letter := by
    unfold vertexAt
    exact List.map_get_finRange (vertexList C p E letter)
  have hmassList :
      (List.finRange (vertexList C p E letter).length).map
          (fun i => outDegree C p letter (vertexAt C p E letter i)) =
        (vertexList C p E letter).map (outDegree C p letter) := by
    calc
      _ = ((List.finRange (vertexList C p E letter).length).map
            (fun i => vertexAt C p E letter i)).map
              (outDegree C p letter) := by
            simp [List.map_map]
      _ = (vertexList C p E letter).map (outDegree C p letter) :=
            congrArg (List.map (outDegree C p letter)) henum
  have hmass :
      ((List.finRange (vertexList C p E letter).length).map
        (fun i => outDegree C p letter (vertexAt C p E letter i))).sum =
      outMass C p letter (vertexList C p E letter) := by
    unfold outMass
    exact congrArg (fun xs : List Nat => xs.sum) hmassList
  rw [hmass] at h
  exact h

/-- Deduplication cannot increase nonnegative out-degree mass. -/
theorem vertexList_outMass_le_raw
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (vertexList C p E letter) ≤
      outMass C p letter (rawVertexList C p E letter) := by
  unfold outMass vertexList
  have hsub : List.Sublist
      ((rawVertexList C p E letter).dedup.map (outDegree C p letter))
      ((rawVertexList C p E letter).map (outDegree C p letter)) :=
    (List.dedup_sublist (rawVertexList C p E letter)).map _
  exact sublist_sum_le hsub

/-- The exact solver edge count is therefore bounded by the structural mass of
the raw constructor-by-constructor enumeration. -/
theorem edgeCount_le_raw_outMass
    (E : Listing C) (letter : S → P → Bool) :
    AdjacencyCost.edgeCount (adjacency C p E letter) ≤
      outMass C p letter (rawVertexList C p E letter) :=
  (edgeCount_le_vertexList_outMass C p E letter).trans
    (vertexList_outMass_le_raw C p E letter)

#print axioms rowEntries_le_outMass_indices
#print axioms edgeCount_le_vertexList_outMass
#print axioms vertexList_outMass_le_raw
#print axioms edgeCount_le_raw_outMass

end ACGFiniteEdgeSize
