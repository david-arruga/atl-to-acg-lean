import ACGFiniteDirectSuccessors
import ACGFiniteEdgeLocal
import BuchiAttractorAdjacency

/-!
Direct indexed adjacency from executable structural successor lists.

Each structural successor is looked up in the already duplicate-free
`vertexList`; unlike `ACGFiniteAdjacency.succRow`, no scan over all possible
destination indices is performed.  This module establishes edge-set
correctness only.  Runtime instrumentation of `idxOf` and list construction is
separate.
-/
namespace ACGFiniteDirectAdjacency

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration
open ACGFiniteAdjacency ACGFiniteDirectSuccessors

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Executable inverse lookup into the canonical solver vertex list. -/
def vertexIndexOf
    (E : Listing C) (letter : S → P → Bool)
    (w : Vertex C p) (hw : w ∈ vertexList C p E letter) :
    VertexIndex C p E letter :=
  ⟨(vertexList C p E letter).idxOf w,
    List.idxOf_lt_length_iff.mpr hw⟩

@[simp] theorem vertexAt_vertexIndexOf
    (E : Listing C) (letter : S → P → Bool)
    (w : Vertex C p) (hw : w ∈ vertexList C p E letter) :
    vertexAt C p E letter (vertexIndexOf C p E letter w hw) = w := by
  unfold vertexAt vertexIndexOf
  exact List.idxOf_get (List.idxOf_lt_length_iff.mpr hw)

@[simp] theorem vertexIndexOf_vertexAt
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    vertexIndexOf C p E letter (vertexAt C p E letter i)
      (vertexAt_mem C p E letter i) = i := by
  apply ACGFiniteEdgeLocal.vertexAt_injective C p E letter
  exact vertexAt_vertexIndexOf C p E letter
    (vertexAt C p E letter i) (vertexAt_mem C p E letter i)

/-- Direct outgoing row: enumerate actual structural successors, then look up
their solver indices. -/
def directSuccRow
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) : List (VertexIndex C p E letter) :=
  (successorList C p E letter (vertexAt C p E letter i)).attach.map fun wh =>
    vertexIndexOf C p E letter wh.1
      (successorList_closed C p E letter wh.2)

@[simp] theorem mem_directSuccRow_iff
    (E : Listing C) (letter : S → P → Bool)
    (i j : VertexIndex C p E letter) :
    j ∈ directSuccRow C p E letter i ↔
      vertexAt C p E letter j ∈
        successors C p letter (vertexAt C p E letter i) := by
  constructor
  · intro hj
    rcases List.mem_map.mp hj with ⟨wh, hwh, rfl⟩
    rw [vertexAt_vertexIndexOf]
    exact (mem_successorList_iff C p E letter _ _).1 wh.2
  · intro hj
    have hs :
        vertexAt C p E letter j ∈
          successorList C p E letter (vertexAt C p E letter i) :=
      (mem_successorList_iff C p E letter _ _).2 hj
    apply List.mem_map.mpr
    let wh :
        {w // w ∈ successorList C p E letter (vertexAt C p E letter i)} :=
      ⟨vertexAt C p E letter j, hs⟩
    refine ⟨wh, ?_, ?_⟩
    · exact List.mem_attach _ _
    · simpa [wh] using (vertexIndexOf_vertexAt C p E letter j).symm

theorem directSuccRow_nodup
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (directSuccRow C p E letter i).Nodup := by
  apply List.Nodup.map
  · intro a b hab
    apply Subtype.ext
    have h := congrArg (vertexAt C p E letter) hab
    simpa using h
  · exact (successorList_nodup C p E letter
      (vertexAt C p E letter i)).attach

theorem directSuccRow_nonempty
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    ∃ j, j ∈ directSuccRow C p E letter i := by
  obtain ⟨w, hw⟩ :=
    successors_nonempty C p letter (vertexAt C p E letter i)
  have hwList :
      w ∈ successorList C p E letter (vertexAt C p E letter i) :=
    (mem_successorList_iff C p E letter _ _).2 hw
  let j := vertexIndexOf C p E letter w
    (successorList_closed C p E letter hwList)
  refine ⟨j, (mem_directSuccRow_iff C p E letter i j).2 ?_⟩
  simpa [j] using hw

def directSuccessorVector
    (E : Listing C) (letter : S → P → Bool) :
    Vector (List (VertexIndex C p E letter)) (ArenaSize C p E letter) :=
  Vector.ofFn fun i => directSuccRow C p E letter i

/-- Adjacency with the same vertex numbering/owners as the verified arena, but
rows are generated from actual structural successors rather than destination
scans. -/
def directAdjacency
    (E : Listing C) (letter : S → P → Bool) :
    BuchiSolver.Worklist.Adjacency (ArenaSize C p E letter) where
  owner := ownerVector C p E letter
  succ := directSuccessorVector C p E letter
  nodup := by
    intro i
    simpa [directSuccessorVector] using
      directSuccRow_nodup C p E letter i
  total := by
    intro i
    simpa [directSuccessorVector] using
      directSuccRow_nonempty C p E letter i

@[simp] theorem directAdjacency_owner
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (directAdjacency C p E letter).owner[i.val] =
      ownerAcc C p (vertexAt C p E letter i) := by
  simp [directAdjacency, ownerVector]

@[simp] theorem mem_directAdjacency_succ
    (E : Listing C) (letter : S → P → Bool)
    (i j : VertexIndex C p E letter) :
    j ∈ (directAdjacency C p E letter).succ[i.val] ↔
      vertexAt C p E letter j ∈
        successors C p letter (vertexAt C p E letter i) := by
  simpa [directAdjacency, directSuccessorVector] using
    mem_directSuccRow_iff C p E letter i j

#print axioms vertexAt_vertexIndexOf
#print axioms vertexIndexOf_vertexAt
#print axioms mem_directSuccRow_iff
#print axioms directSuccRow_nodup
#print axioms directSuccRow_nonempty
#print axioms mem_directAdjacency_succ

end ACGFiniteDirectAdjacency
