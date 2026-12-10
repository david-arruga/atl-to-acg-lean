import ACGFiniteEnumeration
import BuchiAttractorAdjacency

/-!
Executable indexing of the concrete finite ACG × CGS arena.

The duplicate-free `vertexList` is used directly as the numbering source.
An index is `Fin vertexList.length`, `vertexAt` decodes it by `List.get`, and
successor rows are built by scanning the finite index range and retaining
exactly the indices whose decoded vertices are local successors.

This module constructs `BuchiSolver.Worklist.Adjacency n`, its Büchi mask, and
proves indexed owner/edge/Büchi correspondence.  It does NOT yet identify the
winning regions of this closed executable arena with those of the full
Prop-valued semantic acceptance game, and it does NOT yet call `solveMask`.
-/
namespace ACGFiniteAdjacency

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

abbrev ArenaSize (E : Listing C) (letter : S → P → Bool) : Nat :=
  (vertexList C p E letter).length

abbrev VertexIndex (E : Listing C) (letter : S → P → Bool) :=
  Fin (ArenaSize C p E letter)

/-- Decode one solver index back to its concrete executable arena vertex. -/
def vertexAt (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) : Vertex C p :=
  (vertexList C p E letter).get i

@[simp] theorem vertexAt_mem (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    vertexAt C p E letter i ∈ vertexList C p E letter := by
  exact List.get_mem _ _

/-- Indexed outgoing row.  Scanning `Fin n` avoids any noncomputable conversion
from a `Finset` to an execution order. -/
def succRow (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) : List (VertexIndex C p E letter) :=
  (List.finRange (ArenaSize C p E letter)).filter fun j =>
    decide (vertexAt C p E letter j ∈
      successors C p letter (vertexAt C p E letter i))

@[simp] theorem mem_succRow (E : Listing C) (letter : S → P → Bool)
    (i j : VertexIndex C p E letter) :
    j ∈ succRow C p E letter i ↔
      vertexAt C p E letter j ∈
        successors C p letter (vertexAt C p E letter i) := by
  simp [succRow]

theorem succRow_nodup (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (succRow C p E letter i).Nodup := by
  exact (List.nodup_finRange _).filter _

theorem succRow_nonempty (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    ∃ j, j ∈ succRow C p E letter i := by
  obtain ⟨w, hw⟩ := successors_nonempty C p letter (vertexAt C p E letter i)
  have hwList : w ∈ vertexList C p E letter :=
    successors_mem_vertexList C p E letter hw
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hwList
  refine ⟨j, (mem_succRow C p E letter i j).2 ?_⟩
  change (vertexList C p E letter).get j ∈
    successors C p letter (vertexAt C p E letter i)
  rw [hj]
  exact hw

/-- Solver owner vector: `true` means Accept owns the vertex. -/
def ownerVector (E : Listing C) (letter : S → P → Bool) :
    Vector Bool (ArenaSize C p E letter) :=
  Vector.ofFn fun i => ownerAcc C p (vertexAt C p E letter i)

/-- Solver successor-vector representation. -/
def successorVector (E : Listing C) (letter : S → P → Bool) :
    Vector (List (VertexIndex C p E letter)) (ArenaSize C p E letter) :=
  Vector.ofFn fun i => succRow C p E letter i

/-- The executable finite arena in the exact adjacency format consumed by the
verified FIFO/counter attractor and indexed Büchi solver. -/
def adjacency (E : Listing C) (letter : S → P → Bool) :
    BuchiSolver.Worklist.Adjacency (ArenaSize C p E letter) where
  owner := ownerVector C p E letter
  succ := successorVector C p E letter
  nodup := by
    intro i
    simpa [successorVector] using succRow_nodup C p E letter i
  total := by
    intro i
    simpa [successorVector] using succRow_nonempty C p E letter i

/-- Indexed Büchi mask consumed by `solveMask`. -/
def buchiVector (E : Listing C) (letter : S → P → Bool) :
    Vector Bool (ArenaSize C p E letter) :=
  Vector.ofFn fun i => buchiBit C p (vertexAt C p E letter i)

@[simp] theorem adjacency_owner (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (adjacency C p E letter).owner[i.val] =
      ownerAcc C p (vertexAt C p E letter i) := by
  simp [adjacency, ownerVector]

@[simp] theorem mem_adjacency_succ (E : Listing C) (letter : S → P → Bool)
    (i j : VertexIndex C p E letter) :
    j ∈ (adjacency C p E letter).succ[i.val] ↔
      vertexAt C p E letter j ∈
        successors C p letter (vertexAt C p E letter i) := by
  simpa [adjacency, successorVector] using mem_succRow C p E letter i j

@[simp] theorem toArena_owner (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (adjacency C p E letter).toArena.owner i =
      ownerAcc C p (vertexAt C p E letter i) := by
  simp [BuchiSolver.Worklist.Adjacency.toArena]

@[simp] theorem mem_toArena_succ (E : Listing C) (letter : S → P → Bool)
    (i j : VertexIndex C p E letter) :
    j ∈ (adjacency C p E letter).toArena.succ i ↔
      vertexAt C p E letter j ∈
        successors C p letter (vertexAt C p E letter i) := by
  simp [BuchiSolver.Worklist.Adjacency.toArena]

@[simp] theorem buchiVector_get (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (buchiVector C p E letter)[i.val] =
      buchiBit C p (vertexAt C p E letter i) := by
  simp [buchiVector]

/-- Owner bits on indexed vertices agree with the existing semantic ACG arena. -/
theorem indexed_owner_correct (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (adjacency C p E letter).toArena.owner i = true ↔
      (acgArena C (programACG decodeCoal flipCoal p)).V_acc
        (decodeVertex C p (vertexAt C p E letter i)) := by
  rw [toArena_owner]
  exact ownerAcc_correct C p (vertexAt C p E letter i)

/-- The indexed Büchi bit is exactly the semantic ACG Büchi predicate. -/
theorem indexed_buchi_correct (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (buchiVector C p E letter)[i.val] = true ↔
      acgBuchiSet (programACG decodeCoal flipCoal p)
        (decodeVertex C p (vertexAt C p E letter i)) := by
  rw [buchiVector_get]
  exact buchiBit_correct C p (vertexAt C p E letter i)

/-- Every indexed executable edge decodes to an edge of the already-existing
semantic ACG acceptance arena, under the Boolean-letter compatibility contract. -/
theorem indexed_edge_sound (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    {i j : VertexIndex C p E letter}
    (hij : j ∈ (adjacency C p E letter).toArena.succ i) :
    acgE C (programACG decodeCoal flipCoal p)
      (decodeVertex C p (vertexAt C p E letter i))
      (decodeVertex C p (vertexAt C p E letter j)) := by
  apply successor_sound C p letter hletter
  exact (mem_toArena_succ C p E letter i j).1 hij

#print axioms vertexAt_mem
#print axioms mem_succRow
#print axioms succRow_nodup
#print axioms succRow_nonempty
#print axioms adjacency_owner
#print axioms mem_toArena_succ
#print axioms indexed_owner_correct
#print axioms indexed_buchi_correct
#print axioms indexed_edge_sound

end ACGFiniteAdjacency
