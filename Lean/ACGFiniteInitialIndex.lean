import ACGFinitePipeline

/-!
Executable lookup of the concrete initial solver index.

For a concrete executable `Program`, the initial solver position is obtained by
`idxOf` in the already verified duplicate-free `vertexList`.  The lookup uses
the executable program state `initialState p` directly; it does not depend on
the noncomputable semantic transition function of `programACG`.

The generic correctness theorem below is therefore executable-facing and
contains no existential or `Classical.choose` for the initial position.

The final ATL theorem is a logical specialization through `encodedProgram`.
That specialization inherits the deliberately noncomputable abstract encoding
of predicate-valued ATL coalitions; this is kept distinct from computability of
the concrete finite-program index lookup itself.
-/
namespace ACGFiniteInitialIndex

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFinitePipeline

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- The executable arena vertex corresponding to the program/CGS initial state.
`programACG` has this same state as its semantic `q0`, but we deliberately use
the executable `initialState p` here. -/
abbrev initialVertex (p : Program P (CoalitionCode Agt)) : Vertex C p :=
  Vertex.state (initialState p, C.s0)

@[simp] theorem initialVertex_mem
    (p : Program P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    initialVertex C p ∈ vertexList C p E letter := by
  simp [initialVertex]

/-- Concrete executable initial index in the canonical `vertexList`. -/
def initialIndex
    (p : Program P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    VertexIndex C p E letter :=
  ⟨(vertexList C p E letter).idxOf (initialVertex C p),
    List.idxOf_lt_length_iff.mpr (initialVertex_mem C p E letter)⟩

@[simp] theorem vertexAt_initialIndex
    (p : Program P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    vertexAt C p E letter (initialIndex C p E letter) = initialVertex C p := by
  unfold vertexAt initialIndex
  exact List.idxOf_get (List.idxOf_lt_length_iff.mpr
    (initialVertex_mem C p E letter))

/-- For any concrete compiled program, the solver bit at the executable initial
index is true exactly when that program ACG accepts the CGS. -/
theorem solveMask_initialIndex_iff_accepts
    (p : Program P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (BuchiSolver.Indexed.solveMask
      (adjacency C p E letter)
      (buchiVector C p E letter))[(initialIndex C p E letter).val] = true ↔
      AcceptsCGS C (programACG decodeCoal flipCoal p) := by
  apply solveMask_initial_state_iff_accepts C p E letter hletter
    (initialIndex C p E letter)
  simpa [initialVertex, programACG] using
    (vertexAt_initialIndex C p E letter)

/-- Logical ATL specialization of the concrete-program theorem: the solver bit
at the concrete initial index is true iff the original ATL formula holds at the
CGS initial state.  `encodedProgram` itself is noncomputable because it encodes
abstract predicate-valued coalitions; the index lookup above remains concrete
for any supplied `Program`. -/
theorem atl_solveMask_iff_models
    (f : ATLForm P Agt)
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (BuchiSolver.Indexed.solveMask
      (adjacency C (encodedProgram f) E letter)
      (buchiVector C (encodedProgram f) E letter))[(initialIndex C (encodedProgram f) E letter).val] = true ↔
      models C C.s0 f := by
  apply atl_solveMask_initial_iff_models C f E letter hletter
    (initialIndex C (encodedProgram f) E letter)
  simpa [initialVertex, programACG] using
    (vertexAt_initialIndex C (encodedProgram f) E letter)

#print axioms initialVertex_mem
#print axioms vertexAt_initialIndex
#print axioms solveMask_initialIndex_iff_accepts
#print axioms atl_solveMask_iff_models

end ACGFiniteInitialIndex
