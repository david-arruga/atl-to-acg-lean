import BuchiSolverIndexed
import ACGFiniteAcceptTransport
import ACGFiniteRejectWinning

/-!
End-to-end bridge between the executable indexed Büchi solver and semantic ACG
acceptance at an arbitrary decoded arena index.

This module deliberately stops one step before the ATL initial-state theorem:
it connects the solver bit to the semantic ACG winning region.  The final ATL
pipeline can then compose this result with the existing compiler-correctness
and initial-state lemmas.
-/
namespace ACGFiniteSolverCorrectness

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteStrategyTransport
open ACGFiniteAcceptTransport ACGFiniteRejectWinning

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

abbrev FinArena (E : Listing C) (letter : S → P → Bool) :
    Arena (VertexIndex C p E letter) :=
  (adjacency C p E letter).toArena.toArena

noncomputable abbrev SemGame : Game (ACGGamePos C (ProgramState p)) :=
  acgAcceptanceGame C (programACG decodeCoal flipCoal p)

abbrev decodeIndex (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) : ACGGamePos C (ProgramState p) :=
  decodeVertex C p (vertexAt C p E letter i)

/-- The executable solver bit at any concrete indexed arena vertex is true
exactly when the corresponding semantic ACG game position is Accept-winning. -/
theorem solveMask_true_iff_semantic_accept
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (i : VertexIndex C p E letter) :
    (BuchiSolver.Indexed.solveMask (adjacency C p E letter)
      (buchiVector C p E letter))[i.val] = true ↔
      WinningRegionAcc (SemGame C p) (decodeIndex C p E letter i) := by
  constructor
  · intro htrue
    have hfin : WinningRegionAcc
        (buchiGame (FinArena C p E letter)
          (fun j => j ∈ BuchiSolver.Worklist.maskSet (buchiVector C p E letter))) i :=
      ((BuchiSolver.Indexed.solveMask_regions
        (adjacency C p E letter) (buchiVector C p E letter) i).1).1 htrue
    obtain ⟨sigma, hsigma⟩ := hfin
    exact finite_accept_implies_semantic C p E letter hletter i sigma hsigma
  · intro hsem
    cases hbit : (BuchiSolver.Indexed.solveMask (adjacency C p E letter)
      (buchiVector C p E letter))[i.val] with
    | false =>
        have hfinRej : WinningRegionRej
            (buchiGame (FinArena C p E letter)
              (fun j => j ∈ BuchiSolver.Worklist.maskSet
                (buchiVector C p E letter))) i :=
          ((BuchiSolver.Indexed.solveMask_regions
            (adjacency C p E letter) (buchiVector C p E letter) i).2).1 hbit
        obtain ⟨tau, htau⟩ := hfinRej
        exact False.elim
          ((finite_reject_implies_not_semantic_accept
            C p E letter hletter i tau htau) hsem)
    | true => rfl

#print axioms solveMask_true_iff_semantic_accept

end ACGFiniteSolverCorrectness
