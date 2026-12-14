import ACGFiniteInitialIndex
import ACGFiniteATLSolverCost

/-!
# Decision and solver cost

The initial Boolean and cost refer to one indexed Büchi execution. The input already
contains the adjacency rows and Büchi mask.
-/
namespace ACGFiniteATLDecisionCertificate

open ATLExecutable ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFinitePipeline ACGFiniteInitialIndex
open ACGFiniteATLSolverCost

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- The value component of the timed solver has the same initial decision bit
as the verified untimed solver. -/
theorem atl_solveMaskTimed_iff_models
    (f : ATLForm P Agt)
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    ((BuchiSolver.Indexed.Cost.solveMaskTimed
      (adjacency C (encodedProgram f) E letter)
      (buchiVector C (encodedProgram f) E letter)).1)[
        (initialIndex C (encodedProgram f) E letter).val] = true ↔
      models C C.s0 f := by
  rw [BuchiSolver.Indexed.Cost.solveMaskTimed_value]
  exact atl_solveMask_iff_models C f E letter hletter

/-- Correctness of the initial decision bit and a solver-only bound for the same execution. -/
theorem atl_timed_solver_certificate
    (f : ATLForm P Agt)
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a) :
    (((BuchiSolver.Indexed.Cost.solveMaskTimed
        (adjacency C (encodedProgram f) E letter)
        (buchiVector C (encodedProgram f) E letter)).1)[
          (initialIndex C (encodedProgram f) E letter).val] = true ↔
        models C C.s0 f) ∧
    (BuchiSolver.Indexed.Cost.solveMaskTimed
        (adjacency C (encodedProgram f) E letter)
        (buchiVector C (encodedProgram f) E letter)).2 ≤
      600 * ((8 * atlArenaVolumeUpper C f E + 2) *
        (19 * atlArenaVolumeUpper C f E + 2)) := by
  constructor
  · exact atl_solveMaskTimed_iff_models C f E letter hletter
  · simpa [encodedProgram] using
      solveMaskTimed_atl_bound C f E letter

#print axioms atl_solveMaskTimed_iff_models
#print axioms atl_timed_solver_certificate

end ACGFiniteATLDecisionCertificate
