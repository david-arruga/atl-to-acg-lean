import ACGFiniteInitialIndex
import ACGFiniteATLSolverCost

/-!
Joint logical-correctness + solver-cost certificate for the same instrumented
indexed Büchi run.

Scope: the adjacency and Büchi vector are already materialized.  Arena
construction, abstract coalition encoding, and front-end compilation runtime
are not included in the solver counter proved here.
-/
namespace ACGFiniteATLDecisionCertificate

open ATLExecutable ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFinitePipeline ACGFiniteInitialIndex
open ACGFiniteATLSolverCost

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- The value component of the timed solver has the same initial decision bit
as the already verified untimed solver. -/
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

/-- Same timed run, same input: logical decision correctness and the explicit
solver-only cost bound are certified together. -/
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
