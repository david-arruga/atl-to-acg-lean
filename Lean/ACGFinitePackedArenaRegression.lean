import ACGFinitePackedArena
import ACGFiniteGlobalRowsRegression

/-!
# Examples of arena packing

The alternative Boolean labeling exercises the representation independently of the semantic
label-agreement hypothesis.
-/
namespace ACGFinitePackedArenaRegression

open ACGFiniteGlobalRowsRegression ACGFinitePackedArena

set_option maxRecDepth 10000

def built (b : Bool) :=
  prepareArenaTimed model program 1 prep access rowPrices listing (fun _ _ => b)

example : (built true).1.1 = 23 := by decide
example : (built true).1.2.arena.owner.toList.length = 23 := by decide
example : (built true).1.2.buchi.toList.length = 23 := by decide
example : (built true).1.2.arena.succ.toList.flatten.length = 40 := by decide
example : (built false).1.2.arena.succ.toList.flatten.length = 40 := by decide

/-- The solver reads the initial bit at index zero for this particular example. -/
theorem packed_true_decision :
    (BuchiSolver.Indexed.solveMask (built true).1.2.arena
      (built true).1.2.buchi)[0]? = some true := by decide +kernel

theorem packed_false_decision :
    (BuchiSolver.Indexed.solveMask (built false).1.2.arena
      (built false).1.2.buchi)[0]? = some false := by decide +kernel

theorem concrete_packing_bound :
    (built true).2 ≤ arenaBudget model program 1 prep access rowPrices listing
      (fun _ _ => true) :=
  prepareArenaTimed_bound model program 1 prep access rowPrices listing (fun _ _ => true)

#print axioms packed_true_decision
#print axioms packed_false_decision
#print axioms concrete_packing_bound

end ACGFinitePackedArenaRegression
