import ACGFiniteInputDecision
import ACGFiniteGlobalRowsRegression

/-!
# Finite decision examples

The examples exercise the complete decision procedure, including the lookup of the initial
configuration.
-/
namespace ACGFiniteInputDecisionRegression

open ATLExecutable ACGFiniteGlobalRowsRegression ACGFiniteProgramDecision
open ACGFiniteInputDecision

set_option maxRecDepth 10000

def literal (b : Bool) : Bool × Nat :=
  decideInputTimed model (.prop ()) 1 prep access rowPrices listing (fun _ _ => b)

theorem literal_true : (literal true).1 = true := by decide +kernel

theorem literal_false : (literal false).1 = false := by decide +kernel

/-- The root of X p is not the first stored pair: its actual initial index is
searched, not hard-coded as zero. This exercises preparation and lookup only. -/
def nextProgram : Program Unit (CoalitionCode Unit) :=
  compileInput (.ax (fun _ => false) (.prop ()))

theorem next_initial_index :
    (preparePointedTimed model nextProgram 1 prep access rowPrices listing
      (fun _ _ => true)).1.2.initial.val = 2 := by decide +kernel

/-- Specialization of the universal full-cost theorem, not an estimate obtained
by sampling the runtime of this example. -/
theorem concrete_full_bound :
    (literal true).2 ≤ inputDecisionBudget model (.prop ()) 1 prep access rowPrices listing
      (fun _ _ => true) :=
  decideInputTimed_bound model (.prop ()) 1 prep access rowPrices listing (fun _ _ => true)

#print axioms literal_true
#print axioms literal_false
#print axioms next_initial_index
#print axioms concrete_full_bound

end ACGFiniteInputDecisionRegression
