import ACGFiniteAtomPreparationCost

/-!
Two genuine compositions: program-support preparation -> state row, and atom
universe preparation -> support row. Computed lists feed the previous RowJob
runner; counters are added. E, Program, source vertex payloads and letter are
still supplied inputs. This is not the complete vertex/job/arena constructor.
-/
namespace ACGFiniteLocalRowPreparationCost

open ATLExecutable ACGFiniteEnumeration ACGFiniteArena ACGFiniteDirectSuccessors
open ACGFiniteDirectRowCost ACGFiniteProgramSupportCost ACGFiniteAtomPreparationCost

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

def stateRowTimed (prep : ACGFiniteProgramSupportCost.Prices)
    (row : ACGFiniteDirectRowCost.Prices) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) : List (Vertex C p) × Nat :=
  let h := programSupportTimed prep p q (letter s)
  let r := runJobTimed C p row (.state s h.1)
  (r.1, h.2 + r.2 + 1)

@[simp] theorem stateRowTimed_value (prep : ACGFiniteProgramSupportCost.Prices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) :
    (stateRowTimed C p prep row letter q s).1 =
      successorList C p E letter (.state (q, s)) := by
  simp only [stateRowTimed, programSupportTimed_value]
  exact runJobTimed_jobOf C p row E letter (.state (q, s))

theorem stateRowTimed_bound (prep : ACGFiniteProgramSupportCost.Prices)
    (row : ACGFiniteDirectRowCost.Prices) (letter : S → P → Bool)
    (q : ProgramState p) (s : S) :
    (stateRowTimed C p prep row letter q s).2 ≤
      programSupportBudget prep p.store.next +
        jobBudget C p row (.state s (programSupportList p q (letter s))) + 1 := by
  have hp := programSupportTimed_bound prep p q (letter s)
  have hr := runJobTimed_bound C p row (.state s (programSupportList p q (letter s)))
  simp only [stateRowTimed, programSupportTimed_value]
  omega

def supportRowTimed (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (s : S) (H : Finset (ACGFiniteArena.ExecAtom p)) :
    List (Vertex C p) × Nat :=
  let a := atomCodeTimed C p E
  let r := runJobTimed C p row (.support s H a.1)
  (r.1, a.2 + r.2 + 1)

@[simp] theorem supportRowTimed_value (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) (s : S)
    (H : Finset (ACGFiniteArena.ExecAtom p)) :
    (supportRowTimed C p row E s H).1 = successorList C p E letter (.support (s, H)) := by
  simp only [supportRowTimed, atomCodeTimed_value]
  exact runJobTimed_jobOf C p row E letter (.support (s, H))

theorem supportRowTimed_bound (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (s : S) (H : Finset (ACGFiniteArena.ExecAtom p)) :
    (supportRowTimed C p row E s H).2 ≤
      atomBudget p.store.next E.coalitions.length +
        jobBudget C p row (.support s H (atomCodeList C p E)) + 1 := by
  have ha := atomCodeTimed_bound C p E
  have hr := runJobTimed_bound C p row (.support s H (atomCodeList C p E))
  simp only [supportRowTimed, atomCodeTimed_value]
  omega

namespace Regression

def prices : ACGFiniteProgramSupportCost.Prices := ⟨1, 1, 1, 1, 1⟩
def literalProgram : Program Nat (CoalitionCode (Fin 1)) := compileInput (.prop 0)

example : (programSupportTimed prices literalProgram (initialState literalProgram)
    (fun _ => true)).1 = [∅] := by decide
example : (programSupportTimed prices literalProgram (initialState literalProgram)
    (fun _ => false)).1 = [] := by decide
example : (programStatesTimed literalProgram).1.map (fun q => (q.1.val, q.2)) =
    [(0, false), (0, true)] := by decide

end Regression

#print axioms stateRowTimed_value
#print axioms stateRowTimed_bound
#print axioms supportRowTimed_value
#print axioms supportRowTimed_bound

end ACGFiniteLocalRowPreparationCost
