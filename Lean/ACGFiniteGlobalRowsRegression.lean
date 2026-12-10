import ACGFiniteGlobalRowsCost

/-!
Kernel-checked concrete regressions for the complete new vertex/row pipeline.
One state, one agent, one local action, both coalition masks. No solver is
executed here and these examples do not replace the generic correctness proofs.
-/
namespace ACGFiniteGlobalRowsRegression

open ATLExecutable ACGFiniteMoves ACGFiniteEnumeration ACGFiniteGlobalRowsCost
open ACGFiniteGlobalEnumeration

def model : CGS Unit Unit Unit where
  s0 := ()
  labeling := fun _ _ => True
  num_moves := fun _ _ => 1
  num_moves_pos := by intros; omega
  tau := fun _ _ => ()

def onlyMove (A : CoalitionCode Unit) (s : Unit) : CoalitionMoveCode model A s :=
  fun _ => ⟨0, Nat.zero_lt_one⟩

def listing : Listing model where
  states := [()]
  states_nodup := by simp
  states_complete := by intro s; cases s; simp
  coalitions := [fun _ => false, fun _ => true]
  coalitions_nodup := by simp [funext_iff]
  coalitions_complete := by
    intro A
    cases h : A () with
    | false =>
        apply List.mem_cons.mpr
        left
        funext u
        cases u
        exact h
    | true =>
        apply List.mem_cons.mpr
        right
        apply List.mem_cons.mpr
        left
        funext u
        cases u
        exact h
  moves := fun A s => [onlyMove A s]
  moves_nodup := by intro A s; exact List.nodup_singleton _
  moves_complete := by
    intro A s mu
    apply List.mem_singleton.mpr
    funext a
    apply Fin.ext
    have h := (mu a).isLt
    change (mu a).val < 1 at h
    change (mu a).val = 0
    omega

def program : Program Unit (CoalitionCode Unit) := compileInput (.prop ())
def prep : ACGFiniteProgramSupportCost.Prices := ⟨1, 1, 1, 1, 1⟩
def access : AccessPrices := ⟨1, 1, 1⟩
def rowPrices : ACGFiniteDirectRowCost.Prices := ⟨1, 1, 1, 1⟩

def generated (letter : Bool) :=
  prepareIndexedRowsTimed model program 1 prep access rowPrices listing (fun _ _ => letter)

example : (generated true).1.vertices.length = 23 := by decide
example : (generated true).1.rows.length = 23 := by decide
example : (generated true).1.rows.flatten.length = 40 := by decide
example : (generated false).1.vertices.length = 23 := by decide
example : (generated false).1.rows.flatten.length = 40 := by decide
example : (generated true).1.rows.all (fun xs => xs.all (fun j => j < 23)) = true := by decide

/-- The generic theorem also specializes to this fully explicit input. -/
theorem concrete_certificate :
    (generated true).2 ≤ globalRowsBudget model program 1 prep access rowPrices listing
      (fun _ _ => true) :=
  prepareIndexedRowsTimed_bound model program 1 prep access rowPrices listing (fun _ _ => true)

#print axioms concrete_certificate

end ACGFiniteGlobalRowsRegression
