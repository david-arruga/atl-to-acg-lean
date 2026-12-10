import ACGFiniteProgramSupportCost

/-!
Generate atomCodeList from the compiled Program and the explicit Listing.
The program-state enumeration is constructed, not provided as a completed list.
The coalition listing remains an INPUT under the existing Listing contract.
This does not generate its 2^|Agt| masks or enumerate coalition moves.

All output constructors and list traversals carry abstract record charges.
Payloads are shared, not copied bit by bit. Output order equals the previous
full atom universe, without silently switching to the smaller used-atom arena.
-/
namespace ACGFiniteAtomPreparationCost

open ATLExecutable ACGExecutableTransition ACGFiniteEnumeration
open ACGFiniteListCost ACGFinitePreparationPrimitives

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

def programStatesTimed : List (ProgramState p) × Nat :=
  let is := finRangeTimed p.store.next
  let qs := flatMapTimed (fun i => ([(i, false), (i, true)], 3)) is.1
  (qs.1, is.2 + qs.2 + 1)

@[simp] theorem programStatesTimed_value :
    (programStatesTimed p).1 = programStateList p := by
  simp [programStatesTimed, programStateList]

theorem programStatesTimed_bound :
    (programStatesTimed p).2 ≤ 3 + 16 * p.store.next := by
  have h := flatMapTimed_bound
    (fun i : Fin p.store.next => ([(i, false), (i, true)], 3)) 3 2
    (finRangeTimed p.store.next).1 (by intro _ _; omega) (by intro _ _; simp)
  simp only [finRangeTimed_value, List.length_finRange] at h
  simp only [programStatesTimed, finRangeTimed_cost, finRangeTimed_value]
  omega

/-- Two strategic atoms for every supplied mask, and one silent atom. -/
def atomBlockTimed (coalitions : List (CoalitionCode Agt)) (q : ProgramState p) :
    List (ACGFiniteEnumeration.ExecAtom p) × Nat :=
  let cs := flatMapTimed (fun A => ([Atom.box q A, Atom.diamond q A], 3)) coalitions
  (Atom.silent q :: cs.1, cs.2 + 2)

@[simp] theorem atomBlockTimed_value (coalitions : List (CoalitionCode Agt))
    (q : ProgramState p) :
    (atomBlockTimed p coalitions q).1 =
      Atom.silent q :: coalitions.flatMap (fun A => [Atom.box q A, Atom.diamond q A]) := by
  simp [atomBlockTimed]

theorem atomBlockTimed_length (coalitions : List (CoalitionCode Agt)) (q : ProgramState p) :
    (atomBlockTimed p coalitions q).1.length = 1 + 2 * coalitions.length := by
  simp [atomBlockTimed_value, List.length_flatMap, Nat.mul_comm, Nat.add_comm]

theorem atomBlockTimed_bound (coalitions : List (CoalitionCode Agt)) (q : ProgramState p) :
    (atomBlockTimed p coalitions q).2 ≤ 3 + 13 * coalitions.length := by
  have h := flatMapTimed_bound
    (fun A : CoalitionCode Agt => ([Atom.box q A, Atom.diamond q A], 3)) 3 2 coalitions
    (by intro _ _; omega) (by intro _ _; simp)
  simp only [atomBlockTimed]
  omega

/-- Generate the canonical state list, then every atom block from those states. -/
def atomCodeTimed (E : Listing C) : List (ACGFiniteEnumeration.ExecAtom p) × Nat :=
  let qs := programStatesTimed p
  let atoms := flatMapTimed (atomBlockTimed p E.coalitions) qs.1
  (atoms.1, qs.2 + atoms.2 + 1)

@[simp] theorem atomCodeTimed_value (E : Listing C) :
    (atomCodeTimed C p E).1 = atomCodeList C p E := by
  simp [atomCodeTimed, atomCodeList]

/-- r is the number of stored polarity pairs; c is the supplied mask count. -/
def atomBudget (r c : Nat) : Nat := 5 + 36 * r + 38 * r * c

theorem atomCodeTimed_bound (E : Listing C) :
    (atomCodeTimed C p E).2 ≤ atomBudget p.store.next E.coalitions.length := by
  have hq := programStatesTimed_bound p
  have ha := flatMapTimed_bound (atomBlockTimed p E.coalitions)
    (3 + 13 * E.coalitions.length) (1 + 2 * E.coalitions.length)
    (programStatesTimed p).1
    (fun q _ => atomBlockTimed_bound p E.coalitions q)
    (fun q _ => Nat.le_of_eq (atomBlockTimed_length p E.coalitions q))
  have hl : (programStatesTimed p).1.length = 2 * p.store.next := by
    rw [programStatesTimed_value]
    simp [programStateList, List.length_flatMap, Nat.mul_comm]
  rw [hl] at ha
  simp only [atomCodeTimed, atomBudget]
  nlinarith

#print axioms programStatesTimed_value
#print axioms programStatesTimed_bound
#print axioms atomBlockTimed_value
#print axioms atomBlockTimed_length
#print axioms atomBlockTimed_bound
#print axioms atomCodeTimed_value
#print axioms atomCodeTimed_bound

end ACGFiniteAtomPreparationCost
