import ACGFiniteGlobalEnumeration

/-!
Construction cost of the global vertex list and its shared atom cache.
The polynomial below is deliberately conservative; in particular a single
move list is bounded by the full joint-move volume. These bounds are for the
instrumented implementation and the explicitly priced Listing queries, NOT
for the old uninstrumented constructor or machine runtime.
-/
namespace ACGFiniteGlobalEnumerationCost

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteEnumerationSize
open ACGFiniteMoveVolume ACGFiniteListCost ACGFinitePreparationPrimitives
open ACGFiniteGlobalCostPrimitives ACGFiniteGlobalEnumeration
open ACGFiniteProgramSupportCost ACGFiniteAtomPreparationCost

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

/-- A state transition has at most two LIST entries, even before deduplication. -/
theorem supportLeafTimed_bounds (prep : ACGFiniteProgramSupportCost.Prices)
    (letter : S → P → Bool) (s : S) (q : ProgramState p) :
    (supportLeafTimed C p prep letter s q).2 ≤ programSupportBudget prep p.store.next + 10 ∧
    (supportLeafTimed C p prep letter s q).1.length ≤ 2 := by
  have hc := programSupportTimed_bound prep p q (letter s)
  have hl := programSupportList_length_le_two (p := p) q (letter s)
  constructor
  · simp only [supportLeafTimed, mapTimed_cost, programSupportTimed_value]
    omega
  · simpa only [supportLeafTimed_value, List.length_map] using hl

def supportStateBudget (B q : Nat) : Nat := 1 + (B + 20) * q
def supportFamilyBudget (B q s : Nat) : Nat :=
  1 + (supportStateBudget B q + 3 * (2 * q) + 4) * s

theorem supportStateTimed_bounds (prep : ACGFiniteProgramSupportCost.Prices)
    (letter : S → P → Bool) (qs : List (ProgramState p)) (s : S) :
    (supportStateTimed C p prep letter qs s).2 ≤
      supportStateBudget (programSupportBudget prep p.store.next) qs.length ∧
    (supportStateTimed C p prep letter qs s).1.length ≤ 2 * qs.length := by
  have h := flatMapTimed_bounds (supportLeafTimed C p prep letter s)
    (programSupportBudget prep p.store.next + 10) 2 qs
    (fun q _ => supportLeafTimed_bounds C p prep letter s q)
  simpa [supportStateTimed, supportStateBudget, Nat.add_assoc] using h

theorem supportFamilyTimed_bounds (prep : ACGFiniteProgramSupportCost.Prices)
    (E : Listing C) (letter : S → P → Bool) (qs : List (ProgramState p)) :
    (supportFamilyTimed C p prep E letter qs).2 ≤
      supportFamilyBudget (programSupportBudget prep p.store.next) qs.length E.states.length ∧
    (supportFamilyTimed C p prep E letter qs).1.length ≤ (2 * qs.length) * E.states.length :=
  flatMapTimed_bounds (supportStateTimed C p prep letter qs)
    (supportStateBudget (programSupportBudget prep p.store.next) qs.length)
    (2 * qs.length) E.states (fun s _ => supportStateTimed_bounds C p prep letter qs s)

-- Nested products deliberately retain their construction overhead at each level.
def choiceLeafBudget (a : AccessPrices) (M : Nat) : Nat :=
  2 + a.moveQuery + a.flipQuery + 4 * M
def choiceProgramBudget (a : AccessPrices) (M c : Nat) : Nat :=
  1 + (choiceLeafBudget a M + 3 * M + 4) * c
def choiceStateBudget (a : AccessPrices) (M c q : Nat) : Nat :=
  1 + (choiceProgramBudget a M c + 3 * (M * c) + 4) * q
def choiceFamilyBudget (a : AccessPrices) (M c q s : Nat) : Nat :=
  1 + (choiceStateBudget a M c q + 3 * (M * c * q) + 4) * s

theorem choiceLeafTimed_bounds (a : AccessPrices) (E : Listing C) (dual : Bool)
    (s : S) (q : ProgramState p) (A : CoalitionCode Agt) :
    (choiceLeafTimed C p a E dual s q A).2 ≤ choiceLeafBudget a (moveVolume C E) ∧
    (choiceLeafTimed C p a E dual s q A).1.length ≤ moveVolume C E := by
  have hb := listing_moves_le_volume C E A s
  have hd := listing_moves_le_volume C E (flipCoal A) s
  cases dual <;>
    simp only [choiceLeafTimed, Bool.false_eq_true, if_false, if_true,
      mapTimed_cost, mapTimed_value, List.length_map, choiceLeafBudget] <;>
    constructor <;> omega

theorem choiceProgramTimed_bounds (a : AccessPrices) (E : Listing C) (dual : Bool)
    (s : S) (q : ProgramState p) :
    (choiceProgramTimed C p a E dual s q).2 ≤
      choiceProgramBudget a (moveVolume C E) E.coalitions.length ∧
    (choiceProgramTimed C p a E dual s q).1.length ≤ moveVolume C E * E.coalitions.length :=
  flatMapTimed_bounds (choiceLeafTimed C p a E dual s q)
    (choiceLeafBudget a (moveVolume C E)) (moveVolume C E) E.coalitions
    (fun A _ => choiceLeafTimed_bounds C p a E dual s q A)

theorem choiceStateTimed_bounds (a : AccessPrices) (E : Listing C) (dual : Bool)
    (qs : List (ProgramState p)) (s : S) :
    (choiceStateTimed C p a E dual qs s).2 ≤
      choiceStateBudget a (moveVolume C E) E.coalitions.length qs.length ∧
    (choiceStateTimed C p a E dual qs s).1.length ≤
      moveVolume C E * E.coalitions.length * qs.length :=
  flatMapTimed_bounds (choiceProgramTimed C p a E dual s)
    (choiceProgramBudget a (moveVolume C E) E.coalitions.length)
    (moveVolume C E * E.coalitions.length) qs
    (fun q _ => choiceProgramTimed_bounds C p a E dual s q)

theorem choiceFamilyTimed_bounds (a : AccessPrices) (E : Listing C) (dual : Bool)
    (qs : List (ProgramState p)) :
    (choiceFamilyTimed C p a E dual qs).2 ≤
      choiceFamilyBudget a (moveVolume C E) E.coalitions.length qs.length E.states.length ∧
    (choiceFamilyTimed C p a E dual qs).1.length ≤
      moveVolume C E * E.coalitions.length * qs.length * E.states.length :=
  flatMapTimed_bounds (choiceStateTimed C p a E dual qs)
    (choiceStateBudget a (moveVolume C E) E.coalitions.length qs.length)
    (moveVolume C E * E.coalitions.length * qs.length) E.states
    (fun s _ => choiceStateTimed_bounds C p a E dual qs s)

/-- Upper INPUT length to final vertex deduplication, not deduplicated output size. -/
def rawSizeUpper (q atoms M c s : Nat) : Nat :=
  q * s + (2 * q) * s + atoms * s + (M * c * q) * s + (M * c * q) * s + 2

def rawBudget (B : Nat) (a : AccessPrices) (q atoms M c s : Nat) : Nat :=
  (1 + (5 + 7 * q) * s) + supportFamilyBudget B q s +
  (1 + (5 + 7 * atoms) * s) + choiceFamilyBudget a M c q s +
  choiceFamilyBudget a M c q s + 32 + 3 * rawSizeUpper q atoms M c s

theorem rawFamiliesTimed_bounds (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool)
    (qs : List (ProgramState p)) (atoms : List (ACGFiniteEnumeration.ExecAtom p)) :
    (rawFamiliesTimed C p prep a E letter qs atoms).2 ≤
      rawBudget (programSupportBudget prep p.store.next) a qs.length atoms.length
        (moveVolume C E) E.coalitions.length E.states.length ∧
    (rawFamiliesTimed C p prep a E letter qs atoms).1.length ≤
      rawSizeUpper qs.length atoms.length (moveVolume C E) E.coalitions.length E.states.length := by
  have hs := gridTimed_bounds E.states qs (fun s q => Vertex.state (q, s) : S → ProgramState p → Vertex C p)
  have hu := supportFamilyTimed_bounds C p prep E letter qs
  have ha := gridTimed_bounds E.states atoms (fun s x => Vertex.atom (s, x) : S → ACGFiniteEnumeration.ExecAtom p → Vertex C p)
  have hb := choiceFamilyTimed_bounds C p a E false qs
  have hd := choiceFamilyTimed_bounds C p a E true qs
  constructor
  · simp only [rawFamiliesTimed, flattenTimed_cost, List.length_cons, List.length_nil,
      ACGFiniteDirectIndexCost.ListIndex.rowMass, rawBudget, rawSizeUpper]
    omega
  · simp only [rawFamiliesTimed, flattenTimed_value, List.flatten_cons,
      List.flatten_nil, List.length_append, List.length_cons, List.length_nil, rawSizeUpper]
    omega

def atomsFromStatesBudget (q c : Nat) : Nat :=
  1 + ((3 + 13 * c) + 3 * (1 + 2 * c) + 4) * q

theorem atomsFromStatesTimed_bound (E : Listing C) (qs : List (ProgramState p)) :
    (atomsFromStatesTimed C p E qs).2 ≤ atomsFromStatesBudget qs.length E.coalitions.length :=
  flatMapTimed_bound (atomBlockTimed p E.coalitions)
    (3 + 13 * E.coalitions.length) (1 + 2 * E.coalitions.length) qs
    (fun q _ => atomBlockTimed_bound p E.coalitions q)
    (fun q _ => Nat.le_of_eq (atomBlockTimed_length p E.coalitions q))

/-- q = two polarities per stored pair; atoms = the FULL coalition universe. -/
def vertexBudget (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (r M c s : Nat) : Nat :=
  let q := 2 * r
  let atoms := q * (1 + 2 * c)
  (3 + 16 * r) + atomsFromStatesBudget q c +
    rawBudget (programSupportBudget prep r) a q atoms M c s +
    dedupBudget a.vertexEq (rawSizeUpper q atoms M c s) + 3

/-- No new semantic assumptions: the move bound is derived from Listing and CGS. -/
theorem prepareVerticesTimed_bound (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool) :
    (prepareVerticesTimed C p prep a E letter).2 ≤
      vertexBudget prep a p.store.next (moveVolume C E) E.coalitions.length E.states.length := by
  have hq := programStatesTimed_bound p
  have ha := atomsFromStatesTimed_bound C p E (programStateList p)
  have hr := rawFamiliesTimed_bounds C p prep a E letter (programStateList p) (atomCodeList C p E)
  have hd := (dedupTimed_bound a.vertexEq
    (rawFamiliesTimed C p prep a E letter (programStateList p) (atomCodeList C p E)).1).trans
      (dedupBudget_mono a.vertexEq hr.2)
  have hql : (programStateList p).length = 2 * p.store.next :=
    programStateList_length (p := p)
  have hal : (atomCodeList C p E).length =
      (2 * p.store.next) * (1 + 2 * E.coalitions.length) := by
    rw [atomCodeList_length C p E, hql]
  rw [hql] at ha
  rw [hql, hal] at hr hd
  simp only [prepareVerticesTimed, programStatesTimed_value, atomsFromStatesTimed_value,
    vertexBudget]
  omega

#print axioms supportLeafTimed_bounds
#print axioms supportStateTimed_bounds
#print axioms supportFamilyTimed_bounds
#print axioms choiceLeafTimed_bounds
#print axioms choiceProgramTimed_bounds
#print axioms choiceStateTimed_bounds
#print axioms choiceFamilyTimed_bounds
#print axioms rawFamiliesTimed_bounds
#print axioms atomsFromStatesTimed_bound
#print axioms prepareVerticesTimed_bound

end ACGFiniteGlobalEnumerationCost
