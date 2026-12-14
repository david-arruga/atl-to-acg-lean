import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Prod

/-!
# Concurrent game structures

Legal joint actions determine successors. Coalition moves constrain a joint action, while
strategies choose a move after each nonempty history of states.
-/

open Classical
variable (P Agt S : Type)
/-- A legal action of agent `a` at state `s`, numbered from one. -/
def Move (num_moves : Agt → S → Nat) (a : Agt) (s : S) :=
  { m : Nat // 1 ≤ m ∧ m ≤ num_moves a s }

#check Move

/-- A joint decision assigns one legal action to each agent at the current state. -/
def JointDecision (num_moves : Agt → S → Nat) (s : S) :=
  ∀ (a : Agt), Move Agt S num_moves a s

#check JointDecision

/-- A concurrent game structure with a total transition function on legal joint decisions. -/
structure CGS (P Agt S : Type) where
  s0 : S
  labeling : S → P → Prop
  num_moves : Agt → S → Nat
  num_moves_pos : ∀ (a : Agt) (s : S), num_moves a s ≥ 1
  tau : (s : S) → JointDecision Agt S num_moves s → S

#check CGS

/-- The compilation theorem assumes finitely many propositions and a finite nonempty agent
type. The state space may be infinite. -/
def CGS.InThesisScope {P Agt S : Type} (_C : CGS P Agt S) : Prop :=
  Finite P ∧ Finite Agt ∧ Nonempty Agt

variable {P Agt S : Type} (C : CGS P Agt S)

/-- A successor is the target of some legal joint decision. -/
def IsSuccessor (s s' : S) : Prop :=
  ∃ (d : JointDecision Agt S C.num_moves s), C.tau s d = s'

#check IsSuccessor

/-- A choice of legal actions for the members of coalition `A` at state `s`. -/
def CoalitionMove (A : Agt → Prop) (s : S) :=
  ∀ (a : Agt), A a → Move Agt S C.num_moves a s

#check CoalitionMove

/-- Restrict a joint decision to the agents in `A`. -/
def restrictJoint (s : S) (d : JointDecision Agt S C.num_moves s) (A : Agt → Prop) : CoalitionMove C A s :=
  fun a _ => d a

#check restrictJoint

/-- Combine the moves of a coalition and its complement into a joint decision. -/
noncomputable def combineMoves (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s)
    (muAc : CoalitionMove C (fun a => ¬ A a) s) : JointDecision Agt S C.num_moves s :=
  fun a => @dite _ (A a) (Classical.propDecidable (A a))
    (fun h => muA a h)
    (fun h => muAc a h)

#check combineMoves

/-- A state is a possible outcome if some joint decision extending the coalition move leads
to it. -/
def moveOutcome (A : Agt → Prop) (s : S) (muA : CoalitionMove C A s) (s' : S) : Prop :=
  ∃ (d : JointDecision Agt S C.num_moves s), restrictJoint C s d A = muA ∧ C.tau s d = s'

#check moveOutcome

/-- Action 1 is legal at every state and supplies a default choice. -/
def defaultMove (a : Agt) (s : S) : Move Agt S C.num_moves a s :=
  ⟨1, Nat.le.refl, C.num_moves_pos a s⟩

def defaultJointDecision (s : S) : JointDecision Agt S C.num_moves s :=
  fun a => defaultMove C a s

def defaultCoalitionMove (A : Agt → Prop) (s : S) : CoalitionMove C A s :=
  restrictJoint C s (defaultJointDecision C s) A

theorem restrict_combine_left (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s)
    (muAc : CoalitionMove C (fun a => ¬ A a) s) :
    restrictJoint C s (combineMoves C A s muA muAc) A = muA := by
  funext a ha
  simp [restrictJoint, combineMoves, ha]

theorem restrict_combine_right (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s)
    (muAc : CoalitionMove C (fun a => ¬ A a) s) :
    restrictJoint C s (combineMoves C A s muA muAc) (fun a => ¬ A a) = muAc := by
  funext a ha
  simp [restrictJoint, combineMoves, ha]

theorem combine_restrictions (A : Agt → Prop) (s : S)
    (d : JointDecision Agt S C.num_moves s) :
    combineMoves C A s (restrictJoint C s d A)
      (restrictJoint C s d (fun a => ¬ A a)) = d := by
  funext a
  by_cases ha : A a
  · simp [combineMoves, restrictJoint, ha]
  · simp [combineMoves, restrictJoint, ha]

/-- Every coalition move extends to a legal joint decision. -/
theorem coalitionMove_has_extension (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s) :
    ∃ d : JointDecision Agt S C.num_moves s, restrictJoint C s d A = muA := by
  let muAc := defaultCoalitionMove C (fun a => ¬ A a) s
  exact ⟨combineMoves C A s muA muAc, restrict_combine_left C A s muA muAc⟩

/-- Varying the complementary move yields exactly the outcomes of a coalition move. -/
theorem moveOutcome_iff_complement (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s) (s' : S) :
    moveOutcome C A s muA s' ↔
      ∃ muAc : CoalitionMove C (fun a => ¬ A a) s,
        C.tau s (combineMoves C A s muA muAc) = s' := by
  constructor
  · intro h
    rcases h with ⟨d, hd, ht⟩
    refine ⟨restrictJoint C s d (fun a => ¬ A a), ?_⟩
    rw [← hd, combine_restrictions C A s d]
    exact ht
  · intro h
    rcases h with ⟨muAc, ht⟩
    exact ⟨combineMoves C A s muA muAc,
      restrict_combine_left C A s muA muAc, ht⟩

theorem moveOutcome_nonempty (A : Agt → Prop) (s : S)
    (muA : CoalitionMove C A s) :
    ∃ s', moveOutcome C A s muA s' := by
  rcases coalitionMove_has_extension C A s muA with ⟨d, hd⟩
  exact ⟨C.tau s d, d, hd, rfl⟩

theorem successor_exists (s : S) : ∃ s', IsSuccessor C s s' :=
  ⟨C.tau s (defaultJointDecision C s), defaultJointDecision C s, rfl⟩

/-- Local move sets are finite independently of the size of the state space. -/
theorem finite_local_moves (a : Agt) (s : S) :
    Finite (Move Agt S C.num_moves a s) := by
  apply Finite.of_injective
    (fun m : Move Agt S C.num_moves a s =>
      (⟨m.val, Nat.lt_succ_of_le m.property.2⟩ : Fin (C.num_moves a s + 1)))
  intro m k h
  apply Subtype.ext
  exact congrArg Fin.val h

/-- Finitely many agents with finite local moves have finitely many coalition moves. -/
theorem finite_coalition_moves [Finite Agt] (A : Agt → Prop) (s : S) :
    Finite (CoalitionMove C A s) := by
  letI (a : Agt) : Finite (Move Agt S C.num_moves a s) := finite_local_moves C a s
  letI : Finite (JointDecision Agt S C.num_moves s) := by
    unfold JointDecision
    infer_instance
  apply Finite.of_injective (fun mu : CoalitionMove C A s =>
    combineMoves C A s mu (defaultCoalitionMove C (fun a => ¬ A a) s))
  intro mu nu h
  have hr := congrArg (fun d => restrictJoint C s d A) h
  simpa only [restrict_combine_left] using hr

#print axioms finite_local_moves
#print axioms finite_coalition_moves

/-- The empty coalition has a unique move. -/
theorem emptyCoalitionMove_unique (s : S)
    (mu nu : CoalitionMove C (fun _ => False) s) : mu = nu := by
  funext a h
  exact False.elim h

theorem emptyCoalition_outcome_iff (s s' : S)
    (mu : CoalitionMove C (fun _ => False) s) :
    moveOutcome C (fun _ => False) s mu s' ↔ IsSuccessor C s s' := by
  constructor
  · rintro ⟨d, _, ht⟩
    exact ⟨d, ht⟩
  · rintro ⟨d, ht⟩
    exact ⟨d, emptyCoalitionMove_unique C s _ _, ht⟩

/-- A move by the grand coalition determines a unique successor. -/
theorem fullCoalition_outcome_iff (s s' : S)
    (mu : CoalitionMove C (fun _ => True) s) :
    moveOutcome C (fun _ => True) s mu s' ↔
      C.tau s (fun a => mu a True.intro) = s' := by
  constructor
  · rintro ⟨d, hd, ht⟩
    have heq : d = (fun a => mu a True.intro) := by
      funext a
      exact congrFun (congrFun hd a) True.intro
    rw [← heq]
    exact ht
  · intro ht
    exact ⟨(fun a => mu a True.intro), rfl, ht⟩

/-- A strategy assigns each nonempty state history a legal coalition move at its last state. -/
def Strategy (A : Agt → Prop) :=
  (h : List S) → (h_nonempty : h ≠ []) → CoalitionMove C A (h.getLast h_nonempty)

#check Strategy

/-- A countermove selects a possible successor for each move by the coalition. -/
def CounterMove (A : Agt → Prop) (s : S) :=
  { f : CoalitionMove C A s → S // ∀ (muA : CoalitionMove C A s), moveOutcome C A s muA (f muA) }

#check CounterMove

/-- A counterstrategy assigns a countermove to each nonempty state history. -/
def CounterStrategy (A : Agt → Prop) :=
  (h : List S) → (h_nonempty : h ≠ []) → CounterMove C A (h.getLast h_nonempty)

#check CounterStrategy

/-- The possible outcomes of a countermove form its image. -/
def counterMoveOutcome (A : Agt → Prop) (s : S) (muc : CounterMove C A s) (s' : S) : Prop :=
  ∃ (muA : CoalitionMove C A s), muc.val muA = s'

#check counterMoveOutcome

/-- Coalition duality (Goranko and van Drimmelen): the coalition can force `Z` exactly when
no countermove forces its complement. -/
theorem goranko_van_drimmelen (A : Agt → Prop) (s : S) (Z : S → Prop) :
  (∃ (muA : CoalitionMove C A s), ∀ (s' : S), moveOutcome C A s muA s' → Z s') ↔
  ¬(∃ (muc : CounterMove C A s), ∀ (s' : S), counterMoveOutcome C A s muc s' → ¬ Z s') := by
  constructor
  · rintro ⟨muA, hgood⟩ ⟨muc, hbad⟩
    exact hbad (muc.val muA) ⟨muA, rfl⟩
      (hgood (muc.val muA) (muc.property muA))
  · intro hNoCounter
    apply Classical.byContradiction
    intro hNoGood
    have bad : ∀ muA : CoalitionMove C A s,
        ∃ s', moveOutcome C A s muA s' ∧ ¬ Z s' := by
      intro muA
      apply Classical.byContradiction
      intro hNoBad
      apply hNoGood
      refine ⟨muA, ?_⟩
      intro s' hs
      apply Classical.byContradiction
      intro hn
      exact hNoBad ⟨s', hs, hn⟩
    let f : CoalitionMove C A s → S := fun muA => Classical.choose (bad muA)
    have hf : ∀ muA, moveOutcome C A s muA (f muA) :=
      fun muA => (Classical.choose_spec (bad muA)).1
    let muc : CounterMove C A s := ⟨f, hf⟩
    apply hNoCounter
    refine ⟨muc, ?_⟩
    intro s' hs
    rcases hs with ⟨muA, heq⟩
    change f muA = s' at heq
    rw [← heq]
    exact (Classical.choose_spec (bad muA)).2

#check goranko_van_drimmelen

#print axioms goranko_van_drimmelen
#print axioms moveOutcome_iff_complement
#print axioms fullCoalition_outcome_iff

/-! ### The power plant model -/
inductive PlantProp
  | safe | start_p | operational | efficient_p | underpowered_p | danger_p | emergency

inductive PlantAgt
  | Reactor | Valve

inductive PlantState
  | start | efficient | underpowered | danger | shutdown

open PlantProp PlantAgt PlantState

/-- Proposition labels of the power plant states. -/
def plantLabeling : PlantState → PlantProp → Prop
  | start, safe => True
  | start, start_p => True
  | efficient, safe => True
  | efficient, operational => True
  | efficient, efficient_p => True
  | underpowered, safe => True
  | underpowered, operational => True
  | underpowered, underpowered_p => True
  | danger, operational => True
  | danger, danger_p => True
  | shutdown, emergency => True
  | _, _ => False

/-- Each agent has two actions at every state. -/
def plantMoves (_ : PlantAgt) (_ : PlantState) : Nat := 2

theorem plantMoves_pos (a : PlantAgt) (s : PlantState) : plantMoves a s ≥ 1 :=
  Nat.le.step Nat.le.refl

/-- The joint action of the reactor and valve determines the next plant state. -/
def plantTau (s : PlantState) (d : JointDecision PlantAgt PlantState plantMoves s) : PlantState :=
  let r_move := (d Reactor).val
  let v_move := (d Valve).val
  match s, r_move, v_move with
  | start, 1, 2 => efficient
  | start, _, _ => start
  | efficient, 1, 1 => efficient
  | efficient, 1, 2 => danger
  | efficient, 2, _ => underpowered
  | underpowered, 1, 1 => underpowered
  | underpowered, 1, 2 => efficient
  | underpowered, 2, _ => start
  | danger, 1, 2 => shutdown
  | danger, 1, 1 => danger
  | danger, 2, 2 => efficient
  | danger, 2, 1 => underpowered
  | shutdown, _, _ => start
  | _, _, _ => start -- Unreachable for legal action numbers.

#check plantTau

/-- The power plant starts in `start`. -/
def PowerPlantCGS : CGS PlantProp PlantAgt PlantState where
  s0 := start
  labeling := plantLabeling
  num_moves := plantMoves
  num_moves_pos := plantMoves_pos
  tau := plantTau

/-- Heating with the valve locked can take the plant from `start` to `efficient`. -/
theorem heat_lock_triggers_efficient : IsSuccessor PowerPlantCGS start efficient := by
  let d : JointDecision PlantAgt PlantState plantMoves start := fun a =>
    match a with
    | Reactor => ⟨1, And.intro Nat.le.refl (Nat.le.step Nat.le.refl)⟩
    | Valve   => ⟨2, And.intro (Nat.le.step Nat.le.refl) Nat.le.refl⟩

  exact ⟨d, rfl⟩

/-- Evaluate one plant transition for reactor action `r` and valve action `v`, both in the
range 1–2. -/
def simularPaso (s : PlantState) (r v : Nat)
    (hr : 1 ≤ r ∧ r ≤ 2 := by decide)
    (hv : 1 ≤ v ∧ v ≤ 2 := by decide) : PlantState :=
  PowerPlantCGS.tau s (fun a => match a with
    | Reactor => ⟨r, hr⟩
    | Valve   => ⟨v, hv⟩)

/-! ### Sample transitions -/

-- Heating with the valve locked reaches `efficient`.
#reduce simularPaso start 1 2

-- Repeating the same action from `efficient` reaches `danger`.
#reduce simularPaso efficient 1 2

-- Cooling with the valve open reaches `underpowered`.
#reduce simularPaso danger 2 1

-- Every joint decision from `shutdown` returns to `start`.
#reduce simularPaso shutdown 2 1
