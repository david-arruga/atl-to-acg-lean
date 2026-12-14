import CGS
/-!
# Alternating-time temporal logic

Satisfaction quantifies over all paths compatible with a coalition strategy. The
continuation lemmas preserve the full state history across temporal steps.
-/

open Classical

variable {P Agt S : Type}

/-! ### Paths, histories and strategy outcomes -/

/-- An infinite path is a sequence of states. -/
abbrev Path (S : Type) := Nat → S

/-- The prefix of a path from time zero through time `n`, inclusive. -/
def pathHistory (lambda : Path S) (n : Nat) : List S :=
  (List.range (n + 1)).map lambda

/-- Each history contains the initial state. -/
theorem history_not_empty (lambda : Path S) (n : Nat) : pathHistory lambda n ≠ [] := by
  simp [pathHistory]

/-- The prefix through time `n` contains exactly `n + 1` states. -/
@[simp] theorem pathHistory_length (lambda : Path S) (n : Nat) :
    (pathHistory lambda n).length = n + 1 := by
  simp [pathHistory]

/-- The initial history is a singleton. -/
@[simp] theorem pathHistory_zero (lambda : Path S) :
    pathHistory lambda 0 = [lambda 0] := by
  simp [pathHistory, List.range_succ]

/-- Advancing one step appends the next state to the history. -/
theorem pathHistory_succ (lambda : Path S) (n : Nat) :
    pathHistory lambda (n + 1) = pathHistory lambda n ++ [lambda (n + 1)] := by
  simp only [pathHistory, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- The last state of the history through time `n` is the state at time `n`, independently of
the nonemptiness proof. -/
@[simp] theorem pathHistory_getLast (lambda : Path S) (n : Nat)
    (hne : pathHistory lambda n ≠ []) :
    (pathHistory lambda n).getLast hne = lambda n := by
  cases n with
  | zero => simp [pathHistory_zero]
  | succ n => simp [pathHistory_succ]

/-- The state at position `j` in the history agrees with the path at time `j`. -/
theorem pathHistory_getElem (lambda : Path S) (n j : Nat)
    (hj : j < (pathHistory lambda n).length) :
    (pathHistory lambda n)[j] = lambda j := by
  simp [pathHistory]

/-- A path is an outcome of the strategy if it starts at the designated state and each step
is compatible with the move chosen from the entire history so far. -/
def out_paths (C : CGS P Agt S) (A : Agt → Prop) (s : S) (F_A : Strategy C A) (lambda : Path S) : Prop :=
  lambda 0 = s ∧
  ∀ (i : Nat),
    moveOutcome C A
      ((pathHistory lambda i).getLast (history_not_empty lambda i))
      (F_A (pathHistory lambda i) (history_not_empty lambda i))
      (lambda (i + 1))

/-- Each step of a strategy outcome is a legal CGS transition. -/
theorem out_paths_isSuccessor (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) (lambda : Path S)
    (hout : out_paths C A s F_A lambda) (i : Nat) :
    IsSuccessor C (lambda i) (lambda (i + 1)) := by
  rcases hout.2 i with ⟨d, _, ht⟩
  have hs : IsSuccessor C
      ((pathHistory lambda i).getLast (history_not_empty lambda i))
      (lambda (i + 1)) := ⟨d, ht⟩
  simpa only [pathHistory_getLast] using hs

/-- A strategy must prescribe a legal move even on histories that are not computations. -/
def defaultStrategy (C : CGS P Agt S) (A : Agt → Prop) : Strategy C A :=
  fun h hne => defaultCoalitionMove C A (h.getLast hne)

/-- Choose an allowed successor after a nonempty history. -/
noncomputable def strategyNext (C : CGS P Agt S) (A : Agt → Prop)
    (F_A : Strategy C A) (h : List S) (hne : h ≠ []) : S :=
  Classical.choose (moveOutcome_nonempty C A (h.getLast hne) (F_A h hne))

theorem strategyNext_spec (C : CGS P Agt S) (A : Agt → Prop)
    (F_A : Strategy C A) (h : List S) (hne : h ≠ []) :
    moveOutcome C A (h.getLast hne) (F_A h hne)
      (strategyNext C A F_A h hne) :=
  Classical.choose_spec (moveOutcome_nonempty C A (h.getLast hne) (F_A h hne))

/-- Compatible prefixes constructed recursively, without assuming that the state space is
finite. -/
noncomputable def strategyHistory (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) : Nat → {h : List S // h ≠ []}
  | 0 => ⟨[s], by simp⟩
  | n + 1 =>
      let h := strategyHistory C A s F_A n
      ⟨h.val ++ [strategyNext C A F_A h.val h.property], by simp⟩

/-- The path obtained from the last state of each successive prefix. -/
noncomputable def strategyPath (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) : Path S :=
  fun n => (strategyHistory C A s F_A n).val.getLast
    (strategyHistory C A s F_A n).property

theorem strategyPath_history (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) (n : Nat) :
    pathHistory (strategyPath C A s F_A) n =
      (strategyHistory C A s F_A n).val := by
  induction n with
  | zero => simp [pathHistory_zero, strategyPath, strategyHistory]
  | succ n ih =>
      rw [pathHistory_succ, ih]
      simp [strategyPath, strategyHistory]

theorem strategyPath_is_outcome (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) :
    out_paths C A s F_A (strategyPath C A s F_A) := by
  constructor
  · rfl
  · intro i
    have hnext : strategyPath C A s F_A (i + 1) =
        strategyNext C A F_A (strategyHistory C A s F_A i).val
          (strategyHistory C A s F_A i).property := by
      simp [strategyPath, strategyHistory]
    rw [hnext]
    have htransport : ∀ (h : List S) (hne : h ≠ []),
        h = (strategyHistory C A s F_A i).val →
        moveOutcome C A (h.getLast hne) (F_A h hne)
          (strategyNext C A F_A (strategyHistory C A s F_A i).val
            (strategyHistory C A s F_A i).property) := by
      intro h hne heq
      subst h
      exact strategyNext_spec C A F_A (strategyHistory C A s F_A i).val
        (strategyHistory C A s F_A i).property
    exact htransport (pathHistory (strategyPath C A s F_A) i)
      (history_not_empty (strategyPath C A s F_A) i)
      (strategyPath_history C A s F_A i)

/-- Every legal strategy has an outcome. -/
theorem out_paths_nonempty (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F_A : Strategy C A) :
    ∃ lambda : Path S, out_paths C A s F_A lambda :=
  ⟨strategyPath C A s F_A, strategyPath_is_outcome C A s F_A⟩

#print axioms out_paths_nonempty

/-! ### Strategy continuations -/

/-- One step allowed after a history, with the current state given explicitly. -/
def strategyAllows (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (h : List S) (hne : h ≠ []) (t : S) : Prop :=
  moveOutcome C A (h.getLast hne) (F h hne) t

/-- Transport an allowed move along an equality of histories. -/
theorem strategyAllows_congr (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) {h k : List S} (hh : h ≠ []) (hk : k ≠ [])
    (heq : h = k) (t : S) :
    strategyAllows C A F h hh t ↔ strategyAllows C A F k hk t := by
  subst k
  rfl

/-- Prepend a state to an infinite path. -/
def prependPath (s : S) (lambda : Path S) : Path S
  | 0 => s
  | n + 1 => lambda n

/-- The suffix after the first step. -/
def tailPath (lambda : Path S) : Path S := fun n => lambda (n + 1)

theorem pathHistory_prepend (s : S) (lambda : Path S) (n : Nat) :
    pathHistory (prependPath s lambda) (n + 1) = s :: pathHistory lambda n := by
  induction n with
  | zero => simp [pathHistory_succ, pathHistory_zero, prependPath]
  | succ n ih =>
      rw [pathHistory_succ, ih, pathHistory_succ]
      rfl

/-- The continuation remembers the preceding state when choosing subsequent moves. -/
def strategyAfter (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) : Strategy C A :=
  fun h hne =>
    (List.getLast_cons hne) ▸ F (s :: h) (by simp)

theorem strategyAfter_allows (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) (h : List S) (hne : h ≠ []) (t : S) :
    strategyAllows C A (strategyAfter C A F s) h hne t ↔
      strategyAllows C A F (s :: h) (by simp) t := by
  cases h with
  | nil => exact False.elim (hne rfl)
  | cons a hs => rfl

/-- Path compatibility decomposes into a legal first step and a compatible continuation. -/
theorem out_paths_prepend_iff (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) (lambda : Path S) :
    out_paths C A s F (prependPath s lambda) ↔
      moveOutcome C A s (F [s] (by simp)) (lambda 0) ∧
      out_paths C A (lambda 0) (strategyAfter C A F s) lambda := by
  have hzero :
      strategyAllows C A F (pathHistory (prependPath s lambda) 0)
        (history_not_empty _ _) (lambda 0) ↔
      moveOutcome C A s (F [s] (by simp)) (lambda 0) :=
    strategyAllows_congr C A F (history_not_empty _ _) (by simp)
      (pathHistory_zero (prependPath s lambda)) (lambda 0)
  have hstep (n : Nat) :
      strategyAllows C A F (pathHistory (prependPath s lambda) (n + 1))
        (history_not_empty _ _) (lambda (n + 1)) ↔
      strategyAllows C A (strategyAfter C A F s) (pathHistory lambda n)
        (history_not_empty _ _) (lambda (n + 1)) :=
    (strategyAllows_congr C A F (history_not_empty _ _) (by simp)
      (pathHistory_prepend s lambda n) (lambda (n + 1))).trans
      (strategyAfter_allows C A F s (pathHistory lambda n)
        (history_not_empty _ _) (lambda (n + 1))).symm
  constructor
  · intro hout
    refine ⟨hzero.mp (hout.2 0), rfl, ?_⟩
    intro n
    exact (hstep n).mp (hout.2 (n + 1))
  · rintro ⟨hfirst, htail⟩
    refine ⟨rfl, ?_⟩
    intro n
    cases n with
    | zero => exact hzero.mpr hfirst
    | succ n => exact (hstep n).mpr (htail.2 n)

theorem out_paths_first (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) (lambda : Path S)
    (hout : out_paths C A s F lambda) :
    moveOutcome C A s (F [s] (by simp)) (lambda 1) := by
  have heq : pathHistory lambda 0 = [s] := by
    rw [pathHistory_zero, hout.1]
  exact (strategyAllows_congr C A F (history_not_empty _ _) (by simp)
    heq (lambda 1)).mp (hout.2 0)

/-- The tail of an outcome follows the continuation that remembers the first state. -/
theorem out_paths_tail (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s : S) (lambda : Path S)
    (hout : out_paths C A s F lambda) :
    out_paths C A (lambda 1) (strategyAfter C A F s) (tailPath lambda) := by
  have heq : prependPath s (tailPath lambda) = lambda := by
    funext n
    cases n with
    | zero => exact hout.1.symm
    | succ n => rfl
  have hp : out_paths C A s F (prependPath s (tailPath lambda)) := by
    rw [heq]
    exact hout
  exact ((out_paths_prepend_iff C A F s (tailPath lambda)).mp hp).2

/-- Every allowed first step extends to an infinite outcome of the same strategy. -/
theorem out_paths_extend_first (C : CGS P Agt S) (A : Agt → Prop)
    (F : Strategy C A) (s t : S)
    (hfirst : moveOutcome C A s (F [s] (by simp)) t) :
    ∃ lambda : Path S, out_paths C A s F lambda ∧ lambda 1 = t := by
  obtain ⟨lambda, hout⟩ := out_paths_nonempty C A t (strategyAfter C A F s)
  refine ⟨prependPath s lambda, ?_, hout.1⟩
  apply (out_paths_prepend_iff C A F s lambda).mpr
  constructor
  · simpa only [hout.1] using hfirst
  · simpa only [hout.1] using hout

/-- Extend an initial move to a total strategy using a legal default on other histories. -/
noncomputable def strategyWithInitialMove (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (mu : CoalitionMove C A s) : Strategy C A := by
  intro h hne
  by_cases heq : h = [s]
  · subst h
    exact mu
  · exact defaultCoalitionMove C A (h.getLast hne)

theorem strategyWithInitialMove_at_start (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (mu : CoalitionMove C A s) :
    strategyWithInitialMove C A s mu [s] (by simp) = mu := by
  simp [strategyWithInitialMove]

#print axioms out_paths_prepend_iff
#print axioms out_paths_tail
#print axioms out_paths_extend_first

/-! ### Syntax -/

/-- The inductive syntax of alternating-time temporal logic. -/
inductive ATLForm (P Agt : Type)
  | top  : ATLForm P Agt
  | bot  : ATLForm P Agt
  | prop : P → ATLForm P Agt
  | neg  : ATLForm P Agt → ATLForm P Agt
  | or   : ATLForm P Agt → ATLForm P Agt → ATLForm P Agt
  | ax   : (Agt → Prop) → ATLForm P Agt → ATLForm P Agt
  | ag   : (Agt → Prop) → ATLForm P Agt → ATLForm P Agt
  | au   : (Agt → Prop) → ATLForm P Agt → ATLForm P Agt → ATLForm P Agt

/-! ### Satisfaction -/

/-- Satisfaction of an ATL formula at a state of a concurrent game structure. -/
def models (C : CGS P Agt S) (s : S) : ATLForm P Agt → Prop
  | ATLForm.top    => True
  | ATLForm.bot    => False
  | ATLForm.prop p => C.labeling s p
  | ATLForm.neg f  => ¬ models C s f
  | ATLForm.or f g => models C s f ∨ models C s g

  -- ⟨⟨A⟩⟩ X φ
  | ATLForm.ax A f =>
      ∃ (muA : CoalitionMove C A s),
        ∀ (s' : S), moveOutcome C A s muA s' → models C s' f

  -- ⟨⟨A⟩⟩ G φ
  | ATLForm.ag A f =>
      ∃ (F_A : Strategy C A),
        ∀ (lambda : Path S), out_paths C A s F_A lambda →
          ∀ (i : Nat), models C (lambda i) f

  -- ⟨⟨A⟩⟩ φ U ψ
  | ATLForm.au A f g =>
      ∃ (F_A : Strategy C A),
        ∀ (lambda : Path S), out_paths C A s F_A lambda →
          ∃ (i : Nat), models C (lambda i) g ∧
            ∀ (j : Nat), j < i → models C (lambda j) f

/-- The move and strategy formulations of strategic next are equivalent. -/
theorem models_ax_iff_strategy (C : CGS P Agt S) (s : S)
    (A : Agt → Prop) (f : ATLForm P Agt) :
    models C s (ATLForm.ax A f) ↔
      ∃ F : Strategy C A, ∀ lambda : Path S,
        out_paths C A s F lambda → models C (lambda 1) f := by
  constructor
  · rintro ⟨mu, hmu⟩
    refine ⟨strategyWithInitialMove C A s mu, ?_⟩
    intro lambda hout
    apply hmu (lambda 1)
    have hfirst := out_paths_first C A (strategyWithInitialMove C A s mu)
      s lambda hout
    rw [strategyWithInitialMove_at_start] at hfirst
    exact hfirst
  · rintro ⟨F, hF⟩
    refine ⟨F [s] (by simp), ?_⟩
    intro t ht
    obtain ⟨lambda, hout, hlast⟩ := out_paths_extend_first C A F s t ht
    rw [← hlast]
    exact hF lambda hout

#print axioms models_ax_iff_strategy

/-- Satisfaction notation for a model, state and formula. -/
notation "(" C ", " s ")" " ⊨ " f => models C s f

/-! ### Derived operators and strategic duals -/

/-- Conjunction defined by De Morgan's law. -/
def ATLForm.and (f g : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.neg (ATLForm.or (ATLForm.neg f) (ATLForm.neg g))

/-- Strategic eventuality as strong until with a true left operand. -/
def ATLForm.af (A : Agt → Prop) (f : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.au A ATLForm.top f

/-- Dual next is the negation of strategic next applied to the negated operand. -/
def dual_ax (A : Agt → Prop) (f : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.neg (ATLForm.ax A (ATLForm.neg f))

/-- Dual globally is the negation of strategic eventuality applied to the negated operand. -/
def dual_ag (A : Agt → Prop) (f : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.neg (ATLForm.af A (ATLForm.neg f))

/-- Dual eventually is the negation of strategic globally applied to the negated operand. -/
def dual_af (A : Agt → Prop) (f : ATLForm P Agt) : ATLForm P Agt :=
  ATLForm.neg (ATLForm.ag A (ATLForm.neg f))

/-! ### Complementary coalitions and duality -/

/-- The agents outside coalition `A`. -/
def complement (A : Agt → Prop) : Agt → Prop :=
  fun a => ¬ A a

/-- If a coalition can enforce a property at the next state, its complement cannot enforce
the negation. -/
theorem enforce_implies_cannot_avoid (C : CGS P Agt S) (s : S)
    (A : Agt → Prop) (f : ATLForm P Agt) :
    ((C, s) ⊨ ATLForm.ax A f) → ((C, s) ⊨ dual_ax (complement A) f) := by
  intro h
  rcases h with ⟨muA, hgood⟩
  change ¬ (∃ muAc : CoalitionMove C (complement A) s,
    ∀ s', moveOutcome C (complement A) s muAc s' → ¬ models C s' f)
  rintro ⟨muAc, hbad⟩
  let d := combineMoves C A s muA muAc
  have hleft : moveOutcome C A s muA (C.tau s d) :=
    ⟨d, restrict_combine_left C A s muA muAc, rfl⟩
  have hright : moveOutcome C (complement A) s muAc (C.tau s d) :=
    ⟨d, restrict_combine_right C A s muA muAc, rfl⟩
  exact hbad (C.tau s d) hright (hgood (C.tau s d) hleft)

/-- Dual next allows a response depending on the move of coalition `A`. -/
theorem models_dual_ax_iff_counterMove (C : CGS P Agt S) (s : S)
    (A : Agt → Prop) (f : ATLForm P Agt) :
    models C s (dual_ax A f) ↔
      ∃ muc : CounterMove C A s,
        ∀ s', counterMoveOutcome C A s muc s' → models C s' f := by
  simpa only [dual_ax, models, not_not] using
    (not_congr (goranko_van_drimmelen C A s (fun t => ¬ models C t f)))

#print axioms history_not_empty
#print axioms pathHistory_getLast
#print axioms out_paths_isSuccessor
#print axioms enforce_implies_cannot_avoid
#print axioms models_dual_ax_iff_counterMove

/-! ### Normalized negation -/

/-- Negate a formula by dualizing the Boolean cases and retaining explicit strategic
negations. -/
def sim : ATLForm P Agt → ATLForm P Agt
  | ATLForm.top      => ATLForm.bot
  | ATLForm.bot      => ATLForm.top
  | ATLForm.prop p   => ATLForm.neg (ATLForm.prop p)
  | ATLForm.neg f    => f
  | ATLForm.or f g   => ATLForm.and (sim f) (sim g)
  | ATLForm.ax A f   => ATLForm.neg (ATLForm.ax A f)
  | ATLForm.ag A f   => ATLForm.neg (ATLForm.ag A f)
  | ATLForm.au A f g => ATLForm.neg (ATLForm.au A f g)

/-! ### Power plant formulas and strategies -/

/-- The singleton coalition controlling the valve. -/
def isValve (a : PlantAgt) : Prop := a = PlantAgt.Valve

/-- The singleton coalition controlling the reactor. -/
def isReactor (a : PlantAgt) : Prop := a = PlantAgt.Reactor

/-- The requirement that the valve can maintain safety. -/
def formula_valve_safe : ATLForm PlantProp PlantAgt :=
  ATLForm.ag isValve (ATLForm.prop PlantProp.safe)

/-- The valve chooses action 1 at every history. -/
noncomputable def strat_valve_move1 : Strategy PowerPlantCGS isValve :=
  fun hist h_nonempty a ha =>
    if h_eq : a = PlantAgt.Valve then
      ⟨1, ⟨Nat.le_refl 1, PowerPlantCGS.num_moves_pos a (hist.getLast h_nonempty)⟩⟩
    else
      False.elim (h_eq ha)

/-- The requirement that the reactor can maintain the implication from danger to safety. -/
def formula_reactor_recovery : ATLForm PlantProp PlantAgt :=
  ATLForm.ag isReactor (
    ATLForm.or
      (ATLForm.neg (ATLForm.prop PlantProp.danger_p))
      (ATLForm.prop PlantProp.safe)
  )

/-- The reactor chooses action 2 at every history. -/
noncomputable def strat_reactor_move2 : Strategy PowerPlantCGS isReactor :=
  fun _ _ a ha =>
    if h_eq : a = PlantAgt.Reactor then
      ⟨2, ⟨Nat.le_succ_of_le (Nat.le_refl 1), Nat.le_refl 2⟩⟩
    else
      False.elim (h_eq ha)

/-- The negation of the valve's ability to prevent efficiency forever. -/
def formula_valve_cannot_block_efficient : ATLForm PlantProp PlantAgt :=
  ATLForm.neg (ATLForm.ag isValve (ATLForm.neg (ATLForm.prop PlantProp.efficient_p)))

/-- A dual global requirement on the reactor and the efficiency label. -/
def formula_dual_reactor_efficient : ATLForm PlantProp PlantAgt :=
  dual_ag isReactor (ATLForm.neg (ATLForm.prop PlantProp.efficient_p))

-- Type checks for the example satisfaction statements; these are not proofs of the formulas.

#check (PowerPlantCGS, PlantState.start) ⊨ formula_valve_safe
#check (PowerPlantCGS, PlantState.start) ⊨ formula_reactor_recovery
#check (PowerPlantCGS, PlantState.start) ⊨ formula_valve_cannot_block_efficient
#check (PowerPlantCGS, PlantState.start) ⊨ formula_dual_reactor_efficient

/-! ### Closure rules -/

/-- Inductive membership in the closure generated by the rules below. -/
inductive InClosure {P Agt : Type} : ATLForm P Agt → ATLForm P Agt → Prop
  | self (phi : ATLForm P Agt) : InClosure phi phi

  -- Immediate operands of negation and derived conjunction.
  | sub_neg {phi psi : ATLForm P Agt} : InClosure phi (ATLForm.neg psi) → InClosure phi psi
  | sub_and_left {phi f g : ATLForm P Agt} : InClosure phi (ATLForm.and f g) → InClosure phi f
  | sub_and_right {phi f g : ATLForm P Agt} : InClosure phi (ATLForm.and f g) → InClosure phi g

  | next_neg {phi A psi} :
      InClosure phi (ATLForm.ax A psi) →
      InClosure phi (ATLForm.neg (ATLForm.ax A psi))

  | box_pos {phi A psi} :
      InClosure phi (ATLForm.neg (ATLForm.ag A psi)) →
      InClosure phi (ATLForm.ag A psi)

  | until_neg {phi A f g} :
      InClosure phi (ATLForm.au A f g) →
      InClosure phi (ATLForm.neg (ATLForm.au A f g))

  -- Retain the next-step continuation of the positive until formula.
  | until_next {phi A f g} :
      InClosure phi (ATLForm.neg (ATLForm.au A f g)) →
      InClosure phi (ATLForm.ax A (ATLForm.au A f g))

  | normal_form {phi psi} :
      InClosure phi psi →
      InClosure phi (sim psi)
