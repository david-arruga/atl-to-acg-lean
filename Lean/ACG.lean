import Mathlib.Data.Fintype.Option
import Games

open Classical

-- =====================================================================
-- 1. ÁTOMOS ESTRATÉGICOS Y AUTÓMATAS ACG (Definición 2.6 de la Tesis)
-- =====================================================================

inductive StrategicAtom (Q Agt : Type)
  | silent  (q' : Q)
  | box     (q' : Q) (A : Agt → Prop)
  | diamond (q' : Q) (A : Agt → Prop)

structure ACG (Alphabet Agt Q : Type) where
  q0 : Q
  delta : Q → Alphabet → PosBool (StrategicAtom Q Agt)
  B : Q → Prop

/-- Ámbito finito del autómata; el estado inicial ya garantiza Q no vacío. -/
def ACG.InThesisScope {Alphabet Agt Q : Type} (_A : ACG Alphabet Agt Q) : Prop :=
  Finite Alphabet ∧ Finite Agt ∧ Nonempty Agt ∧ Finite Q

/-- Cobertura de UN átomo por las etiquetas de hijos.
Cada átomo cuantifica sus propios movimientos, sin exigir un testigo común. -/
def acgAtomCoverage {P Agt S Q : Type} (C : CGS P Agt S)
    (L : Q × S → Prop) (s : S) : StrategicAtom Q Agt → Prop
  | .silent q => L (q, s)
  | .box q A => ∃ mu : CoalitionMove C A s,
      ∀ nu : CoalitionMove C (complement A) s,
        L (q, C.tau s (combineMoves C A s mu nu))
  | .diamond q A => ∀ nu : CoalitionMove C (complement A) s,
      ∃ mu : CoalitionMove C A s,
        L (q, C.tau s (combineMoves C A s mu nu))

theorem complementOutcome_iff_combine {P Agt S : Type}
    (C : CGS P Agt S) (A : Agt → Prop) (s : S)
    (nu : CoalitionMove C (complement A) s) (t : S) :
    moveOutcome C (complement A) s nu t ↔
      ∃ mu : CoalitionMove C A s, C.tau s (combineMoves C A s mu nu) = t := by
  constructor
  · rintro ⟨d, hd, ht⟩
    refine ⟨restrictJoint C s d A, ?_⟩
    rw [← hd]
    exact (congrArg (C.tau s) (combine_restrictions C A s d)).trans ht
  · rintro ⟨mu, ht⟩
    exact ⟨combineMoves C A s mu nu, restrict_combine_right C A s mu nu, ht⟩

theorem acg_box_coverage_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (L : Q × S → Prop) (s : S) (q : Q) (A : Agt → Prop) :
    acgAtomCoverage C L s (.box q A) ↔
      ∃ mu : CoalitionMove C A s,
        ∀ t, moveOutcome C A s mu t → L (q, t) := by
  constructor
  · rintro ⟨mu, hmu⟩
    refine ⟨mu, ?_⟩
    intro t ht
    obtain ⟨nu, heq⟩ := (moveOutcome_iff_complement C A s mu t).mp ht
    rw [← heq]
    exact hmu nu
  · rintro ⟨mu, hmu⟩
    refine ⟨mu, ?_⟩
    intro nu
    apply hmu
    exact ⟨combineMoves C A s mu nu, restrict_combine_left C A s mu nu, rfl⟩

/-- Diamond equivale a un contramovimiento contra la coalición complementaria.
La respuesta puede depender del movimiento recibido. -/
theorem acg_diamond_coverage_iff_counterMove {P Agt S Q : Type}
    (C : CGS P Agt S) (L : Q × S → Prop) (s : S) (q : Q) (A : Agt → Prop) :
    acgAtomCoverage C L s (.diamond q A) ↔
      ∃ muc : CounterMove C (complement A) s,
        ∀ t, counterMoveOutcome C (complement A) s muc t → L (q, t) := by
  constructor
  · intro h
    have ht (nu : CoalitionMove C (complement A) s) :
        ∃ t, moveOutcome C (complement A) s nu t ∧ L (q, t) := by
      obtain ⟨mu, hmu⟩ := h nu
      exact ⟨C.tau s (combineMoves C A s mu nu),
        ⟨combineMoves C A s mu nu, restrict_combine_right C A s mu nu, rfl⟩, hmu⟩
    let f : CoalitionMove C (complement A) s → S :=
      fun nu => Classical.choose (ht nu)
    let muc : CounterMove C (complement A) s :=
      ⟨f, fun nu => (Classical.choose_spec (ht nu)).1⟩
    refine ⟨muc, ?_⟩
    rintro t ⟨nu, heq⟩
    change f nu = t at heq
    rw [← heq]
    exact (Classical.choose_spec (ht nu)).2
  · rintro ⟨muc, hgood⟩
    intro nu
    obtain ⟨mu, heq⟩ := (complementOutcome_iff_combine C A s nu (muc.val nu)).mp
      (muc.property nu)
    refine ⟨mu, ?_⟩
    rw [heq]
    exact hgood (muc.val nu) ⟨nu, rfl⟩

/-- La negación de forall-exists se refiere al orden exacto de los movimientos. -/
theorem acg_diamond_quantifier_duality {P Agt S Q : Type}
    (C : CGS P Agt S) (L : Q × S → Prop) (s : S) (q : Q) (A : Agt → Prop) :
    acgAtomCoverage C L s (.diamond q A) ↔
      ¬ (∃ nu : CoalitionMove C (complement A) s,
        ∀ mu : CoalitionMove C A s,
          ¬ L (q, C.tau s (combineMoves C A s mu nu))) := by
  simp only [acgAtomCoverage, not_exists, not_forall, not_not]

abbrev ACGRun (Q S : Type) := RunTree (Q × S)

def validACGRunFrom {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S) (r : ACGRun Q S) : Prop :=
  r.label [] = (q, s) ∧
  ∀ node, r.nodes node →
    ∃ H : StrategicAtom Q Agt → Prop,
      evalPosBool H (A.delta (r.label node).1 (C.labeling (r.label node).2)) ∧
      ∀ atom, H atom → acgAtomCoverage C (runChildLabels r node) (r.label node).2 atom

/-- Todos los estados de una rama cuentan, incluidos los de pasos silenciosos. -/
def acceptingACGRun {P Agt S Q : Type} (A : ACG (P → Prop) Agt Q)
    (r : ACGRun Q S) : Prop :=
  ∀ branch, RunBranch r branch →
    buchiCondition A.B (fun n => (r.label (branch n)).1)

def AcceptsCGSByRunFrom {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S) : Prop :=
  ∃ r : ACGRun Q S, validACGRunFrom C A q s r ∧ acceptingACGRun A r

def AcceptsCGSByRun {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) : Prop :=
  AcceptsCGSByRunFrom C A A.q0 C.s0

theorem acg_accepts_top_by_run {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (htop : A.delta q (C.labeling s) = .top) : AcceptsCGSByRunFrom C A q s := by
  refine ⟨singletonRun (q, s), ⟨rfl, ?_⟩, ?_⟩
  · intro node hn
    change node = [] at hn
    subst node
    refine ⟨(fun _ => False), ?_, ?_⟩
    · change evalPosBool _ (A.delta q (C.labeling s))
      rw [htop]
      exact True.intro
    · intro atom h
      exact False.elim h
  · intro branch hb
    exact False.elim (singletonRun_no_branch (q, s) branch hb)

theorem acg_rejects_bot_by_run {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (hbot : A.delta q (C.labeling s) = .bot) : ¬ AcceptsCGSByRunFrom C A q s := by
  rintro ⟨r, hv, _⟩
  obtain ⟨H, hH, _⟩ := hv.2 [] r.root
  rw [hv.1] at hH
  change evalPosBool H (A.delta q (C.labeling s)) at hH
  rw [hbot] at hH
  exact hH

-- =====================================================================
-- 2. JUEGO DE ACEPTACIÓN ACG (2-Player Acceptance Game)
-- =====================================================================

/-- Vértices del juego de aceptación, incluyendo los sumideros (⊤) y (⊥) de la tesis -/
inductive ACGGamePos {P Agt S : Type} (C : CGS P Agt S) (Q : Type)
  | statePos (q : Q) (s : S)
  | modelPos (s : S) (H : StrategicAtom Q Agt → Prop)
  | atomPos  (s : S) (a : StrategicAtom Q Agt)
  | boxChoice (s : S) (q' : Q) (A_coal : Agt → Prop) (muA : CoalitionMove C A_coal s)
  | diaChoice (s : S) (q' : Q) (A_coal : Agt → Prop) (muAc : CoalitionMove C (complement A_coal) s)
  | topPos
  | botPos

/-- Juego total con opciones de rendición: cada arista adicional va al sumidero
perdedor del jugador que la elige. Su relación con el juego sin rendiciones
y con las ejecuciones se debe justificar, no asumir por definición. -/
def acgE {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) :
    ACGGamePos C Q → ACGGamePos C Q → Prop
  | ACGGamePos.statePos q s, ACGGamePos.modelPos s' H =>
      s = s' ∧ evalPosBool H (A.delta q (C.labeling s))
  | ACGGamePos.statePos _ _, ACGGamePos.botPos => True
  | ACGGamePos.modelPos s H, ACGGamePos.atomPos s' a =>
      s = s' ∧ H a
  | ACGGamePos.modelPos _ _, ACGGamePos.topPos => True
  | ACGGamePos.atomPos s (StrategicAtom.silent q'), ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ s' = s
  | ACGGamePos.atomPos s (StrategicAtom.box q' A_coal), ACGGamePos.boxChoice s' q'' A_coal' _ =>
      s = s' ∧ q' = q'' ∧ A_coal = A_coal'
  | ACGGamePos.atomPos _ (StrategicAtom.box _ _), ACGGamePos.botPos => True
  | ACGGamePos.boxChoice s q' A_coal muA, ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ ∃ (muAc : CoalitionMove C (complement A_coal) s),
        s' = C.tau s (combineMoves C A_coal s muA muAc)
  | ACGGamePos.boxChoice _ _ _ _, ACGGamePos.topPos => True
  | ACGGamePos.atomPos s (StrategicAtom.diamond q' A_coal), ACGGamePos.diaChoice s' q'' A_coal' _ =>
      s = s' ∧ q' = q'' ∧ A_coal = A_coal'
  | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _), ACGGamePos.topPos => True
  | ACGGamePos.diaChoice s q' A_coal muAc, ACGGamePos.statePos q'' s' =>
      q'' = q' ∧ ∃ (muA : CoalitionMove C A_coal s),
        s' = C.tau s (combineMoves C A_coal s muA muAc)
  | ACGGamePos.diaChoice _ _ _ _, ACGGamePos.botPos => True
  | ACGGamePos.topPos, ACGGamePos.topPos => True
  | ACGGamePos.botPos, ACGGamePos.botPos => True
  | _, _ => False

def acgArena {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Arena (ACGGamePos C Q) where
  V_acc := fun pos => match pos with
    | ACGGamePos.statePos _ _ => True
    | ACGGamePos.modelPos _ _ => False
    | ACGGamePos.atomPos _ (StrategicAtom.silent _) => False
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => True
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => False
    | ACGGamePos.boxChoice _ _ _ _ => False
    | ACGGamePos.diaChoice _ _ _ _ => True
    | ACGGamePos.topPos => True
    | ACGGamePos.botPos => False
  V_rej := fun pos => match pos with
    | ACGGamePos.statePos _ _ => False
    | ACGGamePos.modelPos _ _ => True
    | ACGGamePos.atomPos _ (StrategicAtom.silent _) => True
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => False
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => True
    | ACGGamePos.boxChoice _ _ _ _ => True
    | ACGGamePos.diaChoice _ _ _ _ => False
    | ACGGamePos.topPos => False
    | ACGGamePos.botPos => True
  partition := fun pos => match pos with
    | ACGGamePos.statePos _ _ => by dsimp; simp
    | ACGGamePos.modelPos _ _ => by dsimp; simp
    | ACGGamePos.atomPos _ (StrategicAtom.silent _) => by dsimp; simp
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => by dsimp; simp
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => by dsimp; simp
    | ACGGamePos.boxChoice _ _ _ _ => by dsimp; simp
    | ACGGamePos.diaChoice _ _ _ _ => by dsimp; simp
    | ACGGamePos.topPos => by dsimp; simp
    | ACGGamePos.botPos => by dsimp; simp
  E := acgE C A
  total := fun pos => match pos with
    | ACGGamePos.statePos _ _ => ⟨ACGGamePos.botPos, trivial⟩
    | ACGGamePos.modelPos _ _ => ⟨ACGGamePos.topPos, trivial⟩
    | ACGGamePos.atomPos _ (StrategicAtom.silent q') => ⟨ACGGamePos.statePos q' _, ⟨rfl, rfl⟩⟩
    | ACGGamePos.atomPos _ (StrategicAtom.box _ _) => ⟨ACGGamePos.botPos, trivial⟩
    | ACGGamePos.atomPos _ (StrategicAtom.diamond _ _) => ⟨ACGGamePos.topPos, trivial⟩
    | ACGGamePos.boxChoice _ _ _ _ => ⟨ACGGamePos.topPos, trivial⟩
    | ACGGamePos.diaChoice _ _ _ _ => ⟨ACGGamePos.botPos, trivial⟩
    | ACGGamePos.topPos => ⟨ACGGamePos.topPos, trivial⟩
    | ACGGamePos.botPos => ⟨ACGGamePos.botPos, trivial⟩

/-- Conjunto de aceptación Büchi: incluye los estados F y el nodo (⊤) -/
def acgBuchiSet {P Agt S Q : Type} {C : CGS P Agt S} (A : ACG (P → Prop) Agt Q) : ACGGamePos C Q → Prop
  | ACGGamePos.statePos q _ => A.B q
  | ACGGamePos.topPos => True
  | _ => False

def acgAcceptanceGame {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Game (ACGGamePos C Q) :=
  buchiGame (acgArena C A) (acgBuchiSet A)

/-- Nombre histórico del repositorio: aceptación POSICIONAL en el juego.
No es todavía un teorema de equivalencia con AcceptsCGSByRun. -/
def AcceptsCGS {P Agt S Q : Type} (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) : Prop :=
  WinningRegionAcc (acgAcceptanceGame C A) (ACGGamePos.statePos A.q0 C.s0)

-- =====================================================================
-- 3. LEMAS DE INVERSIÓN ESTRUCTURAL
-- =====================================================================

theorem acgE_state_inv {P Agt S Q : Type} {C : CGS P Agt S} {A : ACG (P → Prop) Agt Q}
    {q : Q} {s : S} {pos : ACGGamePos C Q}
    (h : acgE C A (ACGGamePos.statePos q s) pos) :
    (∃ (H : StrategicAtom Q Agt → Prop), pos = ACGGamePos.modelPos s H ∧ evalPosBool H (A.delta q (C.labeling s))) ∨ pos = ACGGamePos.botPos := by
  cases pos with
  | modelPos s' H =>
      rcases h with ⟨rfl, h_eval⟩
      exact Or.inl ⟨H, rfl, h_eval⟩
  | botPos => exact Or.inr rfl
  | statePos _ _ => exact False.elim h
  | atomPos _ _ => exact False.elim h
  | boxChoice _ _ _ _ => exact False.elim h
  | diaChoice _ _ _ _ => exact False.elim h
  | topPos => exact False.elim h

theorem acgE_box_inv {P Agt S Q : Type} {C : CGS P Agt S} {A : ACG (P → Prop) Agt Q}
    {s : S} {q' : Q} {A_coal : Agt → Prop} {pos : ACGGamePos C Q}
    (h : acgE C A (ACGGamePos.atomPos s (StrategicAtom.box q' A_coal)) pos) :
    (∃ (muA : CoalitionMove C A_coal s), pos = ACGGamePos.boxChoice s q' A_coal muA) ∨ pos = ACGGamePos.botPos := by
  cases pos with
  | boxChoice s' q'' A_coal' muA =>
      rcases h with ⟨rfl, rfl, rfl⟩
      exact Or.inl ⟨muA, rfl⟩
  | botPos => exact Or.inr rfl
  | statePos _ _ => exact False.elim h
  | modelPos _ _ => exact False.elim h
  | atomPos _ _ => exact False.elim h
  | diaChoice _ _ _ _ => exact False.elim h
  | topPos => exact False.elim h

-- Semánticas separadas hasta demostrar sus correspondencias.
def AcceptsCGSByHistoryFrom {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S) : Prop :=
  ∃ sigma : HistoryStrategy (ACGGamePos C Q),
    HistoryWinningStrategyAcc (acgAcceptanceGame C A) sigma (.statePos q s)

theorem acg_positional_implies_history {P Agt S Q : Type}
    (C : CGS P Agt S) (A : ACG (P → Prop) Agt Q) (h : AcceptsCGS C A) :
    AcceptsCGSByHistoryFrom C A A.q0 C.s0 := by
  obtain ⟨sigma, hs⟩ := h
  exact ⟨historyOfMemoryless sigma,
    positional_win_is_history_win_acc (acgAcceptanceGame C A) sigma _ hs⟩

theorem acg_box_response_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s t : S) (A : Agt → Prop)
    (mu : CoalitionMove C A s) :
    acgE C M (.boxChoice s q A mu) (.statePos q t) ↔ moveOutcome C A s mu t := by
  change (q = q ∧ ∃ nu : CoalitionMove C (complement A) s,
    t = C.tau s (combineMoves C A s mu nu)) ↔ _
  rw [moveOutcome_iff_complement C A s mu t]
  constructor
  · rintro ⟨_, nu, heq⟩
    exact ⟨nu, heq.symm⟩
  · rintro ⟨nu, heq⟩
    exact ⟨rfl, nu, heq.symm⟩

theorem acg_diamond_response_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s t : S) (A : Agt → Prop)
    (nu : CoalitionMove C (complement A) s) :
    acgE C M (.diaChoice s q A nu) (.statePos q t) ↔
      moveOutcome C (complement A) s nu t := by
  change (q = q ∧ ∃ mu : CoalitionMove C A s,
    t = C.tau s (combineMoves C A s mu nu)) ↔ _
  rw [complementOutcome_iff_combine C A s nu t]
  constructor
  · rintro ⟨_, mu, heq⟩
    exact ⟨mu, heq.symm⟩
  · rintro ⟨mu, heq⟩
    exact ⟨rfl, mu, heq.symm⟩

theorem acg_silent_step_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q q' : Q) (s t : S) :
    acgE C M (.atomPos s (.silent q)) (.statePos q' t) ↔ q' = q ∧ t = s := Iff.rfl

theorem acgE_top_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (pos : ACGGamePos C Q) :
    acgE C M .topPos pos ↔ pos = .topPos := by
  cases pos <;> simp [acgE]

theorem acgE_bot_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (pos : ACGGamePos C Q) :
    acgE C M .botPos pos ↔ pos = .botPos := by
  cases pos <;> simp [acgE]

#print axioms acg_box_coverage_iff
#print axioms acg_diamond_coverage_iff_counterMove
#print axioms acg_diamond_quantifier_duality
#print axioms acg_accepts_top_by_run
#print axioms acg_rejects_bot_by_run
#print axioms acg_positional_implies_history
#print axioms acg_box_response_iff
#print axioms acg_diamond_response_iff


-- =====================================================================
-- 4. EXTRACTION AND FINITE GRAFTING OF RUNS
-- =====================================================================

namespace ACGRunOps

def child {L : Type} (r : RunTree L) (i : Nat) (hi : r.nodes [i]) : RunTree L where
  nodes xs := r.nodes (i :: xs)
  root := hi
  parent_closed xs j h := r.parent_closed (i :: xs) j h
  sibling_closed xs j k hkj h := r.sibling_closed (i :: xs) j k hkj h
  label xs := r.label (i :: xs)

def liftBranch (i : Nat) (b : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => i :: b n

theorem lift_is_branch {L : Type} (r : RunTree L) (i : Nat) (hi : r.nodes [i])
    (b : Nat → List Nat) (hb : RunBranch (child r i hi) b) :
    RunBranch r (liftBranch i b) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact r.root
    | succ n => exact hb.2.1 n
  · intro n
    cases n with
    | zero => exact ⟨i, by simp [liftBranch, hb.1]⟩
    | succ n =>
        obtain ⟨j, hj⟩ := hb.2.2 n
        exact ⟨j, by simpa only [liftBranch, List.cons_append] using congrArg (List.cons i) hj⟩

/-- Every infinite branch chooses exactly one first child and remains below it. -/
theorem branch_tail {L : Type} (r : RunTree L) (b : Nat → List Nat)
    (hb : RunBranch r b) :
    ∃ (i : Nat) (hi : r.nodes [i]),
      RunBranch (child r i hi) (fun n => (b (n + 1)).tail) ∧
      ∀ n, b (n + 1) = i :: (b (n + 1)).tail := by
  obtain ⟨i, hfirst⟩ := hb.2.2 0
  have hfirst' : b 1 = [i] := by simpa only [hb.1, List.nil_append] using hfirst
  have hi : r.nodes [i] := by rw [← hfirst']; exact hb.2.1 1
  have hpref : ∀ n, ∃ xs, b (n + 1) = i :: xs := by
    intro n
    induction n with
    | zero => exact ⟨[], hfirst'⟩
    | succ n ih =>
        obtain ⟨xs, hx⟩ := ih
        obtain ⟨j, hj⟩ := hb.2.2 (n + 1)
        exact ⟨xs ++ [j], by simpa only [hx, List.cons_append] using hj⟩
  have heq (n : Nat) : b (n + 1) = i :: (b (n + 1)).tail := by
    obtain ⟨xs, hx⟩ := hpref n
    simp only [hx, List.tail_cons]
  refine ⟨i, hi, ⟨?_, ?_, ?_⟩, heq⟩
  · simp [hfirst']
  · intro n
    change r.nodes (i :: (b (n + 1)).tail)
    rw [← heq n]
    exact hb.2.1 (n + 1)
  · intro n
    obtain ⟨j, hj⟩ := hb.2.2 (n + 1)
    refine ⟨j, ?_⟩
    have hj' := hj.trans (congrArg (fun xs => xs ++ [j]) (heq n))
    have ht := congrArg List.tail hj'
    simpa only [List.cons_append, List.tail_cons] using ht

def Buchi {L : Type} (F : L → Prop) (r : RunTree L) : Prop :=
  ∀ b, RunBranch r b → buchiCondition F (fun n => r.label (b n))

theorem buchi_child {L : Type} (F : L → Prop) (r : RunTree L)
    (i : Nat) (hi : r.nodes [i]) (h : Buchi F r) : Buchi F (child r i hi) := by
  intro b hb n
  obtain ⟨m, hm, hF⟩ := h (liftBranch i b) (lift_is_branch r i hi b hb) (n + 1)
  cases m with
  | zero => omega
  | succ m =>
      exact ⟨m, by omega, hF⟩

/-- Finite grafting includes n=0, which creates a legal leaf when delta allows it. -/
def graft {L : Type} (q : L) (n : Nat) (rs : Fin n → RunTree L) : RunTree L where
  nodes
    | [] => True
    | i :: xs => ∃ hi : i < n, (rs ⟨i, hi⟩).nodes xs
  root := True.intro
  parent_closed := by
    intro xs j h
    cases xs with
    | nil => trivial
    | cons i xs =>
        obtain ⟨hi, hn⟩ := h
        exact ⟨hi, (rs ⟨i, hi⟩).parent_closed xs j hn⟩
  sibling_closed := by
    intro xs j k hkj h
    cases xs with
    | nil =>
        obtain ⟨hj, _⟩ := h
        exact ⟨Nat.lt_trans hkj hj, (rs ⟨k, Nat.lt_trans hkj hj⟩).root⟩
    | cons i xs =>
        obtain ⟨hi, hn⟩ := h
        exact ⟨hi, (rs ⟨i, hi⟩).sibling_closed xs j k hkj hn⟩
  label
    | [] => q
    | i :: xs => if hi : i < n then (rs ⟨i, hi⟩).label xs else q

@[simp] theorem graft_label_cons {L : Type} (q : L) (n : Nat)
    (rs : Fin n → RunTree L) (i : Fin n) (xs : List Nat) :
    (graft q n rs).label (i.val :: xs) = (rs i).label xs := by
  simp [graft, i.isLt]

@[simp] theorem graft_nodes_cons {L : Type} (q : L) (n : Nat)
    (rs : Fin n → RunTree L) (i : Fin n) (xs : List Nat) :
    (graft q n rs).nodes (i.val :: xs) ↔ (rs i).nodes xs := by
  simp [graft, i.isLt]

theorem buchi_graft {L : Type} (F : L → Prop) (q : L) (n : Nat)
    (rs : Fin n → RunTree L) (h : ∀ i, Buchi F (rs i)) :
    Buchi F (graft q n rs) := by
  intro b hb k
  obtain ⟨i, hi, htail, heq⟩ := branch_tail (graft q n rs) b hb
  obtain ⟨hin, _⟩ := hi
  let idx : Fin n := ⟨i, hin⟩
  have hr : RunBranch (rs idx) (fun m => (b (m + 1)).tail) := by
    refine ⟨htail.1, ?_, htail.2.2⟩
    intro m
    have hn := htail.2.1 m
    change (graft q n rs).nodes (idx.val :: (b (m + 1)).tail) at hn
    exact (graft_nodes_cons q n rs idx _).mp hn
  obtain ⟨m, hm, hF⟩ := h idx _ hr k
  refine ⟨m + 1, by omega, ?_⟩
  change F ((graft q n rs).label (b (m + 1)))
  rw [heq m]
  change F ((graft q n rs).label (idx.val :: (b (m + 1)).tail))
  rw [graft_label_cons]
  exact hF

theorem child_labels {L : Type} (r : RunTree L) (i : Nat) (hi : r.nodes [i])
    (xs : List Nat) :
    runChildLabels (child r i hi) xs = runChildLabels r (i :: xs) := rfl

theorem graft_child_labels {L : Type} (q : L) (n : Nat)
    (rs : Fin n → RunTree L) (i : Fin n) (xs : List Nat) :
    runChildLabels (graft q n rs) (i.val :: xs) = runChildLabels (rs i) xs := by
  funext x
  apply propext
  simp only [runChildLabels, List.cons_append, graft_nodes_cons, graft_label_cons]

theorem graft_root_labels {L : Type} (q : L) (n : Nat)
    (rs : Fin n → RunTree L) :
    runChildLabels (graft q n rs) [] = fun x => ∃ i : Fin n, (rs i).label [] = x := by
  funext x
  apply propext
  constructor
  · rintro ⟨i, hi, hl⟩
    obtain ⟨hin, _⟩ := hi
    refine ⟨⟨i, hin⟩, ?_⟩
    simpa [graft, hin] using hl
  · rintro ⟨i, hi⟩
    refine ⟨i.val, ?_, ?_⟩
    · exact ⟨i.isLt, (rs i).root⟩
    · simpa only [List.nil_append, graft_label_cons] using hi

theorem valid_child {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C A q s r) (i : Nat) (hi : r.nodes [i]) :
    validACGRunFrom C A (r.label [i]).1 (r.label [i]).2 (child r i hi) := by
  refine ⟨by simp [child], ?_⟩
  intro xs hx
  exact hv.2 (i :: xs) hx

theorem accepting_child {P Agt S Q : Type}
    (A : ACG (P → Prop) Agt Q) (r : ACGRun Q S)
    (i : Nat) (hi : r.nodes [i]) (ha : acceptingACGRun A r) :
    acceptingACGRun A (child r i hi) :=
  buchi_child (fun x : Q × S => A.B x.1) r i hi ha

/-- Each actual child of an accepting run starts an accepting sub-run. -/
theorem child_accepts {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C A q s r) (ha : acceptingACGRun A r)
    (x : Q × S) (hx : runChildLabels r [] x) :
    AcceptsCGSByRunFrom C A x.1 x.2 := by
  obtain ⟨i, hi, hl⟩ := hx
  change r.nodes [i] at hi
  change r.label [i] = x at hl
  subst x
  exact ⟨child r i hi, valid_child C A q s r hv i hi, accepting_child A r i hi ha⟩

theorem coverage_mono {P Agt S Q : Type} (C : CGS P Agt S)
    (L K : Q × S → Prop) (h : ∀ x, L x → K x) (s : S) (a : StrategicAtom Q Agt) :
    acgAtomCoverage C L s a → acgAtomCoverage C K s a := by
  cases a with
  | silent q => exact h (q, s)
  | box q A =>
      rintro ⟨mu, hmu⟩
      exact ⟨mu, fun nu => h _ (hmu nu)⟩
  | diamond q A =>
      intro hnu nu
      obtain ⟨mu, hmu⟩ := hnu nu
      exact ⟨mu, h _ hmu⟩

/-- Necessity of the root transition, with acceptance as the successor valuation. -/
theorem acceptance_root_condition {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (h : AcceptsCGSByRunFrom C A q s) :
    evalPosBool (acgAtomCoverage C (fun x => AcceptsCGSByRunFrom C A x.1 x.2) s)
      (A.delta q (C.labeling s)) := by
  obtain ⟨r, hv, ha⟩ := h
  obtain ⟨H, hH, hcover⟩ := hv.2 [] r.root
  rw [hv.1] at hH
  change evalPosBool H (A.delta q (C.labeling s)) at hH
  apply evalPosBool_mono (fun a hHa => ?_) _ hH
  have hc := hcover a hHa
  rw [hv.1] at hc
  exact coverage_mono C (runChildLabels r [])
    (fun x => AcceptsCGSByRunFrom C A x.1 x.2)
    (fun x hx => child_accepts C A q s r hv ha x hx) s a hc

/-- Finite assembly: the only new validity obligation is at the added root. -/
theorem valid_graft {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (n : Nat) (rs : Fin n → ACGRun Q S)
    (hv : ∀ i, validACGRunFrom C A ((rs i).label []).1 ((rs i).label []).2 (rs i))
    (hroot : evalPosBool
      (acgAtomCoverage C (fun x => ∃ i : Fin n, (rs i).label [] = x) s)
      (A.delta q (C.labeling s))) :
    validACGRunFrom C A q s (graft (q, s) n rs) := by
  refine ⟨rfl, ?_⟩
  intro xs hx
  cases xs with
  | nil =>
      refine ⟨acgAtomCoverage C (runChildLabels (graft (q, s) n rs) []) s, ?_, ?_⟩
      · change evalPosBool
          (acgAtomCoverage C (runChildLabels (graft (q, s) n rs) []) s)
          (A.delta q (C.labeling s))
        rw [graft_root_labels]
        exact hroot
      · exact fun _ ha => ha
  | cons i xs =>
      obtain ⟨hin, hxs⟩ := hx
      let idx : Fin n := ⟨i, hin⟩
      obtain ⟨H, hH, hcov⟩ := (hv idx).2 xs hxs
      refine ⟨H, ?_, ?_⟩
      · change evalPosBool H
          (A.delta ((graft (q, s) n rs).label (idx.val :: xs)).1
            (C.labeling ((graft (q, s) n rs).label (idx.val :: xs)).2))
        simpa only [graft_label_cons] using hH
      · intro a ha
        change acgAtomCoverage C (runChildLabels (graft (q, s) n rs) (idx.val :: xs))
          ((graft (q, s) n rs).label (idx.val :: xs)).2 a
        rw [graft_child_labels, graft_label_cons]
        exact hcov a ha

theorem accepts_graft {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (n : Nat) (rs : Fin n → ACGRun Q S)
    (hv : ∀ i, validACGRunFrom C A ((rs i).label []).1 ((rs i).label []).2 (rs i))
    (ha : ∀ i, acceptingACGRun A (rs i))
    (hroot : evalPosBool
      (acgAtomCoverage C (fun x => ∃ i : Fin n, (rs i).label [] = x) s)
      (A.delta q (C.labeling s))) :
    AcceptsCGSByRunFrom C A q s :=
  ⟨graft (q, s) n rs, valid_graft C A q s n rs hv hroot,
    buchi_graft (fun x : Q × S => A.B x.1) (q, s) n rs ha⟩

#print axioms buchi_child
#print axioms buchi_graft
#print axioms child_accepts
#print axioms acceptance_root_condition
#print axioms accepts_graft

/-- Assemble finitely many accepted configurations without exposing their witness trees. -/
theorem accepts_finite_family {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (n : Nat) (targets : Fin n → Q × S)
    (h : ∀ i, AcceptsCGSByRunFrom C A (targets i).1 (targets i).2)
    (hroot : evalPosBool
      (acgAtomCoverage C (fun x => ∃ i : Fin n, targets i = x) s)
      (A.delta q (C.labeling s))) :
    AcceptsCGSByRunFrom C A q s := by
  classical
  let rs : Fin n → ACGRun Q S := fun i => Classical.choose (h i)
  have hl (i : Fin n) : (rs i).label [] = targets i :=
    (Classical.choose_spec (h i)).1.1
  apply accepts_graft C A q s n rs
  · intro i
    rw [hl i]
    exact (Classical.choose_spec (h i)).1
  · intro i
    exact (Classical.choose_spec (h i)).2
  · simpa only [hl] using hroot

theorem accepts_silent_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q p : Q) (s : S)
    (hd : A.delta q (C.labeling s) = .var (.silent p)) :
    AcceptsCGSByRunFrom C A q s ↔ AcceptsCGSByRunFrom C A p s := by
  constructor
  · intro h
    have hr := acceptance_root_condition C A q s h
    simpa only [hd, evalPosBool, acgAtomCoverage] using hr
  · intro hp
    apply accepts_finite_family C A q s 1 (fun _ => (p, s)) (fun _ => hp)
    rw [hd]
    exact ⟨0, rfl⟩

theorem accepts_and_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q p r : Q) (s : S)
    (hd : A.delta q (C.labeling s) = .and (.var (.silent p)) (.var (.silent r))) :
    AcceptsCGSByRunFrom C A q s ↔
      AcceptsCGSByRunFrom C A p s ∧ AcceptsCGSByRunFrom C A r s := by
  constructor
  · intro h
    have hr := acceptance_root_condition C A q s h
    simpa only [hd, evalPosBool, acgAtomCoverage] using hr
  · rintro ⟨hp, hr⟩
    apply accepts_finite_family C A q s 2
      (fun i => if i.val = 0 then (p, s) else (r, s))
    · intro i
      by_cases hi : i.val = 0
      · simpa only [if_pos hi] using hp
      · simpa only [if_neg hi] using hr
    · rw [hd]
      exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩

theorem accepts_or_iff {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q p r : Q) (s : S)
    (hd : A.delta q (C.labeling s) = .or (.var (.silent p)) (.var (.silent r))) :
    AcceptsCGSByRunFrom C A q s ↔
      AcceptsCGSByRunFrom C A p s ∨ AcceptsCGSByRunFrom C A r s := by
  constructor
  · intro h
    have hr := acceptance_root_condition C A q s h
    simpa only [hd, evalPosBool, acgAtomCoverage] using hr
  · rintro (hp | hr)
    · apply accepts_finite_family C A q s 1 (fun _ => (p, s)) (fun _ => hp)
      rw [hd]
      exact Or.inl ⟨0, rfl⟩
    · apply accepts_finite_family C A q s 1 (fun _ => (r, s)) (fun _ => hr)
      rw [hd]
      exact Or.inr ⟨0, rfl⟩

#print axioms accepts_silent_iff
#print axioms accepts_and_iff
#print axioms accepts_or_iff


/-- Full acceptance for a box transition, using finite local response enumeration. -/
theorem accepts_box_iff {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q p : Q) (s : S) (coal : Agt → Prop)
    (hd : A.delta q (C.labeling s) = .var (.box p coal)) :
    AcceptsCGSByRunFrom C A q s ↔
      acgAtomCoverage C (fun x => AcceptsCGSByRunFrom C A x.1 x.2) s (.box p coal) := by
  constructor
  · intro h
    have hr := acceptance_root_condition C A q s h
    simpa only [hd, evalPosBool] using hr
  · rintro ⟨mu, hmu⟩
    letI : Finite (CoalitionMove C (complement coal) s) := finite_coalition_moves C _ s
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (CoalitionMove C (complement coal) s)
    apply accepts_finite_family C A q s n
      (fun i => (p, C.tau s (combineMoves C coal s mu (e.symm i))))
      (fun i => hmu (e.symm i))
    rw [hd]
    refine ⟨mu, ?_⟩
    intro nu
    exact ⟨e nu, by simp only [Equiv.symm_apply_apply]⟩

/-- Responses for diamond may depend on the received complementary move. -/
theorem accepts_diamond_iff {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (q p : Q) (s : S) (coal : Agt → Prop)
    (hd : A.delta q (C.labeling s) = .var (.diamond p coal)) :
    AcceptsCGSByRunFrom C A q s ↔
      acgAtomCoverage C (fun x => AcceptsCGSByRunFrom C A x.1 x.2) s (.diamond p coal) := by
  classical
  constructor
  · intro h
    have hr := acceptance_root_condition C A q s h
    simpa only [hd, evalPosBool] using hr
  · intro h
    let mu (nu : CoalitionMove C (complement coal) s) : CoalitionMove C coal s :=
      Classical.choose (h nu)
    have hmu (nu : CoalitionMove C (complement coal) s) :
        AcceptsCGSByRunFrom C A p (C.tau s (combineMoves C coal s (mu nu) nu)) :=
      Classical.choose_spec (h nu)
    letI : Finite (CoalitionMove C (complement coal) s) := finite_coalition_moves C _ s
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (CoalitionMove C (complement coal) s)
    apply accepts_finite_family C A q s n
      (fun i => (p, C.tau s (combineMoves C coal s (mu (e.symm i)) (e.symm i))))
      (fun i => hmu (e.symm i))
    rw [hd]
    intro nu
    exact ⟨mu nu, e nu, by simp only [Equiv.symm_apply_apply]⟩

#print axioms accepts_box_iff
#print axioms accepts_diamond_iff

end ACGRunOps


-- Local correspondence between run children and one acceptance-game round.
namespace ACGRunGame

/-- A round either reaches a permitted child label or the accepting sink. -/
def Exit {P Agt S Q : Type} {C : CGS P Agt S}
    (L : Q × S → Prop) (v : ACGGamePos C Q) : Prop :=
  v = .topPos ∨ ∃ q s, v = .statePos q s ∧ L (q, s)

@[simp] theorem exit_state {P Agt S Q : Type} {C : CGS P Agt S}
    (L : Q × S → Prop) (q : Q) (s : S) :
    Exit (C := C) L (.statePos q s) ↔ L (q, s) := by
  simp [Exit]

@[simp] theorem exit_bot {P Agt S Q : Type} {C : CGS P Agt S}
    (L : Q × S → Prop) : ¬ Exit (C := C) L .botPos := by
  simp [Exit]

/-- Actual ownership and surrender edges are retained in this local game condition. -/
def AtomRound {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (L : Q × S → Prop) (s : S) :
    StrategicAtom Q Agt → Prop
  | .silent q => ∀ v, acgE C M (.atomPos s (.silent q)) v → Exit L v
  | .box q A => ∃ v, acgE C M (.atomPos s (.box q A)) v ∧
      ∀ w, acgE C M v w → Exit L w
  | .diamond q A => ∀ v, acgE C M (.atomPos s (.diamond q A)) v →
      ∃ w, acgE C M v w ∧ Exit L w

theorem atom_round_iff_coverage {P Agt S Q : Type}
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (L : Q × S → Prop) (s : S) (a : StrategicAtom Q Agt) :
    AtomRound C M L s a ↔ acgAtomCoverage C L s a := by
  cases a with
  | silent q =>
    constructor
    · intro h
      exact (exit_state L q s).mp (h (.statePos q s) ⟨rfl, rfl⟩)
    · intro h v hv
      cases v with
      | statePos q' s' =>
        obtain ⟨rfl, rfl⟩ := hv
        exact (exit_state L _ _).mpr h
      | modelPos _ _ => exact False.elim hv
      | atomPos _ _ => exact False.elim hv
      | boxChoice _ _ _ _ => exact False.elim hv
      | diaChoice _ _ _ _ => exact False.elim hv
      | topPos => exact False.elim hv
      | botPos => exact False.elim hv
  | box q A =>
    constructor
    · rintro ⟨v, hv, hall⟩
      rcases acgE_box_inv hv with ⟨mu, rfl⟩ | rfl
      · refine ⟨mu, ?_⟩
        intro nu
        exact (exit_state L q _).mp
          (hall (.statePos q (C.tau s (combineMoves C A s mu nu))) ⟨rfl, nu, rfl⟩)
      · exact False.elim (exit_bot L (hall .botPos trivial))
    · rintro ⟨mu, hmu⟩
      refine ⟨.boxChoice s q A mu, ⟨rfl, rfl, rfl⟩, ?_⟩
      intro w hw
      cases w with
      | statePos q' s' =>
        obtain ⟨rfl, nu, rfl⟩ := hw
        exact (exit_state L _ _).mpr (hmu nu)
      | topPos => exact Or.inl rfl
      | modelPos _ _ => exact False.elim hw
      | atomPos _ _ => exact False.elim hw
      | boxChoice _ _ _ _ => exact False.elim hw
      | diaChoice _ _ _ _ => exact False.elim hw
      | botPos => exact False.elim hw
  | diamond q A =>
    constructor
    · intro h nu
      obtain ⟨w, hw, he⟩ := h (.diaChoice s q A nu) ⟨rfl, rfl, rfl⟩
      cases w with
      | statePos q' s' =>
        obtain ⟨rfl, mu, rfl⟩ := hw
        exact ⟨mu, (exit_state L _ _).mp he⟩
      | botPos => exact False.elim (exit_bot L he)
      | modelPos _ _ => exact False.elim hw
      | atomPos _ _ => exact False.elim hw
      | boxChoice _ _ _ _ => exact False.elim hw
      | diaChoice _ _ _ _ => exact False.elim hw
      | topPos => exact False.elim hw
    · intro h v hv
      cases v with
      | diaChoice s' q' A' nu =>
        obtain ⟨rfl, rfl, rfl⟩ := hv
        obtain ⟨mu, hmu⟩ := h nu
        exact ⟨.statePos q (C.tau s (combineMoves C A s mu nu)),
          ⟨rfl, mu, rfl⟩, (exit_state L q _).mpr hmu⟩
      | topPos => exact ⟨.topPos, trivial, Or.inl rfl⟩
      | statePos _ _ => exact False.elim hv
      | modelPos _ _ => exact False.elim hv
      | atomPos _ _ => exact False.elim hv
      | boxChoice _ _ _ _ => exact False.elim hv
      | botPos => exact False.elim hv

/-- One model is chosen before Reject selects an atom; witnesses remain atom-specific. -/
def StateRound {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (L : Q × S → Prop) (q : Q) (s : S) : Prop :=
  ∃ H : StrategicAtom Q Agt → Prop,
    acgE C M (.statePos q s) (.modelPos s H) ∧
    ∀ v, acgE C M (.modelPos s H) v →
      v = .topPos ∨ ∃ a, v = .atomPos s a ∧ AtomRound C M L s a

theorem state_round_iff_coverage {P Agt S Q : Type}
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (L : Q × S → Prop) (q : Q) (s : S) :
    StateRound C M L q s ↔
      evalPosBool (acgAtomCoverage C L s) (M.delta q (C.labeling s)) := by
  constructor
  · rintro ⟨H, hmodel, hall⟩
    apply evalPosBool_mono (fun a ha => ?_) _ hmodel.2
    have h := hall (.atomPos s a) ⟨rfl, ha⟩
    rcases h with htop | ⟨b, heq, hb⟩
    · cases htop
    · cases heq
      exact (atom_round_iff_coverage C M L s a).mp hb
  · intro h
    refine ⟨acgAtomCoverage C L s, ⟨rfl, h⟩, ?_⟩
    intro v hv
    cases v with
    | atomPos s' a =>
      obtain ⟨rfl, ha⟩ := hv
      exact Or.inr ⟨a, rfl, (atom_round_iff_coverage C M L s a).mpr ha⟩
    | topPos => exact Or.inl rfl
    | statePos _ _ => exact False.elim hv
    | modelPos _ _ => exact False.elim hv
    | boxChoice _ _ _ _ => exact False.elim hv
    | diaChoice _ _ _ _ => exact False.elim hv
    | botPos => exact False.elim hv

/-- Every real run node supplies a legal local game plan returning only to its children or top. -/
theorem valid_run_node_round {P Agt S Q : Type}
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (r : ACGRun Q S) (hv : validACGRunFrom C M q s r)
    (node : List Nat) (hn : r.nodes node) :
    StateRound C M (runChildLabels r node) (r.label node).1 (r.label node).2 := by
  obtain ⟨H, hH, hcover⟩ := hv.2 node hn
  exact (state_round_iff_coverage C M _ _ _).mpr (evalPosBool_mono hcover _ hH)

theorem top_suffix {P Agt S Q : Type}
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (rho : GamePlay (ACGGamePos C Q)) (hv : validPlay (acgArena C M) rho)
    (n : Nat) (hn : rho n = .topPos) : ∀ k, rho (n + k) = .topPos := by
  intro k
  induction k with
  | zero => simpa only [Nat.add_zero] using hn
  | succ k ih =>
    have he := hv (n + k)
    change acgE C M (rho (n + k)) (rho (n + k + 1)) at he
    rw [ih] at he
    exact (acgE_top_iff C M _).mp he

theorem bot_suffix {P Agt S Q : Type}
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (rho : GamePlay (ACGGamePos C Q)) (hv : validPlay (acgArena C M) rho)
    (n : Nat) (hn : rho n = .botPos) : ∀ k, rho (n + k) = .botPos := by
  intro k
  induction k with
  | zero => simpa only [Nat.add_zero] using hn
  | succ k ih =>
    have he := hv (n + k)
    change acgE C M (rho (n + k)) (rho (n + k + 1)) at he
    rw [ih] at he
    exact (acgE_bot_iff C M _).mp he

theorem top_play_wins {P Agt S Q : Type}
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (rho : GamePlay (ACGGamePos C Q)) (hv : validPlay (acgArena C M) rho)
    (n : Nat) (hn : rho n = .topPos) : (acgAcceptanceGame C M).win rho := by
  intro k
  refine ⟨n + k, by omega, ?_⟩
  change acgBuchiSet M (rho (n + k))
  rw [top_suffix C M rho hv n hn k]
  trivial

theorem bot_play_loses {P Agt S Q : Type}
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (rho : GamePlay (ACGGamePos C Q)) (hv : validPlay (acgArena C M) rho)
    (n : Nat) (hn : rho n = .botPos) : ¬ (acgAcceptanceGame C M).win rho := by
  intro hb
  obtain ⟨m, hm, hgood⟩ := hb n
  have he : rho m = .botPos := by
    have h := bot_suffix C M rho hv n hn (m - n)
    simpa only [Nat.add_sub_of_le hm] using h
  change acgBuchiSet M (rho m) at hgood
  rw [he] at hgood
  exact hgood

/-- Sampling preserves Buchi when every accepting visit occurs at a sampled time.
Strict growth allows arbitrarily long finite gaps; no uniform bound is assumed. -/
theorem buchi_sampling_iff {V : Type} (F : V → Prop) (rho : Nat → V)
    (times : Nat → Nat) (ht : StrictMono times)
    (hvisits : ∀ k, F (rho k) → ∃ j, times j = k) :
    buchiCondition F rho ↔ buchiCondition F (fun j => rho (times j)) := by
  have hid : ∀ j, j ≤ times j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have h : times j < times (Nat.succ j) := ht (Nat.lt_succ_self j)
      exact Nat.le_trans (Nat.succ_le_succ ih) h
  constructor
  · intro hb n
    obtain ⟨k, hk, hF⟩ := hb (times n)
    obtain ⟨j, hj⟩ := hvisits k hF
    refine ⟨j, ?_, ?_⟩
    · by_contra hn
      have h := ht (show j < n by omega)
      omega
    · simpa only [hj] using hF
  · intro hb n
    obtain ⟨j, hj, hF⟩ := hb n
    exact ⟨times j, Nat.le_trans hj (hid j), hF⟩

/-- For a nonsink play, state visits are the only possible accepting visits. -/
theorem state_sampling_buchi_iff {P Agt S Q : Type}
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (rho : GamePlay (ACGGamePos C Q)) (times : Nat → Nat)
    (qs : Nat → Q) (ss : Nat → S) (ht : StrictMono times)
    (hsample : ∀ j, rho (times j) = .statePos (qs j) (ss j))
    (hstates : ∀ k q s, rho k = .statePos q s → ∃ j, times j = k)
    (hnotop : ∀ k, rho k ≠ .topPos) :
    (acgAcceptanceGame C M).win rho ↔ buchiCondition M.B qs := by
  have hvisits : ∀ k, acgBuchiSet M (rho k) → ∃ j, times j = k := by
    intro k hk
    cases he : rho k with
    | statePos q s => exact hstates k q s he
    | topPos => exact False.elim (hnotop k he)
    | modelPos _ _ => simpa only [he, acgBuchiSet] using hk
    | atomPos _ _ => simpa only [he, acgBuchiSet] using hk
    | boxChoice _ _ _ _ => simpa only [he, acgBuchiSet] using hk
    | diaChoice _ _ _ _ => simpa only [he, acgBuchiSet] using hk
    | botPos => simpa only [he, acgBuchiSet] using hk
  have h := buchi_sampling_iff (acgBuchiSet M) rho times ht hvisits
  change buchiCondition (acgBuchiSet M) rho ↔ _
  simpa only [buchiCondition, hsample, acgBuchiSet] using h

#print axioms atom_round_iff_coverage
#print axioms state_round_iff_coverage
#print axioms valid_run_node_round
#print axioms top_play_wins
#print axioms bot_play_loses
#print axioms buchi_sampling_iff
#print axioms state_sampling_buchi_iff

end ACGRunGame


namespace ACGRunGame

abbrev Node {Q S : Type} (r : ACGRun Q S) := {xs : List Nat // r.nodes xs}

/-- The stored node is retained throughout the intermediate vertices of one round. -/
def Safe {P Agt S Q : Type} (C : CGS P Agt S) (r : ACGRun Q S)
    (x : Node r) : ACGGamePos C Q → Prop
  | .statePos q s => r.label x.val = (q, s)
  | .modelPos s H => ∀ a, H a → acgAtomCoverage C (runChildLabels r x.val) s a
  | .atomPos s a => acgAtomCoverage C (runChildLabels r x.val) s a
  | .boxChoice s q A mu => ∀ nu : CoalitionMove C (complement A) s,
      runChildLabels r x.val (q, C.tau s (combineMoves C A s mu nu))
  | .diaChoice s q A nu => ∃ mu : CoalitionMove C A s,
      runChildLabels r x.val (q, C.tau s (combineMoves C A s mu nu))
  | .topPos => True
  | .botPos => False

/-- A state arrival must be a child of the PREVIOUS node, not merely have its label. -/
def NextSafe {P Agt S Q : Type} (C : CGS P Agt S) (r : ACGRun Q S)
    (x : Node r) (w : ACGGamePos C Q) : Prop :=
  match w with
  | .statePos q s => runChildLabels r x.val (q, s)
  | _ => Safe C r x w

noncomputable def advance {P Agt S Q : Type} (C : CGS P Agt S)
    (r : ACGRun Q S) (x : Node r) (_v w : ACGGamePos C Q) : Node r :=
  match w with
  | .statePos q s =>
    if h : runChildLabels r x.val (q, s) then
      ⟨x.val ++ [Classical.choose h], (Classical.choose_spec h).1⟩
    else x
  | _ => x

theorem advance_child {P Agt S Q : Type} (C : CGS P Agt S)
    (r : ACGRun Q S) (x : Node r) (v : ACGGamePos C Q) (q : Q) (s : S)
    (h : runChildLabels r x.val (q, s)) :
    (∃ k, (advance C r x v (.statePos q s)).val = x.val ++ [k]) ∧
      r.label (advance C r x v (.statePos q s)).val = (q, s) := by
  simp only [advance, dif_pos h]
  exact ⟨⟨Classical.choose h, rfl⟩, (Classical.choose_spec h).2⟩

theorem nextSafe_advance {P Agt S Q : Type} (C : CGS P Agt S)
    (r : ACGRun Q S) (x : Node r) (v w : ACGGamePos C Q)
    (h : NextSafe C r x w) : Safe C r (advance C r x v w) w := by
  cases w with
  | statePos q s => exact (advance_child C r x v q s h).2
  | modelPos _ _ => exact h
  | atomPos _ _ => exact h
  | boxChoice _ _ _ _ => exact h
  | diaChoice _ _ _ _ => exact h
  | topPos => exact h
  | botPos => exact h

theorem safe_acc_move {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r) (x : Node r) (v : ACGGamePos C Q)
    (hs : Safe C r x v) (ho : (acgArena C M).V_acc v) :
    ∃ w, acgE C M v w ∧ NextSafe C r x w := by
  cases v with
  | statePos q s =>
    obtain ⟨H, hH, hcov⟩ := hv.2 x.val x.property
    change r.label x.val = (q, s) at hs
    rw [hs] at hH hcov
    exact ⟨.modelPos s H, ⟨rfl, hH⟩, hcov⟩
  | atomPos s a =>
    cases a with
    | silent _ => exact False.elim ho
    | box q A =>
      obtain ⟨mu, hmu⟩ := hs
      exact ⟨.boxChoice s q A mu, ⟨rfl, rfl, rfl⟩, hmu⟩
    | diamond _ _ => exact False.elim ho
  | diaChoice s q A nu =>
    obtain ⟨mu, hmu⟩ := hs
    exact ⟨.statePos q (C.tau s (combineMoves C A s mu nu)),
      ⟨rfl, mu, rfl⟩, hmu⟩
  | topPos => exact ⟨.topPos, trivial, trivial⟩
  | modelPos _ _ => exact False.elim ho
  | boxChoice _ _ _ _ => exact False.elim ho
  | botPos => exact False.elim hs

theorem safe_rej_move {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (r : ACGRun Q S)
    (x : Node r) (v w : ACGGamePos C Q)
    (hs : Safe C r x v) (ho : (acgArena C M).V_rej v) (he : acgE C M v w) :
    NextSafe C r x w := by
  cases v with
  | statePos _ _ => exact False.elim ho
  | diaChoice _ _ _ _ => exact False.elim ho
  | topPos => exact False.elim ho
  | botPos => exact False.elim hs
  | modelPos s H =>
    cases w with
    | atomPos s' a =>
      obtain ⟨rfl, ha⟩ := he
      exact hs a ha
    | topPos => trivial
    | statePos _ _ => exact False.elim he
    | modelPos _ _ => exact False.elim he
    | boxChoice _ _ _ _ => exact False.elim he
    | diaChoice _ _ _ _ => exact False.elim he
    | botPos => exact False.elim he
  | atomPos s a =>
    cases a with
    | box _ _ => exact False.elim ho
    | silent q =>
      cases w with
      | statePos q' s' =>
        obtain ⟨rfl, rfl⟩ := he
        exact hs
      | modelPos _ _ => exact False.elim he
      | atomPos _ _ => exact False.elim he
      | boxChoice _ _ _ _ => exact False.elim he
      | diaChoice _ _ _ _ => exact False.elim he
      | topPos => exact False.elim he
      | botPos => exact False.elim he
    | diamond q A =>
      cases w with
      | diaChoice s' q' A' nu =>
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact hs nu
      | topPos => trivial
      | statePos _ _ => exact False.elim he
      | modelPos _ _ => exact False.elim he
      | atomPos _ _ => exact False.elim he
      | boxChoice _ _ _ _ => exact False.elim he
      | botPos => exact False.elim he
  | boxChoice s q A mu =>
    cases w with
    | statePos q' s' =>
      obtain ⟨rfl, nu, rfl⟩ := he
      exact hs nu
    | topPos => trivial
    | modelPos _ _ => exact False.elim he
    | atomPos _ _ => exact False.elim he
    | boxChoice _ _ _ _ => exact False.elim he
    | diaChoice _ _ _ _ => exact False.elim he
    | botPos => exact False.elim he

/-- Choices use the stored node. Off-invariant histories receive a legal default move. -/
noncomputable def chooseMove {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r) (x : Node r) (v : ACGGamePos C Q) :
    ACGGamePos C Q :=
  if h : Safe C r x v ∧ (acgArena C M).V_acc v then
    Classical.choose (safe_acc_move C M q0 s0 r hv x v h.1 h.2)
  else defaultGameMove (acgArena C M) v

theorem chooseMove_spec {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r) (x : Node r) (v : ACGGamePos C Q)
    (hs : Safe C r x v) (ho : (acgArena C M).V_acc v) :
    acgE C M v (chooseMove C M q0 s0 r hv x v) ∧
      NextSafe C r x (chooseMove C M q0 s0 r hv x v) := by
  simp only [chooseMove, dif_pos (And.intro hs ho)]
  exact Classical.choose_spec (safe_acc_move C M q0 s0 r hv x v hs ho)

theorem chooseMove_legal {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r) (x : Node r) (v : ACGGamePos C Q)
    (ho : (acgArena C M).V_acc v) :
    acgE C M v (chooseMove C M q0 s0 r hv x v) := by
  by_cases hs : Safe C r x v
  · exact (chooseMove_spec C M q0 s0 r hv x v hs ho).1
  · have hn : ¬ (Safe C r x v ∧ (acgArena C M).V_acc v) := fun h => hs h.1
    simp only [chooseMove, dif_neg hn]
    exact defaultGameMove_valid (acgArena C M) (acgArena C M).V_acc v ho

noncomputable def runStrategy {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r) : HistoryStrategy (ACGGamePos C Q) :=
  GameMemory.strategy (advance C r) ⟨[], r.root⟩ (chooseMove C M q0 s0 r hv)

theorem runStrategy_valid {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r) :
    validHistoryStrategy (acgArena C M) (acgArena C M).V_acc
      (runStrategy C M q0 s0 r hv) :=
  GameMemory.strategy_valid (acgArena C M) (advance C r) ⟨[], r.root⟩
    (chooseMove C M q0 s0 r hv) (chooseMove_legal C M q0 s0 r hv)

theorem runStrategy_invariant {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r)
    (rho : GamePlay (ACGGamePos C Q)) (hzero : rho 0 = .statePos q0 s0)
    (hcons : historyPlayConsistent (acgArena C M) (acgArena C M).V_acc
      (runStrategy C M q0 s0 r hv) rho) :
    ∀ n, Safe C r (GameMemory.trace (advance C r) ⟨[], r.root⟩ rho n) (rho n) := by
  apply GameMemory.invariant (acgArena C M) (advance C r) ⟨[], r.root⟩
    (chooseMove C M q0 s0 r hv) (Safe C r) (.statePos q0 s0) hv.1 ?_ ?_ rho hzero hcons
  · intro x v hs ho
    exact nextSafe_advance C r x v _ (chooseMove_spec C M q0 s0 r hv x v hs ho).2
  · intro x v w hs ho he
    exact nextSafe_advance C r x v w (safe_rej_move C M r x v w hs ho he)

theorem runStrategy_nextSafe {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r)
    (rho : GamePlay (ACGGamePos C Q)) (hzero : rho 0 = .statePos q0 s0)
    (hcons : historyPlayConsistent (acgArena C M) (acgArena C M).V_acc
      (runStrategy C M q0 s0 r hv) rho) (n : Nat) :
    NextSafe C r (GameMemory.trace (advance C r) ⟨[], r.root⟩ rho n) (rho (n + 1)) := by
  have hs := runStrategy_invariant C M q0 s0 r hv rho hzero hcons n
  rcases arena_owner_cases (acgArena C M) (rho n) with ha | hr
  · have he := hcons.2 n ha
    change rho (n + 1) = GameMemory.strategy (advance C r) ⟨[], r.root⟩
      (chooseMove C M q0 s0 r hv) ((List.range n).map rho) (rho n) at he
    rw [GameMemory.strategy_on_play] at he
    rw [he]
    exact (chooseMove_spec C M q0 s0 r hv _ _ hs ha).2
  · exact safe_rej_move C M r _ _ _ hs hr (hcons.1 n)

theorem runStrategy_state_arrival {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r)
    (rho : GamePlay (ACGGamePos C Q)) (hzero : rho 0 = .statePos q0 s0)
    (hcons : historyPlayConsistent (acgArena C M) (acgArena C M).V_acc
      (runStrategy C M q0 s0 r hv) rho) (n : Nat) (q : Q) (s : S)
    (he : rho (n + 1) = .statePos q s) :
    ∃ k, (GameMemory.trace (advance C r) ⟨[], r.root⟩ rho (n + 1)).val =
      (GameMemory.trace (advance C r) ⟨[], r.root⟩ rho n).val ++ [k] := by
  have hs := runStrategy_nextSafe C M q0 s0 r hv rho hzero hcons n
  rw [he] at hs
  change ∃ k, (advance C r _ (rho n) (rho (n + 1))).val = _
  rw [he]
  exact (advance_child C r _ (rho n) q s hs).1

theorem runStrategy_avoids_bot {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r)
    (rho : GamePlay (ACGGamePos C Q)) (hzero : rho 0 = .statePos q0 s0)
    (hcons : historyPlayConsistent (acgArena C M) (acgArena C M).V_acc
      (runStrategy C M q0 s0 r hv) rho) : ∀ n, rho n ≠ .botPos := by
  intro n he
  have hs := runStrategy_invariant C M q0 s0 r hv rho hzero hcons n
  rw [he] at hs
  exact hs

#print axioms advance_child
#print axioms safe_acc_move
#print axioms safe_rej_move
#print axioms runStrategy_valid
#print axioms runStrategy_invariant
#print axioms runStrategy_nextSafe
#print axioms runStrategy_state_arrival
#print axioms runStrategy_avoids_bot

end ACGRunGame


namespace ACGRunGame

def StateVertex {P Agt S Q : Type} {C : CGS P Agt S} : ACGGamePos C Q → Prop
  | .statePos _ _ => True
  | _ => False

def phase {P Agt S Q : Type} {C : CGS P Agt S} : ACGGamePos C Q → Nat
  | .statePos _ _ => 4
  | .modelPos _ _ => 3
  | .atomPos _ _ => 2
  | .boxChoice _ _ _ _ | .diaChoice _ _ _ _ => 1
  | .topPos | .botPos => 0

/-- Between state visits, a nonsink legal play strictly decreases the round phase. -/
theorem phase_drop {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (v w : ACGGamePos C Q)
    (he : acgE C M v w) (hs : ¬ StateVertex w)
    (ht : w ≠ .topPos) (hb : w ≠ .botPos) : phase w < phase v := by
  cases v with
  | atomPos s a => cases a <;> cases w <;> simp_all [acgE, phase, StateVertex]
  | statePos q s => cases w <;> simp_all [acgE, phase, StateVertex]
  | modelPos s H => cases w <;> simp_all [acgE, phase, StateVertex]
  | boxChoice s q A mu => cases w <;> simp_all [acgE, phase, StateVertex]
  | diaChoice s q A nu => cases w <;> simp_all [acgE, phase, StateVertex]
  | topPos => cases w <;> simp_all [acgE, phase, StateVertex]
  | botPos => cases w <;> simp_all [acgE, phase, StateVertex]

theorem nonsink_future_state {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (rho : GamePlay (ACGGamePos C Q))
    (hv : validPlay (acgArena C M) rho)
    (ht : ∀ n, rho n ≠ .topPos) (hb : ∀ n, rho n ≠ .botPos) :
    ∀ n, ∃ j, n < j ∧ StateVertex (rho j) := by
  have aux : ∀ k n, phase (rho n) = k → ∃ j, n ≤ j ∧ StateVertex (rho j) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hn
      by_cases hs : StateVertex (rho n)
      · exact ⟨n, Nat.le_refl _, hs⟩
      · by_cases hs' : StateVertex (rho (n + 1))
        · exact ⟨n + 1, Nat.le_succ _, hs'⟩
        · have hd := phase_drop C M _ _ (hv n) hs' (ht (n + 1)) (hb (n + 1))
          rw [hn] at hd
          obtain ⟨j, hj, hstate⟩ := ih _ hd (n + 1) rfl
          exact ⟨j, by omega, hstate⟩
  intro n
  obtain ⟨j, hj, hs⟩ := aux (phase (rho (n + 1))) (n + 1) rfl
  exact ⟨j, by omega, hs⟩

theorem advance_nonstate {P Agt S Q : Type} (C : CGS P Agt S)
    (r : ACGRun Q S) (x : Node r) (v w : ACGGamePos C Q)
    (h : ¬ StateVertex w) : advance C r x v w = x := by
  cases w <;> simp_all [StateVertex, advance]

theorem trace_stays_between_states {P Agt S Q : Type} (C : CGS P Agt S)
    (r : ACGRun Q S) (rho : GamePlay (ACGGamePos C Q)) (n d : Nat)
    (h : ∀ k, n < k → k ≤ n + d → ¬ StateVertex (rho k)) :
    GameMemory.trace (advance C r) ⟨[], r.root⟩ rho (n + d) =
      GameMemory.trace (advance C r) ⟨[], r.root⟩ rho n := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change GameMemory.trace (advance C r) ⟨[], r.root⟩ rho ((n + d) + 1) = _
    rw [GameMemory.trace]
    rw [advance_nonstate C r _ _ _ (h (n + d + 1) (by omega) (by omega))]
    exact ih (fun k hk hk' => h k hk (by omega))

theorem safe_state_buchi {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (r : ACGRun Q S) (x : Node r)
    (v : ACGGamePos C Q) (hs : StateVertex v) (hi : Safe C r x v)
    (hB : M.B (r.label x.val).1) : acgBuchiSet M v := by
  cases v with
  | statePos q s =>
    change r.label x.val = (q, s) at hi
    rw [hi] at hB
    exact hB
  | modelPos _ _ => exact False.elim hs
  | atomPos _ _ => exact False.elim hs
  | boxChoice _ _ _ _ => exact False.elim hs
  | diaChoice _ _ _ _ => exact False.elim hs
  | topPos => exact False.elim hs
  | botPos => exact False.elim hs

/-- Every compatible nonsink play determines a genuine infinite branch of the original run. -/
theorem runStrategy_wins {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q0 : Q) (s0 : S) (r : ACGRun Q S)
    (hv : validACGRunFrom C M q0 s0 r) (ha : acceptingACGRun M r) :
    HistoryWinningStrategyAcc (acgAcceptanceGame C M)
      (runStrategy C M q0 s0 r hv) (.statePos q0 s0) := by
  classical
  refine ⟨runStrategy_valid C M q0 s0 r hv, ?_⟩
  rintro rho ⟨hzero, hcons⟩
  by_cases htop : ∃ n, rho n = .topPos
  · obtain ⟨n, hn⟩ := htop
    exact top_play_wins C M rho hcons.1 n hn
  · have hnotop : ∀ n, rho n ≠ .topPos := fun n hn => htop ⟨n, hn⟩
    have hnotbot := runStrategy_avoids_bot C M q0 s0 r hv rho hzero hcons
    have future : ∀ n : Nat, ∃ j : Nat, n < j ∧ StateVertex (rho j) :=
      nonsink_future_state C M rho hcons.1 hnotop hnotbot
    let next (n : Nat) : Nat := Nat.find (future n)
    have hnext (n : Nat) : n < next n ∧ StateVertex (rho (next n)) := Nat.find_spec (future n)
    have hminimal (n k : Nat) (hk : k < next n) :
        ¬ (n < k ∧ StateVertex (rho k)) :=
      Nat.find_min (future n) hk
    let times : Nat → Nat := Nat.rec 0 (fun _ t => next t)
    have hstep (n : Nat) : times n < times (n + 1) := (hnext (times n)).1
    have hstates : ∀ n, StateVertex (rho (times n)) := by
      intro n
      cases n with
      | zero => change StateVertex (rho 0); rw [hzero]; trivial
      | succ n => exact (hnext (times n)).2
    have hid : ∀ n, n ≤ times n := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (hstep n)
    let mem := GameMemory.trace (advance C r) ⟨[], r.root⟩ rho
    let branch : Nat → List Nat := fun n => (mem (times n)).val
    have hbranch : RunBranch r branch := by
      refine ⟨rfl, fun n => (mem (times n)).property, ?_⟩
      intro n
      let a : Nat := times n
      let b : Nat := times (n + 1)
      have hab : a < b := hstep n
      have hb : 0 < b := by omega
      have hgap : ∀ k, a < k → k ≤ a + (b - 1 - a) → ¬ StateVertex (rho k) := by
        intro k hak hkb hk
        have hlt : k < next a := by
          change k < b
          omega
        exact hminimal a k hlt ⟨hak, hk⟩
      have hm : mem (b - 1) = mem a := by
        have h := trace_stays_between_states C r rho a (b - 1 - a) hgap
        have he : a + (b - 1 - a) = b - 1 := by omega
        rw [he] at h
        exact h
      have hstate : StateVertex (rho b) := hstates (n + 1)
      obtain ⟨q, s, hqs⟩ : ∃ q s, rho b = ACGGamePos.statePos q s := by
        cases he : rho b <;> simp_all [StateVertex]
      have he : b - 1 + 1 = b := by omega
      have hchild := runStrategy_state_arrival C M q0 s0 r hv rho hzero hcons
        (b - 1) q s (by rw [he]; exact hqs)
      change ∃ k, (mem (b - 1 + 1)).val = (mem (b - 1)).val ++ [k] at hchild
      rw [he, hm] at hchild
      exact hchild
    intro n
    obtain ⟨j, hj, hB⟩ := ha branch hbranch n
    refine ⟨times j, Nat.le_trans hj (hid j), ?_⟩
    exact safe_state_buchi C M r (mem (times j)) (rho (times j)) (hstates j)
      (runStrategy_invariant C M q0 s0 r hv rho hzero hcons (times j)) hB

/-- Global forward correspondence; no positional determinacy or finiteness is assumed. -/
theorem run_implies_history {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (h : AcceptsCGSByRunFrom C M q s) : AcceptsCGSByHistoryFrom C M q s := by
  obtain ⟨r, hv, ha⟩ := h
  exact ⟨runStrategy C M q s r hv, runStrategy_wins C M q s r hv ha⟩

#print axioms phase_drop
#print axioms nonsink_future_state
#print axioms trace_stays_between_states
#print axioms runStrategy_wins
#print axioms run_implies_history

end ACGRunGame


namespace ACGHistoryRun

theorem bot_not_winning {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q)) :
    ¬ HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma .botPos := by
  intro hw
  obtain ⟨rho, hz, hc⟩ := GameHistory.consistent_play_exists (acgArena C M) sigma .botPos hw.1
  exact ACGRunGame.bot_play_loses C M rho hc.1 0 hz (hw.2 rho ⟨hz, hc⟩)

/-- The actual model chosen by the strategy, with its actual residual strategy. -/
theorem winning_state_model {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (sigma : HistoryStrategy (ACGGamePos C Q))
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)) :
    ∃ H : StrategicAtom Q Agt → Prop,
      sigma [] (.statePos q s) = .modelPos s H ∧
      evalPosBool H (M.delta q (C.labeling s)) ∧
      HistoryWinningStrategyAcc (acgAcceptanceGame C M)
        (GameHistory.after sigma (.statePos q s)) (.modelPos s H) := by
  have he := hw.1 [] (.statePos q s) trivial
  have hn := GameHistory.winning_chosen_successor (acgArena C M) (acgBuchiSet M)
    sigma (.statePos q s) hw trivial
  rcases acgE_state_inv he with ⟨H, hH, hd⟩ | hb
  · rw [hH] at hn
    exact ⟨H, hH, hd, hn⟩
  · rw [hb] at hn
    exact False.elim (bot_not_winning C M _ hn)

/-- Finite pruning retains the ORIGINAL model vertex in every residual history. -/
theorem winning_state_finite_model {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (sigma : HistoryStrategy (ACGGamePos C Q))
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)) :
    ∃ (H : StrategicAtom Q Agt → Prop) (xs : List (StrategicAtom Q Agt)),
      sigma [] (.statePos q s) = .modelPos s H ∧
      evalPosBool (fun a => a ∈ xs) (M.delta q (C.labeling s)) ∧
      ∀ a, a ∈ xs → H a ∧
        HistoryWinningStrategyAcc (acgAcceptanceGame C M)
          (GameHistory.after (GameHistory.after sigma (.statePos q s)) (.modelPos s H))
          (.atomPos s a) := by
  obtain ⟨H, hH, hd, hwin⟩ := winning_state_model C M q s sigma hw
  obtain ⟨xs, hsub, hxs⟩ := evalPosBool_finite_support H (M.delta q (C.labeling s)) hd
  refine ⟨H, xs, hH, hxs, ?_⟩
  intro a ha
  exact ⟨hsub a ha, GameHistory.winning_reject_successor (acgArena C M) (acgBuchiSet M)
    (GameHistory.after sigma (.statePos q s)) (.modelPos s H) (.atomPos s a)
    hwin trivial ⟨rfl, hsub a ha⟩⟩

theorem dia_response_inv {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (s : S) (q : Q) (A : Agt → Prop)
    (nu : CoalitionMove C (complement A) s) (v : ACGGamePos C Q)
    (he : acgE C M (.diaChoice s q A nu) v) :
    (∃ mu : CoalitionMove C A s,
      v = .statePos q (C.tau s (combineMoves C A s mu nu))) ∨ v = .botPos := by
  cases v with
  | statePos q' s' =>
    obtain ⟨rfl, mu, rfl⟩ := he
    exact Or.inl ⟨mu, rfl⟩
  | botPos => exact Or.inr rfl
  | modelPos _ _ => exact False.elim he
  | atomPos _ _ => exact False.elim he
  | boxChoice _ _ _ _ => exact False.elim he
  | diaChoice _ _ _ _ => exact False.elim he
  | topPos => exact False.elim he

/-- Necessary coverage by history-accepted successor configurations.
The proofs of winning continuations retain the preceding game vertices. -/
theorem winning_atom_coverage {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (s : S) (a : StrategicAtom Q Agt)
    (sigma : HistoryStrategy (ACGGamePos C Q))
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.atomPos s a)) :
    acgAtomCoverage C (fun z => AcceptsCGSByHistoryFrom C M z.1 z.2) s a := by
  cases a with
  | silent q =>
    exact ⟨GameHistory.after sigma (.atomPos s (.silent q)),
      GameHistory.winning_reject_successor (acgArena C M) (acgBuchiSet M) sigma
        (.atomPos s (.silent q)) (.statePos q s) hw trivial ⟨rfl, rfl⟩⟩
  | box q A =>
    have he := hw.1 [] (.atomPos s (.box q A)) trivial
    have hn := GameHistory.winning_chosen_successor (acgArena C M) (acgBuchiSet M)
      sigma (.atomPos s (.box q A)) hw trivial
    rcases acgE_box_inv he with ⟨mu, hmu⟩ | hb
    · rw [hmu] at hn
      refine ⟨mu, ?_⟩
      intro nu
      exact ⟨GameHistory.after (GameHistory.after sigma (.atomPos s (.box q A)))
          (.boxChoice s q A mu),
        GameHistory.winning_reject_successor (acgArena C M) (acgBuchiSet M)
          (GameHistory.after sigma (.atomPos s (.box q A))) (.boxChoice s q A mu)
          (.statePos q (C.tau s (combineMoves C A s mu nu)))
          hn trivial ⟨rfl, nu, rfl⟩⟩
    · rw [hb] at hn
      exact False.elim (bot_not_winning C M _ hn)
  | diamond q A =>
    intro nu
    let tau := GameHistory.after sigma (.atomPos s (.diamond q A))
    have ht : HistoryWinningStrategyAcc (acgAcceptanceGame C M) tau (.diaChoice s q A nu) :=
      GameHistory.winning_reject_successor (acgArena C M) (acgBuchiSet M) sigma
        (.atomPos s (.diamond q A)) (.diaChoice s q A nu) hw trivial ⟨rfl, rfl, rfl⟩
    have he := ht.1 [] (.diaChoice s q A nu) trivial
    have hn := GameHistory.winning_chosen_successor (acgArena C M) (acgBuchiSet M)
      tau (.diaChoice s q A nu) ht trivial
    rcases dia_response_inv C M s q A nu _ he with ⟨mu, hmu⟩ | hb
    · rw [hmu] at hn
      exact ⟨mu, GameHistory.after tau (.diaChoice s q A nu), hn⟩
    · rw [hb] at hn
      exact False.elim (bot_not_winning C M _ hn)

theorem history_acceptance_root_condition {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (h : AcceptsCGSByHistoryFrom C M q s) :
    evalPosBool (acgAtomCoverage C (fun z => AcceptsCGSByHistoryFrom C M z.1 z.2) s)
      (M.delta q (C.labeling s)) := by
  obtain ⟨sigma, hw⟩ := h
  obtain ⟨H, xs, _, hd, hc⟩ := winning_state_finite_model C M q s sigma hw
  exact evalPosBool_mono (fun a ha =>
    winning_atom_coverage C M s a _ (hc a ha).2) _ hd

#print axioms bot_not_winning
#print axioms winning_state_model
#print axioms winning_state_finite_model
#print axioms winning_atom_coverage
#print axioms history_acceptance_root_condition

end ACGHistoryRun


namespace ACGHistoryRun

/-- A prospective run node keeps the full prefix of one fixed game strategy. -/
structure StateHistory {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (start : ACGGamePos C Q) where
  history : List (ACGGamePos C Q)
  state : Q
  cgsState : S
  reachable : GameHistory.Reach (acgArena C M) sigma start history
    (.statePos state cgsState)

def rootStateHistory {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (q : Q) (s : S) : StateHistory C M sigma (.statePos q s) :=
  ⟨[], q, s, GameHistory.Reach.root⟩

theorem reachable_not_bot {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (start : ACGGamePos C Q)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma start)
    (h : List (ACGGamePos C Q)) :
    ¬ GameHistory.Reach (acgArena C M) sigma start h .botPos := by
  intro hr
  exact bot_not_winning C M _ (GameHistory.winning_after_history
    (acgArena C M) (acgBuchiSet M) sigma start hw h .botPos hr)

/-- An atom is resolved in one or two edges of the ORIGINAL strategy.
No intermediate vertex contributes a Büchi visit. -/
theorem winning_atom_segments {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (start : ACGGamePos C Q)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma start)
    (h : List (ACGGamePos C Q)) (s : S) (a : StrategicAtom Q Agt)
    (hr : GameHistory.Reach (acgArena C M) sigma start h (.atomPos s a)) :
    acgAtomCoverage C (fun z => ∃ xs,
      GameHistory.Segment (acgArena C M) sigma h (.atomPos s a) xs
        (.statePos z.1 z.2) ∧
      (xs.length = 1 ∨ xs.length = 2) ∧
      ∀ v, v ∈ xs → ¬ acgBuchiSet M v) s a := by
  cases a with
  | silent q =>
    refine ⟨[.atomPos s (.silent q)],
      GameHistory.Segment.cons
        (show (acgArena C M).E (.atomPos s (.silent q)) (.statePos q s) from ⟨rfl, rfl⟩) (fun ho => False.elim ho)
        (GameHistory.Segment.nil _ _), Or.inl rfl, ?_⟩
    intro v hv
    rcases List.mem_singleton.mp hv with rfl
    exact fun hf => hf
  | box q A =>
    have he := hw.1 h (.atomPos s (.box q A)) trivial
    have hn := GameHistory.Reach.step hr he (fun _ => rfl)
    rcases acgE_box_inv he with ⟨mu, hmu⟩ | hb
    · refine ⟨mu, ?_⟩
      intro nu
      refine ⟨[.atomPos s (.box q A), .boxChoice s q A mu],
        GameHistory.Segment.cons
          (show (acgArena C M).E (.atomPos s (.box q A)) (.boxChoice s q A mu) from ⟨rfl, rfl, rfl⟩) (fun _ => hmu.symm)
          (GameHistory.Segment.cons
            (show (acgArena C M).E (.boxChoice s q A mu)
              (.statePos q (C.tau s (combineMoves C A s mu nu))) from ⟨rfl, nu, rfl⟩) (fun ho => False.elim ho)
            (GameHistory.Segment.nil _ _)), Or.inr rfl, ?_⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact fun hf => hf
    · rw [hb] at hn
      exact False.elim (reachable_not_bot C M sigma start hw _ hn)
  | diamond q A =>
    intro nu
    let d : ACGGamePos C Q := .diaChoice s q A nu
    have hd : (acgArena C M).E (.atomPos s (.diamond q A)) d := ⟨rfl, rfl, rfl⟩
    have hr' := GameHistory.Reach.step hr hd (fun ho => False.elim ho)
    have he := hw.1 (h ++ [.atomPos s (.diamond q A)]) d trivial
    have hn := GameHistory.Reach.step hr' he (fun _ => rfl)
    rcases dia_response_inv C M s q A nu _ he with ⟨mu, hmu⟩ | hb
    · refine ⟨mu, [.atomPos s (.diamond q A), d],
        GameHistory.Segment.cons hd (fun ho => False.elim ho)
          (GameHistory.Segment.cons
            (show (acgArena C M).E d (.statePos q (C.tau s (combineMoves C A s mu nu)))
              from ⟨rfl, mu, rfl⟩) (fun _ => hmu.symm)
            (GameHistory.Segment.nil _ _)), Or.inr rfl, ?_⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact fun hf => hf
    · rw [hb] at hn
      exact False.elim (reachable_not_bot C M sigma start hw _ hn)

/-- A full round, with its exact game prefix and no intermediate Büchi visits.
The source state is included in the chunk; the destination is excluded. -/
def Round {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    {start : ACGGamePos C Q} (x : StateHistory C M sigma start) (xs : List (ACGGamePos C Q))
    (q : Q) (s : S) : Prop :=
  GameHistory.Segment (acgArena C M) sigma x.history
    (.statePos x.state x.cgsState) xs (.statePos q s) ∧
  (xs.length = 3 ∨ xs.length = 4) ∧
  ∃ tail, xs = .statePos x.state x.cgsState :: tail ∧
    ∀ v, v ∈ tail → ¬ acgBuchiSet M v

def extendStateHistory {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    {start : ACGGamePos C Q} (x : StateHistory C M sigma start) (xs : List (ACGGamePos C Q))
    (q : Q) (s : S) (hr : Round C M sigma x xs q s) :
    StateHistory C M sigma start :=
  ⟨x.history ++ xs, q, s, hr.1.reach x.reachable⟩

theorem round_progress {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    {start : ACGGamePos C Q} (x : StateHistory C M sigma start) (xs : List (ACGGamePos C Q))
    (q : Q) (s : S) (hr : Round C M sigma x xs q s) :
    x.history.length < (extendStateHistory C M sigma x xs q s hr).history.length := by
  change x.history.length < (x.history ++ xs).length
  rw [List.length_append]
  rcases hr.2.1 with h | h <;> omega

/-- Every reachable state has a finite satisfying atom support covered by
complete rounds of the same strategy. This is not yet an accepting run. -/
theorem state_round_support {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (start : ACGGamePos C Q)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma start)
    (x : StateHistory C M sigma start) :
    ∃ atoms : List (StrategicAtom Q Agt),
      evalPosBool (fun a => a ∈ atoms) (M.delta x.state (C.labeling x.cgsState)) ∧
      ∀ a, a ∈ atoms → acgAtomCoverage C (fun z =>
        ∃ xs, Round C M sigma x xs z.1 z.2) x.cgsState a := by
  have hx := GameHistory.winning_after_history (acgArena C M) (acgBuchiSet M)
    sigma start hw x.history (.statePos x.state x.cgsState) x.reachable
  obtain ⟨H, hH, hd, _⟩ := winning_state_model C M x.state x.cgsState _ hx
  have hmodel : sigma x.history (.statePos x.state x.cgsState) =
      .modelPos x.cgsState H := by
    simpa only [GameHistory.afterHistory, List.append_nil] using hH
  obtain ⟨atoms, hsub, hsat⟩ := evalPosBool_finite_support H _ hd
  refine ⟨atoms, hsat, ?_⟩
  intro a ha
  let v : ACGGamePos C Q := .statePos x.state x.cgsState
  let m : ACGGamePos C Q := .modelPos x.cgsState H
  let h := (x.history ++ [v]) ++ [m]
  have hrm : GameHistory.Reach (acgArena C M) sigma start (x.history ++ [v]) m :=
    GameHistory.Reach.step x.reachable ⟨rfl, hd⟩ (fun _ => hmodel.symm)
  have hra : GameHistory.Reach (acgArena C M) sigma start h (.atomPos x.cgsState a) :=
    GameHistory.Reach.step hrm ⟨rfl, hsub a ha⟩ (fun ho => False.elim ho)
  have hc := winning_atom_segments C M sigma start hw h x.cgsState a hra
  have lift : ∀ z : Q × S, (∃ xs,
      GameHistory.Segment (acgArena C M) sigma h (.atomPos x.cgsState a) xs
        (.statePos z.1 z.2) ∧
      (xs.length = 1 ∨ xs.length = 2) ∧
      ∀ w, w ∈ xs → ¬ acgBuchiSet M w) →
      ∃ xs, Round C M sigma x xs z.1 z.2 := by
    rintro z ⟨xs, hs, hlen, hb⟩
    refine ⟨v :: m :: xs,
      GameHistory.Segment.cons
        (show (acgArena C M).E v m from ⟨rfl, hd⟩) (fun _ => hmodel.symm)
        (GameHistory.Segment.cons
          (show (acgArena C M).E m (.atomPos x.cgsState a) from ⟨rfl, hsub a ha⟩) (fun ho => False.elim ho) hs),
      ?_, m :: xs, rfl, ?_⟩
    · simp only [List.length_cons]
      rcases hlen with hlen | hlen
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact fun hf => hf
      · exact hb w hw
  cases a with
  | silent q => exact lift _ hc
  | box q A =>
    obtain ⟨mu, hmu⟩ := hc
    exact ⟨mu, fun nu => lift _ (hmu nu)⟩
  | diamond q A =>
    intro nu
    obtain ⟨mu, hmu⟩ := hc nu
    exact ⟨mu, lift _ hmu⟩

#print axioms reachable_not_bot
#print axioms winning_atom_segments
#print axioms round_progress
#print axioms state_round_support

end ACGHistoryRun


namespace ACGHistoryRun

/-- Finite agents suffice to cover one atom by finitely many permitted labels.
States and the permitted-label predicate need not be finite. -/
theorem atom_finite_labels {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (L : Q × S → Prop) (s : S) (a : StrategicAtom Q Agt)
    (hc : acgAtomCoverage C L s a) :
    ∃ zs : List (Q × S), (∀ z, z ∈ zs → L z) ∧
      acgAtomCoverage C (fun z => z ∈ zs) s a := by
  classical
  cases a with
  | silent q =>
    refine ⟨[(q, s)], ?_, by simp [acgAtomCoverage]⟩
    intro z hz
    rcases List.mem_singleton.mp hz with rfl
    exact hc
  | box q A =>
    obtain ⟨mu, hmu⟩ := hc
    letI : Finite (CoalitionMove C (complement A) s) := finite_coalition_moves C _ s
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (CoalitionMove C (complement A) s)
    let f (i : Fin n) : Q × S := (q, C.tau s (combineMoves C A s mu (e.symm i)))
    refine ⟨List.ofFn f, ?_, mu, ?_⟩
    · intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact hmu (e.symm i)
    · intro nu
      apply List.mem_ofFn.mpr
      exact ⟨e nu, by simp only [f, Equiv.symm_apply_apply]⟩
  | diamond q A =>
    let mu (nu : CoalitionMove C (complement A) s) := Classical.choose (hc nu)
    have hmu (nu : CoalitionMove C (complement A) s) :
        L (q, C.tau s (combineMoves C A s (mu nu) nu)) := Classical.choose_spec (hc nu)
    letI : Finite (CoalitionMove C (complement A) s) := finite_coalition_moves C _ s
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (CoalitionMove C (complement A) s)
    let f (i : Fin n) : Q × S :=
      (q, C.tau s (combineMoves C A s (mu (e.symm i)) (e.symm i)))
    refine ⟨List.ofFn f, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact hmu (e.symm i)
    · intro nu
      refine ⟨mu nu, List.mem_ofFn.mpr ?_⟩
      exact ⟨e nu, by simp only [f, Equiv.symm_apply_apply]⟩

/-- Positive transitions admit a finite family of permitted successor labels.
This does not assert minimality, decidability, or a running-time bound. -/
theorem transition_finite_labels {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (L : Q × S → Prop) (s : S) (f : PosBool (StrategicAtom Q Agt))
    (hf : evalPosBool (acgAtomCoverage C L s) f) :
    ∃ zs : List (Q × S), (∀ z, z ∈ zs → L z) ∧
      evalPosBool (acgAtomCoverage C (fun z => z ∈ zs) s) f := by
  induction f with
  | top => exact ⟨[], fun z hz => False.elim (List.not_mem_nil hz), trivial⟩
  | bot => exact False.elim hf
  | var a => exact atom_finite_labels C L s a hf
  | and f g ihf ihg =>
    obtain ⟨xs, hx, hxf⟩ := ihf hf.1
    obtain ⟨ys, hy, hyg⟩ := ihg hf.2
    refine ⟨xs ++ ys, ?_, ?_, ?_⟩
    · intro z hz
      exact (List.mem_append.mp hz).elim (hx z) (hy z)
    · exact evalPosBool_mono (fun a ha =>
        ACGRunOps.coverage_mono C _ _ (fun z hz => List.mem_append.mpr (Or.inl hz)) s a ha) f hxf
    · exact evalPosBool_mono (fun a ha =>
        ACGRunOps.coverage_mono C _ _ (fun z hz => List.mem_append.mpr (Or.inr hz)) s a ha) g hyg
  | or f g ihf ihg =>
    rcases hf with hf | hg
    · obtain ⟨xs, hx, hxf⟩ := ihf hf
      exact ⟨xs, hx, Or.inl hxf⟩
    · obtain ⟨ys, hy, hyg⟩ := ihg hg
      exact ⟨ys, hy, Or.inr hyg⟩

/-- An enumerated family of children, each carrying the exact round that
extends the parent's absolute history. Arity zero is allowed. -/
structure ChildFamily {P Agt S Q : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    {start : ACGGamePos C Q} (x : StateHistory C M sigma start) where
  arity : Nat
  child : Fin arity → StateHistory C M sigma start
  chunk : Fin arity → List (ACGGamePos C Q)
  round : ∀ i, Round C M sigma x (chunk i) (child i).state (child i).cgsState
  history_eq : ∀ i, (child i).history = x.history ++ chunk i
  coverage : evalPosBool (acgAtomCoverage C (fun z =>
    ∃ i, ((child i).state, (child i).cgsState) = z) x.cgsState)
    (M.delta x.state (C.labeling x.cgsState))

theorem child_family_exists {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (start : ACGGamePos C Q)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma start)
    (x : StateHistory C M sigma start) : Nonempty (ChildFamily C M sigma x) := by
  classical
  let L (z : Q × S) := ∃ xs, Round C M sigma x xs z.1 z.2
  obtain ⟨atoms, hsat, hcover⟩ := state_round_support C M sigma start hw x
  have hdelta : evalPosBool (acgAtomCoverage C L x.cgsState)
      (M.delta x.state (C.labeling x.cgsState)) :=
    evalPosBool_mono hcover _ hsat
  obtain ⟨zs, hz, hzs⟩ := transition_finite_labels C L x.cgsState _ hdelta
  have witnesses (i : Fin zs.length) : ∃ xs, Round C M sigma x xs (zs.get i).1 (zs.get i).2 :=
    hz (zs.get i) (List.get_mem zs i)
  let chunk (i : Fin zs.length) := Classical.choose (witnesses i)
  have hround (i : Fin zs.length) :
      Round C M sigma x (chunk i) (zs.get i).1 (zs.get i).2 :=
    Classical.choose_spec (witnesses i)
  let child (i : Fin zs.length) : StateHistory C M sigma start :=
    extendStateHistory C M sigma x (chunk i) (zs.get i).1 (zs.get i).2 (hround i)
  refine ⟨⟨zs.length, child, chunk, hround, fun _ => rfl, ?_⟩⟩
  apply evalPosBool_mono (fun a ha => ACGRunOps.coverage_mono C _ _ ?_ x.cgsState a ha) _ hzs
  intro z hz
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hz
  exact ⟨i, hi⟩

/-- A fixed choice at every reachable node; all choices concern one sigma. -/
noncomputable def chosenChildFamily {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (start : ACGGamePos C Q)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma start)
    (x : StateHistory C M sigma start) : ChildFamily C M sigma x :=
  Classical.choice (child_family_exists C M sigma start hw x)

#print axioms atom_finite_labels
#print axioms transition_finite_labels
#print axioms child_family_exists

end ACGHistoryRun


namespace ACGHistoryRun

noncomputable def unfoldedRun {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (q : Q) (s : S)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)) :
    ACGRun Q S :=
  FiniteUnfold.tree
    (fun x => (chosenChildFamily C M sigma (.statePos q s) hw x).arity)
    (fun x i => (chosenChildFamily C M sigma (.statePos q s) hw x).child i)
    (fun x => (x.state, x.cgsState))
    (rootStateHistory C M sigma q s)

/-- The unfolded tree satisfies all ACG transition conditions.
Acceptance of its infinite branches is a separate obligation. -/
theorem unfoldedRun_valid {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (q : Q) (s : S)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)) :
    validACGRunFrom C M q s (unfoldedRun C M sigma q s hw) := by
  let family := chosenChildFamily C M sigma (.statePos q s) hw
  let arity := fun x => (family x).arity
  let next := fun x i => (family x).child i
  let label := fun x : StateHistory C M sigma (.statePos q s) => (x.state, x.cgsState)
  let initial := rootStateHistory C M sigma q s
  change validACGRunFrom C M q s (FiniteUnfold.tree arity next label initial)
  refine ⟨rfl, ?_⟩
  intro node hn
  obtain ⟨x, hx⟩ := hn
  have hl := FiniteUnfold.label_at arity next label initial node x hx
  rw [hl]
  refine ⟨acgAtomCoverage C (runChildLabels (FiniteUnfold.tree arity next label initial) node)
    x.cgsState, ?_, fun a ha => ha⟩
  apply evalPosBool_mono (fun a ha => ACGRunOps.coverage_mono C _ _ ?_ x.cgsState a ha)
    _ (family x).coverage
  intro z hz
  exact (FiniteUnfold.child_labels arity next label initial node x hx z).mpr hz

#print axioms unfoldedRun_valid

end ACGHistoryRun


namespace ACGHistoryRun

/-- A branch retains the exact system nodes and round chunks used in its unfolding. -/
structure BranchHistory {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (q : Q) (s : S)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s))
    (b : Nat → List Nat) where
  node : Nat → StateHistory C M sigma (.statePos q s)
  chunk : Nat → List (ACGGamePos C Q)
  root_eq : node 0 = rootStateHistory C M sigma q s
  label_eq : ∀ n, (unfoldedRun C M sigma q s hw).label (b n) =
    ((node n).state, (node n).cgsState)
  round : ∀ n, Round C M sigma (node n) (chunk n)
    (node (n + 1)).state (node (n + 1)).cgsState
  history_eq : ∀ n, (node (n + 1)).history = (node n).history ++ chunk n

theorem branch_history_exists {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (q : Q) (s : S)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s))
    (b : Nat → List Nat) (hb : RunBranch (unfoldedRun C M sigma q s hw) b) :
    Nonempty (BranchHistory C M sigma q s hw b) := by
  classical
  let family := chosenChildFamily C M sigma (.statePos q s) hw
  let arity := fun x => (family x).arity
  let next := fun x i => (family x).child i
  let label := fun x : StateHistory C M sigma (.statePos q s) => (x.state, x.cgsState)
  let initial := rootStateHistory C M sigma q s
  let x := FiniteUnfold.branchState arity next label initial b hb
  have hstep (n : Nat) : ∃ i : Fin (arity (x n)), x (n + 1) = next (x n) i :=
    FiniteUnfold.branchState_step arity next label initial b hb n
  let idx (n : Nat) := Classical.choose (hstep n)
  have hn (n : Nat) : x (n + 1) = (family (x n)).child (idx n) :=
    Classical.choose_spec (hstep n)
  let chunk := fun n => (family (x n)).chunk (idx n)
  refine ⟨⟨x, chunk, FiniteUnfold.branchState_root arity next label initial b hb,
    ?_, ?_, ?_⟩⟩
  · intro n
    exact FiniteUnfold.label_at arity next label initial (b n) (x n)
      (FiniteUnfold.branchState_spec arity next label initial b hb n)
  · intro n
    rw [hn n]
    exact (family (x n)).round (idx n)
  · intro n
    rw [hn n]
    exact (family (x n)).history_eq (idx n)

theorem BranchHistory.length_bounds {P Agt S Q : Type} [Finite Agt] {C : CGS P Agt S}
    {M : ACG (P → Prop) Agt Q} {sigma : HistoryStrategy (ACGGamePos C Q)}
    {q : Q} {s : S}
    {hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)}
    {b : Nat → List Nat} (R : BranchHistory C M sigma q s hw b) (n : Nat) :
    3 * n ≤ (R.node n).history.length ∧ (R.node n).history.length ≤ 4 * n := by
  induction n with
  | zero => simp only [R.root_eq, rootStateHistory, List.length_nil, Nat.mul_zero, le_refl, and_self]
  | succ n ih =>
    rw [R.history_eq, List.length_append]
    rcases (R.round n).2.1 with hlen | hlen <;> omega

theorem BranchHistory.histories_nested {P Agt S Q : Type} [Finite Agt] {C : CGS P Agt S}
    {M : ACG (P → Prop) Agt Q} {sigma : HistoryStrategy (ACGGamePos C Q)}
    {q : Q} {s : S}
    {hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)}
    {b : Nat → List Nat} (R : BranchHistory C M sigma q s hw b)
    (m n : Nat) (hmn : m ≤ n) :
    ∃ tail, (R.node n).history = (R.node m).history ++ tail := by
  have aux : ∀ k, ∃ tail, (R.node (m + k)).history = (R.node m).history ++ tail := by
    intro k
    induction k with
    | zero => exact ⟨[], by simp only [Nat.add_zero, List.append_nil]⟩
    | succ k ih =>
      obtain ⟨tail, ht⟩ := ih
      refine ⟨tail ++ R.chunk (m + k), ?_⟩
      change (R.node ((m + k) + 1)).history = _
      rw [R.history_eq, ht, List.append_assoc]
  obtain ⟨k, hk⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [hk]
  exact aux k

/-- Each finite branch history can be continued, with the exact prefix retained.
The infinite continuations here may depend on n; a common limit play is
a separate obligation. -/
theorem BranchHistory.prefix_extension {P Agt S Q : Type} [Finite Agt] {C : CGS P Agt S}
    {M : ACG (P → Prop) Agt Q} {sigma : HistoryStrategy (ACGGamePos C Q)}
    {q : Q} {s : S}
    {hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)}
    {b : Nat → List Nat} (R : BranchHistory C M sigma q s hw b) (n : Nat) :
    ∃ rho : GamePlay (ACGGamePos C Q), rho 0 = .statePos q s ∧
      historyPlayConsistent (acgArena C M) (acgArena C M).V_acc sigma rho ∧
      (List.range (R.node n).history.length).map rho = (R.node n).history :=
  (R.node n).reachable.infinite_extension hw.1

#print axioms branch_history_exists
#print axioms BranchHistory.length_bounds
#print axioms BranchHistory.histories_nested
#print axioms BranchHistory.prefix_extension

end ACGHistoryRun


namespace ACGHistoryRun

/-- One infinite play, not a different continuation for each prefix, realizes
all the histories carried by the branch. -/
theorem BranchHistory.common_play {P Agt S Q : Type} [Finite Agt] {C : CGS P Agt S}
    {M : ACG (P → Prop) Agt Q} {sigma : HistoryStrategy (ACGGamePos C Q)}
    {q : Q} {s : S}
    {hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)}
    {b : Nat → List Nat} (R : BranchHistory C M sigma q s hw b) :
    ∃ rho : GamePlay (ACGGamePos C Q), rho 0 = .statePos q s ∧
      historyPlayConsistent (acgArena C M) (acgArena C M).V_acc sigma rho ∧
      ∀ n, (List.range (R.node n).history.length).map rho = (R.node n).history := by
  classical
  let p (n : Nat) := Classical.choose (R.prefix_extension (n + 1))
  have hp (n : Nat) := Classical.choose_spec (R.prefix_extension (n + 1))
  let len (n : Nat) := (R.node (n + 1)).history.length
  have hlarge (n : Nat) : n < len n := by
    have hn := (R.length_bounds (n + 1)).1
    change n < (R.node (n + 1)).history.length
    omega
  have hprefix (n : Nat) : (List.range (len n)).map (p n) = (R.node (n + 1)).history :=
    (hp n).2.2
  have ordered (n m : Nat) (hnm : n ≤ m) (k : Nat) (hk : k < len n) : p n k = p m k := by
    obtain ⟨tail, ht⟩ := R.histories_nested (n + 1) (m + 1) (by omega)
    have hl : len n ≤ len m := by
      have he := congrArg List.length ht
      simp only [List.length_append] at he
      change (R.node (n + 1)).history.length ≤ (R.node (m + 1)).history.length
      omega
    obtain ⟨indices, hi, _⟩ := GameHistory.range_tail (len n) (len m) hl
    have he : (List.range (len n)).map (p m) ++ indices.map (p m) =
        (List.range (len n)).map (p n) ++ tail := by
      calc
        _ = (List.range (len m)).map (p m) := by rw [hi, List.map_append]
        _ = (R.node (m + 1)).history := hprefix m
        _ = (R.node (n + 1)).history ++ tail := ht
        _ = _ := by rw [hprefix n]
    exact (GameHistory.map_prefix_agree _ (p m) (p n) _ _ he k
      (List.mem_range.mpr hk)).symm
  have hagree (n m k : Nat) (hn : k < len n) (hm : k < len m) : p n k = p m k := by
    rcases Nat.le_total n m with h | h
    · exact ordered n m h k hn
    · exact (ordered m n h k hm).symm
  obtain ⟨rho, hz, hc, hr⟩ := GameHistory.coherent_limit (acgArena C M) sigma
    (.statePos q s) p len hlarge (fun n => (hp n).1) (fun n => (hp n).2.1) hagree
  refine ⟨rho, hz, hc, ?_⟩
  intro n
  cases n with
  | zero => simp only [R.root_eq, rootStateHistory, List.length_nil, List.range_zero, List.map_nil]
  | succ n => exact (hr n).trans (hprefix n)

/-- Büchi is inherited from the single winning play realizing the entire branch. -/
theorem BranchHistory.buchi {P Agt S Q : Type} [Finite Agt] {C : CGS P Agt S}
    {M : ACG (P → Prop) Agt Q} {sigma : HistoryStrategy (ACGGamePos C Q)}
    {q : Q} {s : S}
    {hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)}
    {b : Nat → List Nat} (R : BranchHistory C M sigma q s hw b) :
    buchiCondition M.B (fun n => (R.node n).state) := by
  classical
  obtain ⟨rho, hz, hc, hprefix⟩ := R.common_play
  have hwin := hw.2 rho ⟨hz, hc⟩
  intro n
  by_contra hfail
  have hbad (j : Nat) (hj : n ≤ j) : ¬ M.B (R.node j).state :=
    fun hB => hfail ⟨j, hj, hB⟩
  have chunks_bad (j : Nat) (hj : n ≤ j) :
      ∀ v, v ∈ R.chunk j → ¬ acgBuchiSet M v := by
    obtain ⟨tail, ht, hb⟩ := (R.round j).2.2
    intro v hv
    rw [ht] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hbad j hj
    · exact hb v hv
  have tails_bad : ∀ d, ∃ tail,
      (R.node (n + d)).history = (R.node n).history ++ tail ∧
      ∀ v, v ∈ tail → ¬ acgBuchiSet M v := by
    intro d
    induction d with
    | zero => exact ⟨[], by simp, fun v hv => False.elim (List.not_mem_nil hv)⟩
    | succ d ih =>
      obtain ⟨tail, ht, hb⟩ := ih
      refine ⟨tail ++ R.chunk (n + d), ?_, ?_⟩
      · change (R.node ((n + d) + 1)).history = _
        rw [R.history_eq, ht, List.append_assoc]
      · intro v hv
        exact (List.mem_append.mp hv).elim (hb v) (chunks_bad (n + d) (by omega) v)
  obtain ⟨k, hk, hB⟩ := hwin (R.node n).history.length
  have hnk : n ≤ k + 1 := by
    have hn := (R.length_bounds n).1
    omega
  obtain ⟨tail, ht, hb⟩ := tails_bad (k + 1 - n)
  have heq : n + (k + 1 - n) = k + 1 := by omega
  rw [heq] at ht
  have hlen : k < (R.node (k + 1)).history.length := by
    have hl := (R.length_bounds (k + 1)).1
    omega
  obtain ⟨indices, hi, hmem⟩ := GameHistory.range_tail
    (R.node n).history.length (R.node (k + 1)).history.length (by omega)
  have he : (R.node n).history ++ indices.map rho = (R.node n).history ++ tail := by
    calc
      _ = (List.range (R.node n).history.length).map rho ++ indices.map rho := by rw [hprefix n]
      _ = (List.range (R.node (k + 1)).history.length).map rho := by rw [hi, List.map_append]
      _ = (R.node (k + 1)).history := hprefix (k + 1)
      _ = _ := ht
  have cancel : ∀ (xs ys zs : List (ACGGamePos C Q)), xs ++ ys = xs ++ zs → ys = zs := by
    intro xs
    induction xs with
    | nil => intro ys zs h; exact h
    | cons v xs ih => intro ys zs h; exact ih ys zs (List.cons.inj h).2
  have he' : indices.map rho = tail := cancel _ _ _ he
  have hmember : rho k ∈ tail := by
    rw [← he']
    exact List.mem_map.mpr ⟨k, (hmem k).mpr ⟨hk, hlen⟩, rfl⟩
  exact hb (rho k) hmember hB

theorem unfoldedRun_accepting {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (sigma : HistoryStrategy (ACGGamePos C Q))
    (q : Q) (s : S)
    (hw : HistoryWinningStrategyAcc (acgAcceptanceGame C M) sigma (.statePos q s)) :
    acceptingACGRun M (unfoldedRun C M sigma q s hw) := by
  intro b hb
  obtain ⟨R⟩ := branch_history_exists C M sigma q s hw b hb
  intro n
  obtain ⟨j, hj, hB⟩ := R.buchi n
  refine ⟨j, hj, ?_⟩
  change M.B ((unfoldedRun C M sigma q s hw).label (b j)).1
  rw [R.label_eq j]
  exact hB

/-- Global reverse correspondence, with finite agents but no finiteness
assumption on CGS states or automaton states. -/
theorem history_implies_run {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (h : AcceptsCGSByHistoryFrom C M q s) : AcceptsCGSByRunFrom C M q s := by
  obtain ⟨sigma, hw⟩ := h
  exact ⟨unfoldedRun C M sigma q s hw, unfoldedRun_valid C M sigma q s hw,
    unfoldedRun_accepting C M sigma q s hw⟩

theorem history_iff_run {P Agt S Q : Type} [Finite Agt] (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (q : Q) (s : S) :
    AcceptsCGSByHistoryFrom C M q s ↔ AcceptsCGSByRunFrom C M q s :=
  ⟨history_implies_run C M q s, ACGRunGame.run_implies_history C M q s⟩

#print axioms BranchHistory.common_play
#print axioms BranchHistory.buchi
#print axioms unfoldedRun_accepting
#print axioms history_implies_run
#print axioms history_iff_run

end ACGHistoryRun


/-- Positional acceptance already implies accepting-run acceptance.
The reverse requires a separate positional-strategy construction. -/
theorem acg_positional_implies_run_from {P Agt S Q : Type} [Finite Agt]
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q) (q : Q) (s : S)
    (h : WinningRegionAcc (acgAcceptanceGame C M) (.statePos q s)) :
    AcceptsCGSByRunFrom C M q s := by
  obtain ⟨sigma, hs⟩ := h
  apply ACGHistoryRun.history_implies_run C M q s
  exact ⟨historyOfMemoryless sigma,
    positional_win_is_history_win_acc (acgAcceptanceGame C M) sigma (.statePos q s) hs⟩

/-- A fully proved progress certificate is sufficient for the original
positional acceptance predicate. Its existence is not assumed as an axiom. -/
theorem acg_accepts_of_progress_certificate {P Agt S Q : Type}
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (c : BuchiProgress.Certificate (acgArena C M) (acgBuchiSet M))
    (h : c.region (.statePos M.q0 C.s0)) : AcceptsCGS C M :=
  c.winning_region (.statePos M.q0 C.s0) h

#print axioms acg_positional_implies_run_from
#print axioms acg_accepts_of_progress_certificate


/-- Finite automaton states and agents give finitely many strategic atoms. -/
theorem finite_strategic_atoms {Q Agt : Type} [Finite Q] [Finite Agt] :
    Finite (StrategicAtom Q Agt) := by
  classical
  let code : StrategicAtom Q Agt → Q × Fin 3 × (Agt → Prop)
    | .silent q => (q, 0, fun _ => False)
    | .box q A => (q, 1, A)
    | .diamond q A => (q, 2, A)
  apply Finite.of_injective code
  intro a b h
  cases a <;> cases b <;> simp_all [code]

/-- The acceptance arena is finitely branching even when the CGS has
infinitely many states. Full model predicates are finite in number because
the strategic-atom type is finite; the predicates are not replaced. -/
theorem acg_arena_finitely_branching {P Agt S Q : Type} [Finite Agt] [Finite Q]
    (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q) :
    (acgArena C M).FinitelyBranching := by
  classical
  letI : Finite (StrategicAtom Q Agt) := finite_strategic_atoms
  intro v
  change Finite {w : ACGGamePos C Q // acgE C M v w}
  cases v with
  | statePos q s =>
    let f : Option (StrategicAtom Q Agt → Prop) → ACGGamePos C Q
      | none => .botPos
      | some H => .modelPos s H
    apply finite_subtype_of_cover _ f
    intro w hw
    rcases acgE_state_inv hw with ⟨H, rfl, _⟩ | rfl
    · exact ⟨some H, rfl⟩
    · exact ⟨none, rfl⟩
  | modelPos s H =>
    let f : Option (StrategicAtom Q Agt) → ACGGamePos C Q
      | none => .topPos
      | some a => .atomPos s a
    apply finite_subtype_of_cover _ f
    intro w hw
    cases w with
    | atomPos s' a =>
      obtain ⟨rfl, _⟩ := hw
      exact ⟨some a, rfl⟩
    | topPos => exact ⟨none, rfl⟩
    | statePos _ _ => exact False.elim hw
    | modelPos _ _ => exact False.elim hw
    | boxChoice _ _ _ _ => exact False.elim hw
    | diaChoice _ _ _ _ => exact False.elim hw
    | botPos => exact False.elim hw
  | atomPos s a =>
    cases a with
    | silent q =>
      apply finite_subtype_of_cover _ (fun _ : Unit => ACGGamePos.statePos q s)
      intro w hw
      cases w with
      | statePos q' s' =>
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨(), rfl⟩
      | modelPos _ _ => exact False.elim hw
      | atomPos _ _ => exact False.elim hw
      | boxChoice _ _ _ _ => exact False.elim hw
      | diaChoice _ _ _ _ => exact False.elim hw
      | topPos => exact False.elim hw
      | botPos => exact False.elim hw
    | box q A =>
      letI : Finite (CoalitionMove C A s) := finite_coalition_moves C A s
      let f : Option (CoalitionMove C A s) → ACGGamePos C Q
        | none => .botPos
        | some mu => .boxChoice s q A mu
      apply finite_subtype_of_cover _ f
      intro w hw
      rcases acgE_box_inv hw with ⟨mu, rfl⟩ | rfl
      · exact ⟨some mu, rfl⟩
      · exact ⟨none, rfl⟩
    | diamond q A =>
      letI : Finite (CoalitionMove C (complement A) s) := finite_coalition_moves C _ s
      let f : Option (CoalitionMove C (complement A) s) → ACGGamePos C Q
        | none => .topPos
        | some nu => .diaChoice s q A nu
      apply finite_subtype_of_cover _ f
      intro w hw
      cases w with
      | diaChoice s' q' A' nu =>
        obtain ⟨rfl, rfl, rfl⟩ := hw
        exact ⟨some nu, rfl⟩
      | topPos => exact ⟨none, rfl⟩
      | statePos _ _ => exact False.elim hw
      | modelPos _ _ => exact False.elim hw
      | atomPos _ _ => exact False.elim hw
      | boxChoice _ _ _ _ => exact False.elim hw
      | botPos => exact False.elim hw
  | boxChoice s q A mu =>
    letI : Finite (CoalitionMove C (complement A) s) := finite_coalition_moves C _ s
    let f : Option (CoalitionMove C (complement A) s) → ACGGamePos C Q
      | none => .topPos
      | some nu => .statePos q (C.tau s (combineMoves C A s mu nu))
    apply finite_subtype_of_cover _ f
    intro w hw
    cases w with
    | statePos q' s' =>
      obtain ⟨rfl, nu, rfl⟩ := hw
      exact ⟨some nu, rfl⟩
    | topPos => exact ⟨none, rfl⟩
    | modelPos _ _ => exact False.elim hw
    | atomPos _ _ => exact False.elim hw
    | boxChoice _ _ _ _ => exact False.elim hw
    | diaChoice _ _ _ _ => exact False.elim hw
    | botPos => exact False.elim hw
  | diaChoice s q A nu =>
    letI : Finite (CoalitionMove C A s) := finite_coalition_moves C A s
    let f : Option (CoalitionMove C A s) → ACGGamePos C Q
      | none => .botPos
      | some mu => .statePos q (C.tau s (combineMoves C A s mu nu))
    apply finite_subtype_of_cover _ f
    intro w hw
    rcases ACGHistoryRun.dia_response_inv C M s q A nu w hw with ⟨mu, rfl⟩ | rfl
    · exact ⟨some mu, rfl⟩
    · exact ⟨none, rfl⟩
  | topPos =>
    apply finite_subtype_of_cover _ (fun _ : Unit => ACGGamePos.topPos)
    intro w hw
    exact ⟨(), ((acgE_top_iff C M w).mp hw).symm⟩
  | botPos =>
    apply finite_subtype_of_cover _ (fun _ : Unit => ACGGamePos.botPos)
    intro w hw
    exact ⟨(), ((acgE_bot_iff C M w).mp hw).symm⟩

#print axioms finite_strategic_atoms
#print axioms acg_arena_finitely_branching


/-- Historical and positional acceptance coincide for finite-state ACGs
with finite agents, without requiring a finite CGS state space. -/
theorem acg_history_iff_positional_from {P Agt S Q : Type}
    [Finite Agt] [Finite Q] (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (q : Q) (s : S) :
    AcceptsCGSByHistoryFrom C M q s ↔
      WinningRegionAcc (acgAcceptanceGame C M) (.statePos q s) :=
  BuchiProgress.historical_iff_positional (acgArena C M) (acgBuchiSet M)
    (acg_arena_finitely_branching C M) (.statePos q s)

/-- Positional acceptance is equivalent to accepting runs under these
finiteness hypotheses; no positional-determinacy axiom is used. -/
theorem acg_positional_iff_run_from {P Agt S Q : Type}
    [Finite Agt] [Finite Q] (C : CGS P Agt S) (M : ACG (P → Prop) Agt Q)
    (q : Q) (s : S) :
    WinningRegionAcc (acgAcceptanceGame C M) (.statePos q s) ↔
      AcceptsCGSByRunFrom C M q s :=
  (acg_history_iff_positional_from C M q s).symm.trans
    (ACGHistoryRun.history_iff_run C M q s)

#print axioms acg_history_iff_positional_from
#print axioms acg_positional_iff_run_from
