import ATL
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Lattice.Fold

open Classical

-- =====================================================================
-- 1. FÓRMULAS BOOLEANAS POSITIVAS Y SUS DOS OPERACIONES DUALES
-- =====================================================================

inductive PosBool (X : Type)
  | top : PosBool X
  | bot : PosBool X
  | var : X → PosBool X
  | and : PosBool X → PosBool X → PosBool X
  | or : PosBool X → PosBool X → PosBool X

def evalPosBool {X : Type} (Y : X → Prop) : PosBool X → Prop
  | .top => True
  | .bot => False
  | .var x => Y x
  | .and f g => evalPosBool Y f ∧ evalPosBool Y g
  | .or f g => evalPosBool Y f ∨ evalPosBool Y g

/-- Dual estructural: conserva los nombres de los átomos. -/
def dualPosBool {X : Type} : PosBool X → PosBool X
  | .top => .bot
  | .bot => .top
  | .var x => .var x
  | .and f g => .or (dualPosBool f) (dualPosBool g)
  | .or f g => .and (dualPosBool f) (dualPosBool g)

theorem dualPosBool_involutive {X : Type} (f : PosBool X) :
    dualPosBool (dualPosBool f) = f := by
  induction f <;> simp_all [dualPosBool]

theorem evalPosBool_mono {X : Type} {Y Z : X → Prop}
    (hYZ : ∀ x, Y x → Z x) (f : PosBool X) :
    evalPosBool Y f → evalPosBool Z f := by
  induction f with
  | top => exact id
  | bot => exact id
  | var x => exact hYZ x
  | and f g ihf ihg => exact fun h => ⟨ihf h.1, ihg h.2⟩
  | or f g ihf ihg =>
      intro h
      exact h.elim (fun hf => Or.inl (ihf hf)) (fun hg => Or.inr (ihg hg))

theorem evalPosBool_dual {X : Type} (Y : X → Prop) (f : PosBool X) :
    evalPosBool Y (dualPosBool f) ↔ ¬ evalPosBool (fun x => ¬ Y x) f := by
  induction f with
  | top => simp [dualPosBool, evalPosBool]
  | bot => simp [dualPosBool, evalPosBool]
  | var x => simp [dualPosBool, evalPosBool]
  | and f g ihf ihg =>
      change (evalPosBool Y (dualPosBool f) ∨ evalPosBool Y (dualPosBool g)) ↔
        ¬ (evalPosBool (fun x => ¬ Y x) f ∧ evalPosBool (fun x => ¬ Y x) g)
      rw [ihf, ihg]
      exact not_and_or.symm
  | or f g ihf ihg =>
      change (evalPosBool Y (dualPosBool f) ∧ evalPosBool Y (dualPosBool g)) ↔
        ¬ (evalPosBool (fun x => ¬ Y x) f ∨ evalPosBool (fun x => ¬ Y x) g)
      rw [ihf, ihg]
      exact not_or.symm

/-- Renombrado de átomos, sin introducir negación booleana en la sintaxis. -/
def mapPosBool {X Y : Type} (iota : X → Y) : PosBool X → PosBool Y
  | .top => .top
  | .bot => .bot
  | .var x => .var (iota x)
  | .and f g => .and (mapPosBool iota f) (mapPosBool iota g)
  | .or f g => .or (mapPosBool iota f) (mapPosBool iota g)

/-- Dual con nombres de estados transformados; no coincide con el dual estructural. -/
def dualWithAtoms {X : Type} (iota : X → X) (f : PosBool X) : PosBool X :=
  mapPosBool iota (dualPosBool f)

theorem evalPosBool_dualWithAtoms {X : Type} (Y : X → Prop)
    (iota : X → X) (hY : ∀ x, Y (iota x) ↔ ¬ Y x) (f : PosBool X) :
    evalPosBool Y (dualWithAtoms iota f) ↔ ¬ evalPosBool Y f := by
  induction f with
  | top => simp [dualWithAtoms, mapPosBool, dualPosBool, evalPosBool]
  | bot => simp [dualWithAtoms, mapPosBool, dualPosBool, evalPosBool]
  | var x => exact hY x
  | and f g ihf ihg =>
      change (evalPosBool Y (dualWithAtoms iota f) ∨
        evalPosBool Y (dualWithAtoms iota g)) ↔ ¬ (evalPosBool Y f ∧ evalPosBool Y g)
      rw [ihf, ihg]
      exact not_and_or.symm
  | or f g ihf ihg =>
      change (evalPosBool Y (dualWithAtoms iota f) ∧
        evalPosBool Y (dualWithAtoms iota g)) ↔ ¬ (evalPosBool Y f ∨ evalPosBool Y g)
      rw [ihf, ihg]
      exact not_or.symm

-- =====================================================================
-- 2. RECURRENCIA BÜCHI Y CO-BÜCHI
-- =====================================================================

abbrev Word (Alphabet : Type) := Nat → Alphabet

/-- Estados que aparecen arbitrariamente tarde. -/
def Inf {Q : Type} (pi : Nat → Q) : Q → Prop :=
  fun q => ∀ n, ∃ m, n ≤ m ∧ pi m = q

/-- Recurrencia de F: válida también sobre conjuntos infinitos de vértices. -/
def buchiCondition {Q : Type} (F : Q → Prop) (pi : Nat → Q) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ F (pi m)

/-- Permanencia eventual en el conjunto bueno C. -/
def cobuchiCondition {Q : Type} (C : Q → Prop) (pi : Nat → Q) : Prop :=
  ∃ n, ∀ m, n ≤ m → C (pi m)

/-- Formulación mediante un estado recurrente: equivalente a Büchi si Q es finito. -/
def recurrentStateBuchi {Q : Type} (F : Q → Prop) (pi : Nat → Q) : Prop :=
  ∃ q, Inf pi q ∧ F q

theorem buchi_of_recurrent_state {Q : Type} {F : Q → Prop} {pi : Nat → Q}
    (h : recurrentStateBuchi F pi) : buchiCondition F pi := by
  obtain ⟨q, hq, hF⟩ := h
  intro n
  obtain ⟨m, hnm, heq⟩ := hq n
  exact ⟨m, hnm, by rw [heq]; exact hF⟩

/-- La hipótesis finita justifica la notación Inf empleada para estados de autómata. -/
theorem buchi_iff_recurrentState_of_fintype {Q : Type} [Fintype Q]
    (F : Q → Prop) (pi : Nat → Q) :
    buchiCondition F pi ↔ recurrentStateBuchi F pi := by
  constructor
  · intro hbuchi
    apply Classical.byContradiction
    intro hnot
    have bound (q : Q) : ∃ n, ∀ m, n ≤ m → pi m = q → ¬ F q := by
      by_cases hF : F q
      · apply Classical.byContradiction
        intro hn
        apply hnot
        refine ⟨q, ?_, hF⟩
        intro n
        apply Classical.byContradiction
        intro hnone
        apply hn
        refine ⟨n, ?_⟩
        intro m hnm heq
        exact False.elim (hnone ⟨m, hnm, heq⟩)
      · exact ⟨0, fun _ _ _ => hF⟩
    let b : Q → Nat := fun q => Classical.choose (bound q)
    let N := Finset.univ.sup b
    obtain ⟨m, hNm, hFm⟩ := hbuchi N
    have hbm : b (pi m) ≤ m :=
      Nat.le_trans (Finset.le_sup (Finset.mem_univ (pi m))) hNm
    exact Classical.choose_spec (bound (pi m)) m hbm rfl hFm
  · exact buchi_of_recurrent_state

theorem cobuchi_iff_not_buchi_complement {Q : Type}
    (C : Q → Prop) (pi : Nat → Q) :
    cobuchiCondition C pi ↔ ¬ buchiCondition (fun q => ¬ C q) pi := by
  simp only [cobuchiCondition, buchiCondition, not_forall, not_exists, not_and, not_not]

theorem cobuchi_iff_Inf_of_fintype {Q : Type} [Fintype Q]
    (C : Q → Prop) (pi : Nat → Q) :
    cobuchiCondition C pi ↔ ∀ q, Inf pi q → C q := by
  rw [cobuchi_iff_not_buchi_complement, buchi_iff_recurrentState_of_fintype]
  simp only [recurrentStateBuchi, not_exists, not_and, not_not]

/-- Contraejemplo a omitir la finitud: visitar estados nuevos aceptantes sí es Büchi. -/
theorem buchi_distinct_accepting :
    buchiCondition (fun _ : Nat => True) (fun n => n) :=
  fun n => ⟨n, Nat.le_refl n, True.intro⟩

theorem no_recurrent_state_in_nat_sequence :
    ¬ recurrentStateBuchi (fun _ : Nat => True) (fun n => n) := by
  rintro ⟨q, hq, _⟩
  obtain ⟨m, hm, heq⟩ := hq (q + 1)
  change m = q at heq
  omega

-- =====================================================================
-- 3. DOMINIO DE EJECUCIÓN Y RAMAS REALES
-- =====================================================================

/-- Árbol con raíz y dominio explícito; puede tener hojas.
Las etiquetas fuera del dominio son irrelevantes para la semántica. -/
structure RunTree (Label : Type) where
  nodes : List Nat → Prop
  root : nodes []
  parent_closed : ∀ x i, nodes (x ++ [i]) → nodes x
  sibling_closed : ∀ x i j, j < i → nodes (x ++ [i]) → nodes (x ++ [j])
  label : List Nat → Label

def RunBranch {Label : Type} (r : RunTree Label) (branch : Nat → List Nat) : Prop :=
  branch 0 = [] ∧
  (∀ n, r.nodes (branch n)) ∧
  ∀ n, ∃ i, branch (n + 1) = branch n ++ [i]

def runChildLabels {Label : Type} (r : RunTree Label) (node : List Nat) : Label → Prop :=
  fun q => ∃ i, r.nodes (node ++ [i]) ∧ r.label (node ++ [i]) = q

def singletonRun {Label : Type} (q : Label) : RunTree Label where
  nodes := fun x => x = []
  root := rfl
  parent_closed := by intro x i h; simp at h
  sibling_closed := by intro x i j hj h; simp at h
  label := fun _ => q

theorem singletonRun_no_branch {Label : Type} (q : Label)
    (branch : Nat → List Nat) : ¬ RunBranch (singletonRun q) branch := by
  intro h
  obtain ⟨i, hi⟩ := h.2.2 0
  have hx := h.2.1 1
  change branch 1 = [] at hx
  rw [hi, h.1] at hx
  simp at hx

-- =====================================================================
-- 4. AUTÓMATAS ALTERNANTES SOBRE PALABRAS
-- =====================================================================

/-- Datos de transición; IsFinite delimita los autómatas finitos de la tesis. -/
structure ABW (Alphabet Q : Type) where
  q0 : Q
  delta : Q → Alphabet → PosBool Q
  F : Q → Prop

def ABW.IsFinite {Alphabet Q : Type} (_A : ABW Alphabet Q) : Prop :=
  Finite Alphabet ∧ Finite Q

abbrev ABWRun (Q : Type) := RunTree Q

def validABWRun {Alphabet Q : Type} (A : ABW Alphabet Q)
    (w : Word Alphabet) (r : ABWRun Q) : Prop :=
  r.label [] = A.q0 ∧
  ∀ node, r.nodes node →
    evalPosBool (runChildLabels r node) (A.delta (r.label node) (w node.length))

def ABWLanguage {Alphabet Q : Type} (A : ABW Alphabet Q) (w : Word Alphabet) : Prop :=
  ∃ r : ABWRun Q, validABWRun A w r ∧
    ∀ branch, RunBranch r branch → buchiCondition A.F (fun n => r.label (branch n))

/-- Top admite terminar en la raíz, incluso si no hay ningún estado Büchi. -/
theorem ABW_accepts_if_initial_top {Alphabet Q : Type}
    (A : ABW Alphabet Q) (w : Word Alphabet) (htop : A.delta A.q0 (w 0) = .top) :
    ABWLanguage A w := by
  refine ⟨singletonRun A.q0, ⟨rfl, ?_⟩, ?_⟩
  · intro node hnode
    change node = [] at hnode
    subst node
    change evalPosBool _ (A.delta A.q0 (w 0))
    rw [htop]
    exact True.intro
  · intro branch hbranch
    exact False.elim (singletonRun_no_branch A.q0 branch hbranch)

theorem ABW_rejects_if_initial_bot {Alphabet Q : Type}
    (A : ABW Alphabet Q) (w : Word Alphabet) (hbot : A.delta A.q0 (w 0) = .bot) :
    ¬ ABWLanguage A w := by
  rintro ⟨r, hvalid, _⟩
  have h := hvalid.2 [] r.root
  rw [hvalid.1] at h
  change evalPosBool _ (A.delta A.q0 (w 0)) at h
  rw [hbot] at h
  exact h

-- =====================================================================
-- 5. AUTÓMATAS ALTERNANTES SOBRE ÁRBOLES COMPLETOS K-ARIOS
-- =====================================================================

structure ABT (Alphabet Q : Type) (k : Nat) where
  q0 : Q
  delta : Q → Alphabet → PosBool (Fin k × Q)
  B : Q → Prop

def ABT.InThesisScope {Alphabet Q : Type} {k : Nat} (_A : ABT Alphabet Q k) : Prop :=
  Finite Alphabet ∧ Finite Q ∧ 0 < k

abbrev TreeNode (k : Nat) := List (Fin k)
abbrev InputTree (Alphabet : Type) (k : Nat) := TreeNode k → Alphabet
abbrev ABTRun (Q : Type) (k : Nat) := RunTree (TreeNode k × Q)

/-- Los índices de hijos de la ejecución y las direcciones de entrada son distintos. -/
def validABTRun {Alphabet Q : Type} {k : Nat} (A : ABT Alphabet Q k)
    (tree : InputTree Alphabet k) (r : ABTRun Q k) : Prop :=
  r.label [] = ([], A.q0) ∧
  ∀ node, r.nodes node →
    (∀ i, r.nodes (node ++ [i]) →
      ∃ d : Fin k, (r.label (node ++ [i])).1 = (r.label node).1 ++ [d]) ∧
    evalPosBool
      (fun atom => ∃ i, r.nodes (node ++ [i]) ∧
        r.label (node ++ [i]) = ((r.label node).1 ++ [atom.1], atom.2))
      (A.delta (r.label node).2 (tree (r.label node).1))

def ABTLanguage {Alphabet Q : Type} {k : Nat} (A : ABT Alphabet Q k)
    (tree : InputTree Alphabet k) : Prop :=
  ∃ r : ABTRun Q k, validABTRun A tree r ∧
    ∀ branch, RunBranch r branch →
      buchiCondition A.B (fun n => (r.label (branch n)).2)

-- =====================================================================
-- 6. NO VACUIDAD Y COMPROBACIÓN UNIVERSAL DE TRAZAS
-- =====================================================================

/-- No vacuidad del lenguaje de palabras; no es por sí sola satisfactibilidad ATL. -/
def Satisfiable {Alphabet Q : Type} (A : ABW Alphabet Q) : Prop :=
  ∃ w : Word Alphabet, ABWLanguage A w

def LegalCGSPath {P Agt S : Type} (C : CGS P Agt S) (s : S) (lambda : Path S) : Prop :=
  lambda 0 = s ∧ ∀ n, IsSuccessor C (lambda n) (lambda (n + 1))

/-- Comprobación universal de trazas legales por un ABW, no aceptación ATL por un ACG. -/
def ModelChecks {P Agt S Q : Type} (C : CGS P Agt S) (s : S)
    (A : ABW (P → Prop) Q) : Prop :=
  ∀ lambda : Path S, LegalCGSPath C s lambda →
    ABWLanguage A (fun i p => C.labeling (lambda i) p)

theorem out_paths_legal {P Agt S : Type} (C : CGS P Agt S) (A : Agt → Prop)
    (s : S) (F : Strategy C A) (lambda : Path S) (hout : out_paths C A s F lambda) :
    LegalCGSPath C s lambda :=
  ⟨hout.1, out_paths_isSuccessor C A s F lambda hout⟩

#print axioms evalPosBool_dual
#print axioms evalPosBool_dualWithAtoms
#print axioms buchi_iff_recurrentState_of_fintype
#print axioms cobuchi_iff_Inf_of_fintype
#print axioms ABW_accepts_if_initial_top
#print axioms ABW_rejects_if_initial_bot
#print axioms out_paths_legal

#print axioms evalPosBool_mono
#print axioms no_recurrent_state_in_nat_sequence


/-- Every satisfying positive model has a finite submodel.
The original model itself need not be finite. -/
theorem evalPosBool_finite_support {X : Type} (H : X → Prop) (f : PosBool X)
    (h : evalPosBool H f) :
    ∃ xs : List X, (∀ x, x ∈ xs → H x) ∧ evalPosBool (fun x => x ∈ xs) f := by
  induction f with
  | top => exact ⟨[], by simp, trivial⟩
  | bot => exact False.elim h
  | var x =>
    refine ⟨[x], ?_, ?_⟩
    · simpa only [List.mem_singleton, forall_eq, evalPosBool] using h
    · simp [evalPosBool]
  | and f g ihf ihg =>
    obtain ⟨xs, hxs, hf⟩ := ihf h.1
    obtain ⟨ys, hys, hg⟩ := ihg h.2
    refine ⟨xs ++ ys, ?_, ?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (hxs x) (hys x)
    · exact ⟨evalPosBool_mono (fun x hx => List.mem_append.mpr (Or.inl hx)) f hf,
        evalPosBool_mono (fun x hx => List.mem_append.mpr (Or.inr hx)) g hg⟩
  | or f g ihf ihg =>
    rcases h with hf | hg
    · obtain ⟨xs, hs, he⟩ := ihf hf
      exact ⟨xs, hs, Or.inl he⟩
    · obtain ⟨xs, hs, he⟩ := ihg hg
      exact ⟨xs, hs, Or.inr he⟩

#print axioms evalPosBool_finite_support


/- Unfold an arbitrary finitely branching system into a Nat-indexed run tree. -/
namespace FiniteUnfold

def walk {X : Type} (arity : X → Nat) (next : (x : X) → Fin (arity x) → X)
    (x : X) : List Nat → Option X
  | [] => some x
  | i :: xs => if hi : i < arity x then walk arity next (next x ⟨i, hi⟩) xs else none

theorem walk_append {X : Type} (arity : X → Nat) (next : (x : X) → Fin (arity x) → X)
    (x : X) (xs ys : List Nat) :
    walk arity next x (xs ++ ys) =
      (walk arity next x xs).bind (fun y => walk arity next y ys) := by
  induction xs generalizing x with
  | nil => rfl
  | cons i xs ih =>
    by_cases hi : i < arity x
    · simp only [List.cons_append, walk, dif_pos hi, ih]
    · simp only [List.cons_append, walk, dif_neg hi, Option.bind_none]

theorem walk_snoc {X : Type} (arity : X → Nat) (next : (x : X) → Fin (arity x) → X)
    (x : X) (xs : List Nat) (i : Nat) :
    walk arity next x (xs ++ [i]) =
      (walk arity next x xs).bind
        (fun y => if hi : i < arity y then some (next y ⟨i, hi⟩) else none) := by
  rw [walk_append]
  rfl

theorem child_exists_iff {X : Type} (arity : X → Nat) (next : (x : X) → Fin (arity x) → X)
    (x : X) (xs : List Nat) (i : Nat) :
    (∃ z, walk arity next x (xs ++ [i]) = some z) ↔
      ∃ y, walk arity next x xs = some y ∧ i < arity y := by
  rw [walk_snoc]
  cases hp : walk arity next x xs with
  | none => simp
  | some y =>
    by_cases hi : i < arity y
    · simp [hi]
    · simp [hi]

def tree {X L : Type} (arity : X → Nat) (next : (x : X) → Fin (arity x) → X)
    (label : X → L) (initial : X) : RunTree L where
  nodes xs := ∃ x, walk arity next initial xs = some x
  root := ⟨initial, rfl⟩
  parent_closed xs i hi := by
    obtain ⟨x, hx, _⟩ := (child_exists_iff arity next initial xs i).mp hi
    exact ⟨x, hx⟩
  sibling_closed xs i j hji hi := by
    obtain ⟨x, hx, hix⟩ := (child_exists_iff arity next initial xs i).mp hi
    exact (child_exists_iff arity next initial xs j).mpr ⟨x, hx, Nat.lt_trans hji hix⟩
  label xs := label ((walk arity next initial xs).getD initial)

theorem label_at {X L : Type} (arity : X → Nat) (next : (x : X) → Fin (arity x) → X)
    (label : X → L) (initial : X) (xs : List Nat) (x : X)
    (hx : walk arity next initial xs = some x) :
    (tree arity next label initial).label xs = label x := by
  simp only [tree, hx, Option.getD_some]

theorem child_labels {X L : Type} (arity : X → Nat) (next : (x : X) → Fin (arity x) → X)
    (label : X → L) (initial : X) (xs : List Nat) (x : X)
    (hx : walk arity next initial xs = some x) (z : L) :
    runChildLabels (tree arity next label initial) xs z ↔
      ∃ i : Fin (arity x), label (next x i) = z := by
  constructor
  · rintro ⟨i, hi, hz⟩
    obtain ⟨y, hy, hiy⟩ := (child_exists_iff arity next initial xs i).mp hi
    have heq : y = x := Option.some.inj (hy.symm.trans hx)
    subst y
    have hc : walk arity next initial (xs ++ [i]) = some (next x ⟨i, hiy⟩) := by
      rw [walk_snoc, hx]
      simp only [Option.bind_some, dif_pos hiy]
    exact ⟨⟨i, hiy⟩, (label_at arity next label initial _ _ hc).symm.trans hz⟩
  · rintro ⟨i, hi⟩
    have hc : walk arity next initial (xs ++ [i.val]) = some (next x i) := by
      rw [walk_snoc, hx]
      simp only [Option.bind_some, dif_pos i.isLt]
    exact ⟨i.val, ⟨next x i, hc⟩, (label_at arity next label initial _ _ hc).trans hi⟩

#print axioms walk_append
#print axioms child_exists_iff
#print axioms child_labels

end FiniteUnfold


namespace FiniteUnfold

/-- Recover the system state at every node of a genuine branch. -/
noncomputable def branchState {X L : Type} (arity : X → Nat)
    (next : (x : X) → Fin (arity x) → X) (label : X → L) (initial : X)
    (b : Nat → List Nat) (hb : RunBranch (tree arity next label initial) b) (n : Nat) : X :=
  Classical.choose (hb.2.1 n)

theorem branchState_spec {X L : Type} (arity : X → Nat)
    (next : (x : X) → Fin (arity x) → X) (label : X → L) (initial : X)
    (b : Nat → List Nat) (hb : RunBranch (tree arity next label initial) b) (n : Nat) :
    walk arity next initial (b n) = some (branchState arity next label initial b hb n) :=
  Classical.choose_spec (hb.2.1 n)

theorem branchState_root {X L : Type} (arity : X → Nat)
    (next : (x : X) → Fin (arity x) → X) (label : X → L) (initial : X)
    (b : Nat → List Nat) (hb : RunBranch (tree arity next label initial) b) :
    branchState arity next label initial b hb 0 = initial := by
  have h := branchState_spec arity next label initial b hb 0
  rw [hb.1] at h
  exact (Option.some.inj h).symm

theorem branchState_step {X L : Type} (arity : X → Nat)
    (next : (x : X) → Fin (arity x) → X) (label : X → L) (initial : X)
    (b : Nat → List Nat) (hb : RunBranch (tree arity next label initial) b) (n : Nat) :
    ∃ i : Fin (arity (branchState arity next label initial b hb n)),
      branchState arity next label initial b hb (n + 1) =
        next (branchState arity next label initial b hb n) i := by
  let x := branchState arity next label initial b hb n
  have hx := branchState_spec arity next label initial b hb n
  obtain ⟨i, hi⟩ := hb.2.2 n
  have hn : ∃ y, walk arity next initial (b n ++ [i]) = some y := by
    rw [← hi]
    exact hb.2.1 (n + 1)
  obtain ⟨y, hy, hiy⟩ := (child_exists_iff arity next initial (b n) i).mp hn
  have hyx : y = x := Option.some.inj (hy.symm.trans hx)
  subst y
  have hs := branchState_spec arity next label initial b hb (n + 1)
  rw [hi, walk_snoc, hx] at hs
  change i < arity (branchState arity next label initial b hb n) at hiy
  simp only [Option.bind_some, dif_pos hiy] at hs
  exact ⟨⟨i, hiy⟩, (Option.some.inj hs).symm⟩

#print axioms branchState_root
#print axioms branchState_step

end FiniteUnfold
