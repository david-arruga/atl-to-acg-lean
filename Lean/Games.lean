import Automata

open Classical

/-- Arena total, posiblemente infinita o vacía. Un vértice inicial implica no vacuidad. -/
structure Arena (V : Type) where
  V_acc : V → Prop
  V_rej : V → Prop
  partition : ∀ v, V_acc v ↔ ¬ V_rej v
  E : V → V → Prop
  total : ∀ v, ∃ v', E v v'

def Arena.IsFinite {V : Type} (_A : Arena V) : Prop := Finite V

theorem arena_owner_cases {V : Type} (A : Arena V) (v : V) :
    A.V_acc v ∨ A.V_rej v := by
  by_cases ha : A.V_acc v
  · exact Or.inl ha
  · apply Or.inr
    apply Classical.byContradiction
    intro hr
    exact ha ((A.partition v).mpr hr)

theorem arena_owners_disjoint {V : Type} (A : Arena V) (v : V) :
    ¬ (A.V_acc v ∧ A.V_rej v) :=
  fun h => (A.partition v).mp h.1 h.2

theorem arena_rej_of_not_acc {V : Type} (A : Arena V) (v : V)
    (h : ¬ A.V_acc v) : A.V_rej v :=
  (arena_owner_cases A v).resolve_left h

/-- Totalidad dentro del subconjunto; no afirma que sea una trampa en la arena original. -/
def SubArena {V : Type} (A : Arena V) (W : V → Prop) : Prop :=
  ∀ v, W v → ∃ v', W v' ∧ A.E v v'

def inducedArena {V : Type} (A : Arena V) (W : V → Prop)
    (hW : SubArena A W) : Arena {v : V // W v} where
  V_acc := fun v => A.V_acc v.val
  V_rej := fun v => A.V_rej v.val
  partition := fun v => A.partition v.val
  E := fun v w => A.E v.val w.val
  total := by
    intro v
    obtain ⟨w, hw, he⟩ := hW v.val v.property
    exact ⟨⟨w, hw⟩, he⟩

abbrev GamePlay (V : Type) := Nat → V
abbrev HistoryStrategy (V : Type) := List V → V → V
abbrev MemorylessStrategy (V : Type) := V → V

def validPlay {V : Type} (A : Arena V) (rho : GamePlay V) : Prop :=
  ∀ n, A.E (rho n) (rho (n + 1))

def validMemorylessStrategy {V : Type} (A : Arena V)
    (owner : V → Prop) (sigma : MemorylessStrategy V) : Prop :=
  ∀ v, owner v → A.E v (sigma v)

def playConsistentAcc {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (rho : GamePlay V) : Prop :=
  validPlay A rho ∧ ∀ n, A.V_acc (rho n) → rho (n + 1) = sigma (rho n)

def playConsistentRej {V : Type} (A : Arena V)
    (tau : MemorylessStrategy V) (rho : GamePlay V) : Prop :=
  validPlay A rho ∧ ∀ n, A.V_rej (rho n) → rho (n + 1) = tau (rho n)

/-- En una estrategia histórica, h contiene los vértices anteriores a v.
La historia completa consultada es h ++ [v]. -/
def validHistoryStrategy {V : Type} (A : Arena V) (owner : V → Prop)
    (sigma : HistoryStrategy V) : Prop :=
  ∀ h v, owner v → A.E v (sigma h v)

def historyPlayConsistent {V : Type} (A : Arena V) (owner : V → Prop)
    (sigma : HistoryStrategy V) (rho : GamePlay V) : Prop :=
  validPlay A rho ∧
  ∀ n, owner (rho n) → rho (n + 1) = sigma ((List.range n).map rho) (rho n)

def historyOfMemoryless {V : Type} (sigma : MemorylessStrategy V) : HistoryStrategy V :=
  fun _ v => sigma v

theorem historyOfMemoryless_valid {V : Type} (A : Arena V) (owner : V → Prop)
    (sigma : MemorylessStrategy V) (h : validMemorylessStrategy A owner sigma) :
    validHistoryStrategy A owner (historyOfMemoryless sigma) :=
  fun _ v hv => h v hv

structure Game (V : Type) where
  arena : Arena V
  win : GamePlay V → Prop

def buchiGame {V : Type} (A : Arena V) (F : V → Prop) : Game V where
  arena := A
  win := fun rho => buchiCondition F rho

/-- Victoria posicional de Accept; se conserva el nombre usado por ACG. -/
def WinningStrategyAcc {V : Type} (G : Game V) (sigma : MemorylessStrategy V)
    (v : V) : Prop :=
  validMemorylessStrategy G.arena G.arena.V_acc sigma ∧
  ∀ rho, rho 0 = v ∧ playConsistentAcc G.arena sigma rho → G.win rho

def WinningStrategyRej {V : Type} (G : Game V) (tau : MemorylessStrategy V)
    (v : V) : Prop :=
  validMemorylessStrategy G.arena G.arena.V_rej tau ∧
  ∀ rho, rho 0 = v ∧ playConsistentRej G.arena tau rho → ¬ G.win rho

/-- Región de victoria POSICIONAL, no una identificación automática con victoria histórica. -/
def WinningRegionAcc {V : Type} (G : Game V) : V → Prop :=
  fun v => ∃ sigma, WinningStrategyAcc G sigma v

def WinningRegionRej {V : Type} (G : Game V) : V → Prop :=
  fun v => ∃ tau, WinningStrategyRej G tau v

def HistoryWinningStrategyAcc {V : Type} (G : Game V) (sigma : HistoryStrategy V)
    (v : V) : Prop :=
  validHistoryStrategy G.arena G.arena.V_acc sigma ∧
  ∀ rho, rho 0 = v ∧ historyPlayConsistent G.arena G.arena.V_acc sigma rho → G.win rho

def HistoryWinningStrategyRej {V : Type} (G : Game V) (tau : HistoryStrategy V)
    (v : V) : Prop :=
  validHistoryStrategy G.arena G.arena.V_rej tau ∧
  ∀ rho, rho 0 = v ∧ historyPlayConsistent G.arena G.arena.V_rej tau rho → ¬ G.win rho

theorem positional_win_is_history_win_acc {V : Type} (G : Game V)
    (sigma : MemorylessStrategy V) (v : V) (h : WinningStrategyAcc G sigma v) :
    HistoryWinningStrategyAcc G (historyOfMemoryless sigma) v :=
  ⟨historyOfMemoryless_valid G.arena G.arena.V_acc sigma h.1, h.2⟩

theorem positional_win_is_history_win_rej {V : Type} (G : Game V)
    (tau : MemorylessStrategy V) (v : V) (h : WinningStrategyRej G tau v) :
    HistoryWinningStrategyRej G (historyOfMemoryless tau) v :=
  ⟨historyOfMemoryless_valid G.arena G.arena.V_rej tau h.1, h.2⟩

noncomputable def defaultGameMove {V : Type} (A : Arena V) : V → V :=
  fun v => Classical.choose (A.total v)

theorem defaultGameMove_valid {V : Type} (A : Arena V) (owner : V → Prop) :
    validMemorylessStrategy A owner (defaultGameMove A) :=
  fun v _ => Classical.choose_spec (A.total v)

noncomputable def pairedMove {V : Type} (A : Arena V)
    (sigma tau : MemorylessStrategy V) (v : V) : V :=
  if A.V_acc v then sigma v else tau v

noncomputable def pairedPlay {V : Type} (A : Arena V)
    (sigma tau : MemorylessStrategy V) (v : V) : GamePlay V
  | 0 => v
  | n + 1 => pairedMove A sigma tau (pairedPlay A sigma tau v n)

/-- Dos estrategias legales determinan una partida compatible con ambas. -/
theorem pairedPlay_consistent {V : Type} (A : Arena V)
    (sigma tau : MemorylessStrategy V) (v : V)
    (hs : validMemorylessStrategy A A.V_acc sigma)
    (ht : validMemorylessStrategy A A.V_rej tau) :
    playConsistentAcc A sigma (pairedPlay A sigma tau v) ∧
    playConsistentRej A tau (pairedPlay A sigma tau v) := by
  have hv : validPlay A (pairedPlay A sigma tau v) := by
    intro n
    change A.E _ (pairedMove A sigma tau (pairedPlay A sigma tau v n))
    by_cases ha : A.V_acc (pairedPlay A sigma tau v n)
    · rw [pairedMove, if_pos ha]
      exact hs _ ha
    · rw [pairedMove, if_neg ha]
      exact ht _ (arena_rej_of_not_acc A _ ha)
  refine ⟨⟨hv, ?_⟩, ⟨hv, ?_⟩⟩
  · intro n ha
    change pairedMove A sigma tau _ = _
    rw [pairedMove, if_pos ha]
  · intro n hr
    have ha : ¬ A.V_acc (pairedPlay A sigma tau v n) :=
      fun h => arena_owners_disjoint A _ ⟨h, hr⟩
    change pairedMove A sigma tau _ = _
    rw [pairedMove, if_neg ha]

theorem consistent_play_exists_acc {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (v : V)
    (hs : validMemorylessStrategy A A.V_acc sigma) :
    ∃ rho, rho 0 = v ∧ playConsistentAcc A sigma rho :=
  ⟨pairedPlay A sigma (defaultGameMove A) v, rfl,
    (pairedPlay_consistent A sigma (defaultGameMove A) v hs
      (defaultGameMove_valid A A.V_rej)).1⟩

theorem consistent_play_exists_rej {V : Type} (A : Arena V)
    (tau : MemorylessStrategy V) (v : V)
    (ht : validMemorylessStrategy A A.V_rej tau) :
    ∃ rho, rho 0 = v ∧ playConsistentRej A tau rho :=
  ⟨pairedPlay A (defaultGameMove A) tau v, rfl,
    (pairedPlay_consistent A (defaultGameMove A) tau v
      (defaultGameMove_valid A A.V_acc) ht).2⟩

/-- Exclusión de victorias simultáneas; no usa determinación ni finitud. -/
theorem winningRegions_disjoint {V : Type} (G : Game V) (v : V) :
    ¬ (WinningRegionAcc G v ∧ WinningRegionRej G v) := by
  rintro ⟨⟨sigma, hs⟩, ⟨tau, ht⟩⟩
  have hc := pairedPlay_consistent G.arena sigma tau v hs.1 ht.1
  exact ht.2 (pairedPlay G.arena sigma tau v) ⟨rfl, hc.2⟩
    (hs.2 (pairedPlay G.arena sigma tau v) ⟨rfl, hc.1⟩)

/-- Obligación de determinación uniforme, NO un axioma ni un teorema demostrado.
Para las arenas finitas de la tesis deberá probarse a partir de los algoritmos.
Su uso en una arena infinita requiere una justificación correspondiente. -/
def BuchiPositionalDeterminacy {V : Type} (A : Arena V) (F : V → Prop) : Prop :=
  ∃ sigma tau : MemorylessStrategy V, ∀ v,
    WinningStrategyAcc (buchiGame A F) sigma v ∨
    WinningStrategyRej (buchiGame A F) tau v

theorem positional_coverage_of_determinacy {V : Type} (A : Arena V) (F : V → Prop)
    (h : BuchiPositionalDeterminacy A F) (v : V) :
    WinningRegionAcc (buchiGame A F) v ∨ WinningRegionRej (buchiGame A F) v := by
  obtain ⟨sigma, tau, hwin⟩ := h
  exact (hwin v).elim (fun hs => Or.inl ⟨sigma, hs⟩) (fun ht => Or.inr ⟨tau, ht⟩)

-- Contraejemplo al antiguo axioma: dos vértices con solo bucles propios.
namespace GamesRegression

def loopArena : Arena Bool where
  V_acc := fun _ => False
  V_rej := fun _ => True
  partition := by intro v; simp
  E := fun v w => v = w
  total := fun v => ⟨v, rfl⟩

def target (v : Bool) : Prop := v = true

theorem reject_wins_false :
    WinningStrategyRej (buchiGame loopArena target) (fun v => v) false := by
  constructor
  · intro v hv
    rfl
  · rintro rho ⟨hinit, hcons⟩
    have hc : ∀ n, rho n = false := by
      intro n
      induction n with
      | zero => exact hinit
      | succ n ih =>
          have he := hcons.1 n
          change rho n = rho (n + 1) at he
          exact he.symm.trans ih
    intro hb
    obtain ⟨m, _, hm⟩ := hb 0
    change rho m = true at hm
    rw [hc m] at hm
    cases hm

def illegalJump : GamePlay Bool
  | 0 => false
  | _ + 1 => true

theorem illegalJump_buchi : buchiCondition target illegalJump :=
  fun n => ⟨n + 1, Nat.le_succ n, rfl⟩

/-- El enunciado antiguo completo falla incluso en una arena finita de dos vértices. -/
theorem old_determinacy_statement_false :
    ¬ (WinningRegionAcc (buchiGame loopArena target) false ∨
      ∃ tau : MemorylessStrategy Bool,
        validMemorylessStrategy loopArena loopArena.V_rej tau ∧
        ∀ rho : GamePlay Bool, rho 0 = false → ¬ buchiCondition target rho) := by
  intro h
  rcases h with ha | ⟨tau, _, hall⟩
  · exact winningRegions_disjoint (buchiGame loopArena target) false
      ⟨ha, ⟨(fun v => v), reject_wins_false⟩⟩
  · exact hall illegalJump rfl illegalJump_buchi

end GamesRegression

#print axioms pairedPlay_consistent
#print axioms consistent_play_exists_acc
#print axioms consistent_play_exists_rej
#print axioms winningRegions_disjoint
#print axioms positional_win_is_history_win_acc
#print axioms positional_win_is_history_win_rej
#print axioms GamesRegression.old_determinacy_statement_false


/- A strategy with explicit memory, reconstructed from the observed game history. -/
namespace GameMemory

def scan {V X : Type} (step : X → V → V → X) (initial : X)
    (history : List V) : X × Option V :=
  history.foldl (fun acc v =>
    match acc.2 with
    | none => (acc.1, some v)
    | some u => (step acc.1 u v, some v)) (initial, none)

def trace {V X : Type} (step : X → V → V → X) (initial : X)
    (rho : GamePlay V) : Nat → X
  | 0 => initial
  | n + 1 => step (trace step initial rho n) (rho n) (rho (n + 1))

theorem scan_play_prefix {V X : Type} (step : X → V → V → X)
    (initial : X) (rho : GamePlay V) (n : Nat) :
    scan step initial ((List.range (n + 1)).map rho) =
      (trace step initial rho n, some (rho n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    simp only [scan, List.foldl_append] at ih ⊢
    rw [ih]
    rfl

def strategy {V X : Type} (step : X → V → V → X) (initial : X)
    (choose : X → V → V) : HistoryStrategy V :=
  fun h v => choose (scan step initial (h ++ [v])).1 v

theorem strategy_on_play {V X : Type} (step : X → V → V → X)
    (initial : X) (choose : X → V → V) (rho : GamePlay V) (n : Nat) :
    strategy step initial choose ((List.range n).map rho) (rho n) =
      choose (trace step initial rho n) (rho n) := by
  have hprefix : (List.range n).map rho ++ [rho n] =
      (List.range (n + 1)).map rho := by
    rw [List.range_succ, List.map_append]
    rfl
  simp only [strategy, hprefix, scan_play_prefix]

theorem strategy_valid {V X : Type} (A : Arena V)
    (step : X → V → V → X) (initial : X) (choose : X → V → V)
    (hlegal : ∀ x v, A.V_acc v → A.E v (choose x v)) :
    validHistoryStrategy A A.V_acc (strategy step initial choose) :=
  fun _ v hv => hlegal _ v hv

/-- An explicit memory invariant holds along EVERY compatible play. -/
theorem invariant {V X : Type} (A : Arena V)
    (step : X → V → V → X) (initial : X) (choose : X → V → V)
    (I : X → V → Prop) (start : V) (hstart : I initial start)
    (hacc : ∀ x v, I x v → A.V_acc v →
      I (step x v (choose x v)) (choose x v))
    (hrej : ∀ x v w, I x v → A.V_rej v → A.E v w → I (step x v w) w)
    (rho : GamePlay V) (hzero : rho 0 = start)
    (hcons : historyPlayConsistent A A.V_acc (strategy step initial choose) rho) :
    ∀ n, I (trace step initial rho n) (rho n) := by
  intro n
  induction n with
  | zero => simpa only [trace, hzero] using hstart
  | succ n ih =>
    change I (step (trace step initial rho n) (rho n) (rho (n + 1))) (rho (n + 1))
    rcases arena_owner_cases A (rho n) with ha | hr
    · have he := hcons.2 n ha
      rw [strategy_on_play] at he
      rw [he]
      exact hacc _ _ ih ha
    · exact hrej _ _ _ ih hr (hcons.1 n)

#print axioms scan_play_prefix
#print axioms strategy_on_play
#print axioms strategy_valid
#print axioms invariant

end GameMemory


namespace GameHistory

def prepend {V : Type} (v : V) (rho : GamePlay V) : GamePlay V
  | 0 => v
  | n + 1 => rho n

def after {V : Type} (sigma : HistoryStrategy V) (v : V) : HistoryStrategy V :=
  fun h w => sigma (v :: h) w

theorem prepend_prefix {V : Type} (v : V) (rho : GamePlay V) (n : Nat) :
    (List.range (n + 1)).map (prepend v rho) = v :: (List.range n).map rho := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ih, List.range_succ, List.map_append]
    rfl

theorem prepend_buchi_iff {V : Type} (F : V → Prop) (v : V) (rho : GamePlay V) :
    buchiCondition F (prepend v rho) ↔ buchiCondition F rho := by
  constructor
  · intro hb n
    obtain ⟨m, hm, hF⟩ := hb (n + 1)
    cases m with
    | zero => omega
    | succ m => exact ⟨m, by omega, hF⟩
  · intro hb n
    obtain ⟨m, hm, hF⟩ := hb n
    exact ⟨m + 1, by omega, hF⟩

theorem after_valid {V : Type} (A : Arena V) (sigma : HistoryStrategy V) (v : V)
    (h : validHistoryStrategy A A.V_acc sigma) :
    validHistoryStrategy A A.V_acc (after sigma v) :=
  fun hst w hw => h (v :: hst) w hw

theorem prepend_consistent {V : Type} (A : Arena V) (sigma : HistoryStrategy V)
    (v w : V) (he : A.E v w) (hc : A.V_acc v → w = sigma [] v)
    (rho : GamePlay V) (hz : rho 0 = w)
    (hr : historyPlayConsistent A A.V_acc (after sigma v) rho) :
    historyPlayConsistent A A.V_acc sigma (prepend v rho) := by
  constructor
  · intro n
    cases n with
    | zero => simpa only [prepend, hz] using he
    | succ n => exact hr.1 n
  · intro n hn
    cases n with
    | zero => simpa only [prepend, hz, List.range_zero, List.map_nil] using hc hn
    | succ n =>
      change rho (n + 1) = sigma ((List.range (n + 1)).map (prepend v rho)) (rho n)
      rw [prepend_prefix]
      exact hr.2 n hn

/-- The SAME strategy, with the preceding vertex retained, wins after a compatible edge. -/
theorem winning_after_edge {V : Type} (A : Arena V) (F : V → Prop)
    (sigma : HistoryStrategy V) (v w : V)
    (hw : HistoryWinningStrategyAcc (buchiGame A F) sigma v)
    (he : A.E v w) (hc : A.V_acc v → w = sigma [] v) :
    HistoryWinningStrategyAcc (buchiGame A F) (after sigma v) w := by
  refine ⟨after_valid A sigma v hw.1, ?_⟩
  rintro rho ⟨hz, hr⟩
  exact (prepend_buchi_iff F v rho).mp
    (hw.2 (prepend v rho) ⟨rfl, prepend_consistent A sigma v w he hc rho hz hr⟩)

theorem winning_chosen_successor {V : Type} (A : Arena V) (F : V → Prop)
    (sigma : HistoryStrategy V) (v : V)
    (hw : HistoryWinningStrategyAcc (buchiGame A F) sigma v) (ho : A.V_acc v) :
    HistoryWinningStrategyAcc (buchiGame A F) (after sigma v) (sigma [] v) :=
  winning_after_edge A F sigma v _ hw (hw.1 [] v ho) (fun _ => rfl)

theorem winning_reject_successor {V : Type} (A : Arena V) (F : V → Prop)
    (sigma : HistoryStrategy V) (v w : V)
    (hw : HistoryWinningStrategyAcc (buchiGame A F) sigma v)
    (ho : A.V_rej v) (he : A.E v w) :
    HistoryWinningStrategyAcc (buchiGame A F) (after sigma v) w :=
  winning_after_edge A F sigma v w hw he
    (fun ha => False.elim (arena_owners_disjoint A v ⟨ha, ho⟩))

def afterHistory {V : Type} (sigma : HistoryStrategy V) (h : List V) : HistoryStrategy V :=
  fun rest v => sigma (h ++ rest) v

inductive Reach {V : Type} (A : Arena V) (sigma : HistoryStrategy V) (start : V) :
    List V → V → Prop
  | root : Reach A sigma start [] start
  | step {h v w} : Reach A sigma start h v → A.E v w →
      (A.V_acc v → w = sigma h v) → Reach A sigma start (h ++ [v]) w

theorem winning_after_history {V : Type} (A : Arena V) (F : V → Prop)
    (sigma : HistoryStrategy V) (start : V)
    (hw : HistoryWinningStrategyAcc (buchiGame A F) sigma start)
    (h : List V) (v : V) (hr : Reach A sigma start h v) :
    HistoryWinningStrategyAcc (buchiGame A F) (afterHistory sigma h) v := by
  induction hr with
  | root =>
    have heq : afterHistory sigma [] = sigma := by
      funext rest w
      rfl
    rw [heq]
    exact hw
  | @step h v w hr he hc ih =>
    have ht := winning_after_edge A F (afterHistory sigma h) v w ih he
      (by simpa only [afterHistory, List.append_nil] using hc)
    have heq : after (afterHistory sigma h) v = afterHistory sigma (h ++ [v]) := by
      funext rest z
      simp only [after, afterHistory, List.append_assoc, List.singleton_append]
    rw [← heq]
    exact ht

noncomputable def next {V : Type} (A : Arena V) (sigma : HistoryStrategy V)
    (h : List V) (v : V) : V :=
  if A.V_acc v then sigma h v else defaultGameMove A v

noncomputable def buildPrefix {V : Type} (A : Arena V) (sigma : HistoryStrategy V)
    (start : V) : Nat → List V × V
  | 0 => ([], start)
  | n + 1 => let p := buildPrefix A sigma start n
    (p.1 ++ [p.2], next A sigma p.1 p.2)

noncomputable def builtPlay {V : Type} (A : Arena V) (sigma : HistoryStrategy V)
    (start : V) : GamePlay V := fun n => (buildPrefix A sigma start n).2

theorem buildPrefix_history {V : Type} (A : Arena V) (sigma : HistoryStrategy V)
    (start : V) (n : Nat) :
    (buildPrefix A sigma start n).1 = (List.range n).map (builtPlay A sigma start) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (buildPrefix A sigma start n).1 ++ [(buildPrefix A sigma start n).2] = _
    rw [List.range_succ, List.map_append, ih]
    rfl

/-- Legal historical strategies always have a compatible infinite play, even on infinite arenas. -/
theorem consistent_play_exists {V : Type} (A : Arena V) (sigma : HistoryStrategy V)
    (start : V) (hl : validHistoryStrategy A A.V_acc sigma) :
    ∃ rho, rho 0 = start ∧ historyPlayConsistent A A.V_acc sigma rho := by
  refine ⟨builtPlay A sigma start, rfl, ?_, ?_⟩
  · intro n
    change A.E (builtPlay A sigma start n)
      (next A sigma (buildPrefix A sigma start n).1 (builtPlay A sigma start n))
    by_cases ho : A.V_acc (builtPlay A sigma start n)
    · rw [next, if_pos ho]; exact hl _ _ ho
    · rw [next, if_neg ho]
      exact defaultGameMove_valid A (fun _ => True) _ trivial
  · intro n ho
    change next A sigma (buildPrefix A sigma start n).1 (builtPlay A sigma start n) = _
    rw [next, if_pos ho, buildPrefix_history]

#print axioms prepend_buchi_iff
#print axioms prepend_consistent
#print axioms winning_after_edge
#print axioms winning_after_history
#print axioms consistent_play_exists

end GameHistory


namespace GameHistory

/-- A finite segment retains the absolute history at every strategy consultation.
The list records departed vertices and excludes the final vertex. -/
inductive Segment {V : Type} (A : Arena V) (sigma : HistoryStrategy V) :
    List V → V → List V → V → Prop
  | nil (h : List V) (v : V) : Segment A sigma h v [] v
  | cons {h v w xs z} : A.E v w →
      (A.V_acc v → w = sigma h v) →
      Segment A sigma (h ++ [v]) w xs z →
      Segment A sigma h v (v :: xs) z

theorem Segment.reach {V : Type} {A : Arena V} {sigma : HistoryStrategy V}
    {h : List V} {v : V} {xs : List V} {w start : V}
    (hs : Segment A sigma h v xs w) (hr : Reach A sigma start h v) :
    Reach A sigma start (h ++ xs) w := by
  induction hs with
  | nil h v => simpa only [List.append_nil] using hr
  | @cons h v u xs w he hc ht ih =>
    have hn := ih (Reach.step hr he hc)
    simpa only [List.append_assoc, List.singleton_append] using hn

theorem Segment.append {V : Type} {A : Arena V} {sigma : HistoryStrategy V}
    {h : List V} {v w z : V} {xs ys : List V}
    (hs : Segment A sigma h v xs w)
    (ht : Segment A sigma (h ++ xs) w ys z) :
    Segment A sigma h v (xs ++ ys) z := by
  induction hs with
  | nil h v => simpa only [List.append_nil, List.nil_append] using ht
  | @cons h v u xs w he hc hs ih =>
    apply Segment.cons he hc
    apply ih
    simpa only [List.append_assoc, List.singleton_append] using ht

#print axioms Segment.reach
#print axioms Segment.append

end GameHistory


namespace GameHistory

def prependList {V : Type} : List V → GamePlay V → GamePlay V
  | [], rho => rho
  | v :: xs, rho => prepend v (prependList xs rho)

theorem prependList_prefix {V : Type} (xs : List V) (rho : GamePlay V) :
    (List.range xs.length).map (prependList xs rho) = xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [List.length_cons, prependList, prepend_prefix, ih]

theorem prependList_buchi_iff {V : Type} (F : V → Prop)
    (xs : List V) (rho : GamePlay V) :
    buchiCondition F (prependList xs rho) ↔ buchiCondition F rho := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [prependList, prepend_buchi_iff, ih]

theorem Reach.to_segment {V : Type} {A : Arena V} {sigma : HistoryStrategy V}
    {start v : V} {h : List V} (hr : Reach A sigma start h v) :
    Segment A sigma [] start h v := by
  induction hr with
  | root => exact Segment.nil _ _
  | step hr he hc ih =>
    exact ih.append (Segment.cons he hc (Segment.nil _ _))

/-- Attach a compatible infinite suffix to a finite segment, preserving all
absolute histories in the strategy consulted along the resulting play. -/
theorem Segment.prepend_consistent {V : Type} {A : Arena V} {sigma : HistoryStrategy V}
    {h : List V} {v w : V} {xs : List V}
    (hs : Segment A sigma h v xs w) (rho : GamePlay V)
    (hz : rho 0 = w)
    (hc : historyPlayConsistent A A.V_acc (afterHistory sigma (h ++ xs)) rho) :
    (prependList xs rho) 0 = v ∧
      historyPlayConsistent A A.V_acc (afterHistory sigma h) (prependList xs rho) := by
  induction hs with
  | nil h v =>
    exact ⟨hz, by simpa only [List.append_nil, prependList] using hc⟩
  | @cons h v u xs w he hchoice hs ih =>
    have htail := ih hz (by
      simpa only [List.append_assoc, List.singleton_append] using hc)
    have hafter : after (afterHistory sigma h) v = afterHistory sigma (h ++ [v]) := by
      funext rest z
      simp only [after, afterHistory, List.append_assoc, List.singleton_append]
    refine ⟨rfl, ?_⟩
    apply GameHistory.prepend_consistent A (afterHistory sigma h) v u he
      (by simpa only [afterHistory, List.append_nil] using hchoice)
      (prependList xs rho) htail.1
    rw [hafter]
    exact htail.2

/-- Every compatible finite history of a legal strategy has a compatible
infinite extension whose prefix is exactly that history. -/
theorem Reach.infinite_extension {V : Type} {A : Arena V} {sigma : HistoryStrategy V}
    {start v : V} {h : List V} (hr : Reach A sigma start h v)
    (hl : validHistoryStrategy A A.V_acc sigma) :
    ∃ rho : GamePlay V, rho 0 = start ∧ historyPlayConsistent A A.V_acc sigma rho ∧
      (List.range h.length).map rho = h := by
  have hlegal : validHistoryStrategy A A.V_acc (afterHistory sigma h) :=
    fun rest z ho => hl (h ++ rest) z ho
  obtain ⟨rho, hz, hc⟩ := consistent_play_exists A (afterHistory sigma h) v hlegal
  have hfull := hr.to_segment.prepend_consistent rho hz hc
  have heq : afterHistory sigma [] = sigma := by
    funext rest z
    rfl
  rw [heq] at hfull
  exact ⟨prependList h rho, hfull.1, hfull.2, prependList_prefix h rho⟩

#print axioms prependList_prefix
#print axioms prependList_buchi_iff
#print axioms Reach.to_segment
#print axioms Segment.prepend_consistent
#print axioms Reach.infinite_extension

end GameHistory


namespace GameHistory

theorem map_prefix_agree {I V : Type} (xs : List I) (f g : I → V)
    (ys zs : List V) (h : xs.map f ++ ys = xs.map g ++ zs) :
    ∀ i, i ∈ xs → f i = g i := by
  induction xs with
  | nil => intro i hi; exact False.elim (List.not_mem_nil hi)
  | cons a xs ih =>
    have hh := List.cons.inj h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hh.1
    · exact ih hh.2 i hi

theorem range_tail (m n : Nat) (hmn : m ≤ n) :
    ∃ xs : List Nat, List.range n = List.range m ++ xs ∧
      ∀ k, k ∈ xs ↔ m ≤ k ∧ k < n := by
  have aux : ∀ d, ∃ xs : List Nat, List.range (m + d) = List.range m ++ xs ∧
      ∀ k, k ∈ xs ↔ m ≤ k ∧ k < m + d := by
    intro d
    induction d with
    | zero =>
      refine ⟨[], by simp, ?_⟩
      intro k
      simp only [List.not_mem_nil, Nat.add_zero, false_iff]
      omega
    | succ d ih =>
      obtain ⟨xs, hx, hmem⟩ := ih
      refine ⟨xs ++ [m + d], ?_, ?_⟩
      · change List.range ((m + d) + 1) = _
        rw [List.range_succ, hx, List.append_assoc]
      · intro k
        simp only [List.mem_append, List.mem_singleton, hmem]
        omega
  obtain ⟨d, hd⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [hd]
  exact aux d

/-- Compatible plays that agree on growing initial intervals have a single
compatible limit play retaining every one of those intervals. -/
theorem coherent_limit {V : Type} (A : Arena V) (sigma : HistoryStrategy V)
    (start : V) (p : Nat → GamePlay V) (len : Nat → Nat)
    (hlarge : ∀ n, n < len n)
    (hzero : ∀ n, p n 0 = start)
    (hcons : ∀ n, historyPlayConsistent A A.V_acc sigma (p n))
    (hagree : ∀ n m k, k < len n → k < len m → p n k = p m k) :
    ∃ rho : GamePlay V, rho 0 = start ∧ historyPlayConsistent A A.V_acc sigma rho ∧
      ∀ n, (List.range (len n)).map rho = (List.range (len n)).map (p n) := by
  let rho : GamePlay V := fun k => p k k
  have hmatch (n k : Nat) (hk : k < len n) : rho k = p n k :=
    hagree k n k (hlarge k) hk
  have hpref (n k : Nat) (hk : k ≤ len n) :
      (List.range k).map rho = (List.range k).map (p n) := by
    apply List.map_congr_left
    intro i hi
    exact hmatch n i (by have := List.mem_range.mp hi; omega)
  refine ⟨rho, hzero 0, ⟨?_, ?_⟩, fun n => hpref n (len n) (Nat.le_refl _)⟩
  · intro k
    have hk : k < len (k + 1) := by have := hlarge (k + 1); omega
    rw [hmatch (k + 1) k hk, hmatch (k + 1) (k + 1) (hlarge (k + 1))]
    exact (hcons (k + 1)).1 k
  · intro k ho
    have hk : k < len (k + 1) := by have := hlarge (k + 1); omega
    rw [hmatch (k + 1) k hk] at ho
    rw [hmatch (k + 1) (k + 1) (hlarge (k + 1)),
      hmatch (k + 1) k hk, hpref (k + 1) k (Nat.le_of_lt hk)]
    exact (hcons (k + 1)).2 k ho

#print axioms map_prefix_agree
#print axioms range_tail
#print axioms coherent_limit

end GameHistory


/- Natural-valued progress certificates for positional Buchi strategies.
Existence of a certificate is a separate mathematical obligation. -/
namespace BuchiProgress

/-- Descent outside F forces infinitely many visits to F. No finite arena
or global upper bound on the natural-valued rank is required. -/
theorem buchi_of_descent {V : Type} (F : V → Prop) (rank : V → Nat)
    (rho : GamePlay V)
    (hstep : ∀ n, ¬ F (rho n) → rank (rho (n + 1)) < rank (rho n)) :
    buchiCondition F rho := by
  classical
  intro n
  by_contra hfail
  have hbad (k : Nat) : ¬ F (rho (n + k)) :=
    fun hF => hfail ⟨n + k, by omega, hF⟩
  have bound : ∀ k, rank (rho (n + k)) + k ≤ rank (rho n) := by
    intro k
    induction k with
    | zero => simp only [Nat.add_zero, Nat.le_refl]
    | succ k ih =>
      have hd := hstep (n + k) (hbad k)
      change rank (rho ((n + k) + 1)) + (k + 1) ≤ rank (rho n)
      omega
  have impossible := bound (rank (rho n) + 1)
  omega

/-- A region closed under the prescribed Accept moves and ALL Reject moves,
with strict natural-rank descent at non-Buchi source vertices. -/
structure Certificate {V : Type} (A : Arena V) (F : V → Prop) where
  region : V → Prop
  rank : V → Nat
  acc_step : ∀ v, region v → A.V_acc v →
    ∃ w, A.E v w ∧ region w ∧ (¬ F v → rank w < rank v)
  rej_step : ∀ v w, region v → A.V_rej v → A.E v w →
    region w ∧ (¬ F v → rank w < rank v)

noncomputable def Certificate.strategy {V : Type} {A : Arena V} {F : V → Prop}
    (c : Certificate A F) : MemorylessStrategy V :=
  fun v => if h : c.region v ∧ A.V_acc v then
    Classical.choose (c.acc_step v h.1 h.2)
  else defaultGameMove A v

theorem Certificate.strategy_spec {V : Type} {A : Arena V} {F : V → Prop}
    (c : Certificate A F) (v : V) (hr : c.region v) (ha : A.V_acc v) :
    A.E v (c.strategy v) ∧ c.region (c.strategy v) ∧
      (¬ F v → c.rank (c.strategy v) < c.rank v) := by
  simp only [Certificate.strategy, dif_pos (And.intro hr ha)]
  exact Classical.choose_spec (c.acc_step v hr ha)

theorem Certificate.strategy_valid {V : Type} {A : Arena V} {F : V → Prop}
    (c : Certificate A F) : validMemorylessStrategy A A.V_acc c.strategy := by
  intro v ha
  by_cases hr : c.region v
  · exact (c.strategy_spec v hr ha).1
  · have hn : ¬ (c.region v ∧ A.V_acc v) := fun h => hr h.1
    simp only [Certificate.strategy, dif_neg hn]
    exact defaultGameMove_valid A A.V_acc v ha

theorem Certificate.invariant {V : Type} {A : Arena V} {F : V → Prop}
    (c : Certificate A F) (start : V) (hs : c.region start)
    (rho : GamePlay V) (hz : rho 0 = start)
    (hc : playConsistentAcc A c.strategy rho) : ∀ n, c.region (rho n) := by
  intro n
  induction n with
  | zero => simpa only [hz] using hs
  | succ n ih =>
    rcases arena_owner_cases A (rho n) with ha | hr
    · rw [hc.2 n ha]
      exact (c.strategy_spec (rho n) ih ha).2.1
    · exact (c.rej_step (rho n) (rho (n + 1)) ih hr (hc.1 n)).1

/-- ONE positional strategy wins from EVERY vertex of the certified region. -/
theorem Certificate.wins {V : Type} {A : Arena V} {F : V → Prop}
    (c : Certificate A F) (start : V) (hs : c.region start) :
    WinningStrategyAcc (buchiGame A F) c.strategy start := by
  refine ⟨c.strategy_valid, ?_⟩
  rintro rho ⟨hz, hc⟩
  apply buchi_of_descent F c.rank rho
  intro n hF
  have hi := c.invariant start hs rho hz hc n
  rcases arena_owner_cases A (rho n) with ha | hr
  · rw [hc.2 n ha]
    exact (c.strategy_spec (rho n) hi ha).2.2 hF
  · exact (c.rej_step (rho n) (rho (n + 1)) hi hr (hc.1 n)).2 hF

theorem Certificate.winning_region {V : Type} {A : Arena V} {F : V → Prop}
    (c : Certificate A F) (start : V) (hs : c.region start) :
    WinningRegionAcc (buchiGame A F) start :=
  ⟨c.strategy, c.wins start hs⟩

#print axioms buchi_of_descent
#print axioms Certificate.strategy_spec
#print axioms Certificate.strategy_valid
#print axioms Certificate.invariant
#print axioms Certificate.wins
#print axioms Certificate.winning_region

end BuchiProgress


/-- Local finiteness of successors; this does not assert a finite vertex set. -/
def Arena.FinitelyBranching {V : Type} (A : Arena V) : Prop :=
  ∀ v, Finite {w : V // A.E v w}

/-- A predicate covered by the image of a finite type has finitely many witnesses. -/
theorem finite_subtype_of_cover {I V : Type} [Finite I] (P : V → Prop)
    (f : I → V) (hc : ∀ v, P v → ∃ i, f i = v) : Finite {v : V // P v} := by
  classical
  let index (v : {v : V // P v}) : I := Classical.choose (hc v.val v.property)
  have hs (v : {v : V // P v}) : f (index v) = v.val :=
    Classical.choose_spec (hc v.val v.property)
  apply Finite.of_injective index
  intro v w h
  apply Subtype.ext
  exact (hs v).symm.trans ((congrArg f h).trans (hs w))

#print axioms finite_subtype_of_cover


namespace BuchiProgress

/-- Positions with some historical Buchi winning strategy. -/
def HistoricalRegion {V : Type} (A : Arena V) (F : V → Prop) (v : V) : Prop :=
  ∃ sigma, HistoryWinningStrategyAcc (buchiGame A F) sigma v

/-- Finite stages of reachability to F while staying in W. -/
def Stage {V : Type} (A : Arena V) (W F : V → Prop) : Nat → V → Prop
  | 0, v => W v ∧ F v
  | n + 1, v => W v ∧ (F v ∨
      (A.V_acc v ∧ ∃ w, A.E v w ∧ Stage A W F n w) ∨
      (A.V_rej v ∧ ∀ w, A.E v w → Stage A W F n w))

theorem stage_region {V : Type} {A : Arena V} {W F : V → Prop}
    {n : Nat} {v : V} (h : Stage A W F n v) : W v := by
  cases n <;> exact h.1

theorem stage_succ {V : Type} {A : Arena V} {W F : V → Prop}
    {n : Nat} {v : V} (h : Stage A W F n v) : Stage A W F (n + 1) v := by
  induction n generalizing v with
  | zero => exact ⟨h.1, Or.inl h.2⟩
  | succ n ih =>
    refine ⟨h.1, ?_⟩
    rcases h.2 with hF | ⟨ha, w, he, hs⟩ | ⟨hr, hs⟩
    · exact Or.inl hF
    · exact Or.inr (Or.inl ⟨ha, w, he, ih hs⟩)
    · exact Or.inr (Or.inr ⟨hr, fun w he => ih (hs w he)⟩)

theorem stage_mono {V : Type} {A : Arena V} {W F : V → Prop}
    {n m : Nat} {v : V} (hnm : n ≤ m) (h : Stage A W F n v) :
    Stage A W F m v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => exact h
  | succ k ih => exact stage_succ ih

theorem historical_acc_closed {V : Type} {A : Arena V} {F : V → Prop}
    {v : V} (h : HistoricalRegion A F v) (ha : A.V_acc v) :
    ∃ w, A.E v w ∧ HistoricalRegion A F w := by
  obtain ⟨sigma, hs⟩ := h
  exact ⟨sigma [] v, hs.1 [] v ha, GameHistory.after sigma v,
    GameHistory.winning_chosen_successor A F sigma v hs ha⟩

theorem historical_rej_closed {V : Type} {A : Arena V} {F : V → Prop}
    {v w : V} (h : HistoricalRegion A F v) (hr : A.V_rej v) (he : A.E v w) :
    HistoricalRegion A F w := by
  obtain ⟨sigma, hs⟩ := h
  exact ⟨GameHistory.after sigma v,
    GameHistory.winning_reject_successor A F sigma v w hs hr he⟩

/-- Existence of stages suffices to construct the rank; it is not assumed globally. -/
noncomputable def certificateOfStages {V : Type} (A : Arena V) (W F : V → Prop)
    (ha : ∀ v, W v → A.V_acc v → ∃ w, A.E v w ∧ W w)
    (hr : ∀ v w, W v → A.V_rej v → A.E v w → W w)
    (hs : ∀ v, W v → ∃ n, Stage A W F n v) : Certificate A F := by
  classical
  let rank : V → Nat := fun v => if h : W v then Nat.find (hs v h) else 0
  have spec (v : V) (hv : W v) : Stage A W F (rank v) v := by
    simp only [rank, dif_pos hv]
    exact Nat.find_spec (hs v hv)
  have minimal (v : V) (hv : W v) (n : Nat) (hn : Stage A W F n v) :
      rank v ≤ n := by
    simp only [rank, dif_pos hv]
    exact Nat.find_min' (hs v hv) hn
  refine ⟨W, rank, ?_, ?_⟩
  · intro v hv ho
    by_cases hF : F v
    · obtain ⟨w, he, hw⟩ := ha v hv ho
      exact ⟨w, he, hw, fun hn => False.elim (hn hF)⟩
    · have h := spec v hv
      cases hn : rank v with
      | zero =>
        rw [hn] at h
        exact False.elim (hF h.2)
      | succ n =>
        rw [hn] at h
        rcases h.2 with hf | ⟨_, w, he, hw⟩ | ⟨hrej, _⟩
        · exact False.elim (hF hf)
        · exact ⟨w, he, stage_region hw, fun _ => by
            have hle := minimal w (stage_region hw) n hw
            omega⟩
        · exact False.elim (arena_owners_disjoint A v ⟨ho, hrej⟩)
  · intro v w hv ho he
    refine ⟨hr v w hv ho he, ?_⟩
    intro hF
    have h := spec v hv
    cases hn : rank v with
    | zero =>
      rw [hn] at h
      exact False.elim (hF h.2)
    | succ n =>
      rw [hn] at h
      rcases h.2 with hf | ⟨hacc, _⟩ | ⟨_, hall⟩
      · exact False.elim (hF hf)
      · exact False.elim (arena_owners_disjoint A v ⟨hacc, ho⟩)
      · have hle := minimal w (stage_region (hall w he)) n (hall w he)
        omega

#print axioms stage_mono
#print axioms historical_acc_closed
#print axioms historical_rej_closed
#print axioms certificateOfStages

end BuchiProgress


namespace BuchiProgress

theorem finite_nat_bound {I : Type} [Finite I] (f : I → Nat) :
    ∃ n, ∀ i, f i ≤ n := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  exact ⟨Finset.univ.sup f, fun i => Finset.le_sup (Finset.mem_univ i)⟩

/-- If all successors enter some finite stage, finite branching provides
one common stage for them. This is a local bound, not a global arena bound. -/
theorem successors_stage_bound {V : Type} (A : Arena V) (W F : V → Prop)
    (hf : A.FinitelyBranching) (v : V)
    (h : ∀ w, A.E v w → ∃ n, Stage A W F n w) :
    ∃ n, ∀ w, A.E v w → Stage A W F n w := by
  classical
  letI : Finite {w : V // A.E v w} := hf v
  let level (w : {w : V // A.E v w}) : Nat := Classical.choose (h w.val w.property)
  obtain ⟨n, hn⟩ := finite_nat_bound level
  refine ⟨n, ?_⟩
  intro w he
  exact stage_mono (hn ⟨w, he⟩) (Classical.choose_spec (h w he))

/-- Outside every finite stage there is a compatible successor also outside.
The residual strategy retains the original history. -/
theorem outside_successor {V : Type} (A : Arena V) (F : V → Prop)
    (hf : A.FinitelyBranching) (sigma : HistoryStrategy V) (v : V)
    (hw : HistoryWinningStrategyAcc (buchiGame A F) sigma v)
    (hout : ¬ ∃ n, Stage A (HistoricalRegion A F) F n v) :
    ∃ w, A.E v w ∧ (A.V_acc v → w = sigma [] v) ∧
      ¬ ∃ n, Stage A (HistoricalRegion A F) F n w := by
  classical
  rcases arena_owner_cases A v with ha | hr
  · refine ⟨sigma [] v, hw.1 [] v ha, fun _ => rfl, ?_⟩
    rintro ⟨n, hn⟩
    exact hout ⟨n + 1, ⟨⟨sigma, hw⟩,
      Or.inr (Or.inl ⟨ha, sigma [] v, hw.1 [] v ha, hn⟩)⟩⟩
  · have hex : ∃ w, A.E v w ∧
        ¬ ∃ n, Stage A (HistoricalRegion A F) F n w := by
      by_contra hnone
      have hall (w : V) (he : A.E v w) :
          ∃ n, Stage A (HistoricalRegion A F) F n w := by
        by_contra hn
        exact hnone ⟨w, he, hn⟩
      obtain ⟨n, hn⟩ := successors_stage_bound A (HistoricalRegion A F) F hf v hall
      exact hout ⟨n + 1, ⟨⟨sigma, hw⟩, Or.inr (Or.inr ⟨hr, hn⟩)⟩⟩
    obtain ⟨w, he, ho⟩ := hex
    exact ⟨w, he, fun ha => False.elim (arena_owners_disjoint A v ⟨ha, hr⟩), ho⟩

/-- A hypothetical history that is winning but outside every finite stage. -/
structure OutsideNode {V : Type} (A : Arena V) (F : V → Prop)
    (sigma : HistoryStrategy V) where
  history : List V
  current : V
  winning : HistoryWinningStrategyAcc (buchiGame A F)
    (GameHistory.afterHistory sigma history) current
  outside : ¬ ∃ n, Stage A (HistoricalRegion A F) F n current

noncomputable def OutsideNode.next {V : Type} {A : Arena V} {F : V → Prop}
    {sigma : HistoryStrategy V} (hf : A.FinitelyBranching) (x : OutsideNode A F sigma) :
    OutsideNode A F sigma := by
  let hx := outside_successor A F hf (GameHistory.afterHistory sigma x.history)
    x.current x.winning x.outside
  let w := Classical.choose hx
  have hs := Classical.choose_spec hx
  refine ⟨x.history ++ [x.current], w, ?_, hs.2.2⟩
  have hw := GameHistory.winning_after_edge A F
    (GameHistory.afterHistory sigma x.history) x.current w x.winning hs.1 hs.2.1
  have heq : GameHistory.after (GameHistory.afterHistory sigma x.history) x.current =
      GameHistory.afterHistory sigma (x.history ++ [x.current]) := by
    funext rest z
    simp only [GameHistory.after, GameHistory.afterHistory,
      List.append_assoc, List.singleton_append]
  rw [heq] at hw
  exact hw

theorem OutsideNode.next_spec {V : Type} {A : Arena V} {F : V → Prop}
    {sigma : HistoryStrategy V} (hf : A.FinitelyBranching) (x : OutsideNode A F sigma) :
    (x.next hf).history = x.history ++ [x.current] ∧
    A.E x.current (x.next hf).current ∧
    (A.V_acc x.current → (x.next hf).current = sigma x.history x.current) := by
  have hs := Classical.choose_spec
    (outside_successor A F hf (GameHistory.afterHistory sigma x.history)
      x.current x.winning x.outside)
  refine ⟨rfl, hs.1, ?_⟩
  intro ha
  have he := hs.2.1 ha
  change (x.next hf).current = sigma (x.history ++ []) x.current at he
  simpa only [List.append_nil] using he

noncomputable def outsideChain {V : Type} {A : Arena V} {F : V → Prop}
    {sigma : HistoryStrategy V} (hf : A.FinitelyBranching)
    (x : OutsideNode A F sigma) : Nat → OutsideNode A F sigma
  | 0 => x
  | n + 1 => (outsideChain hf x n).next hf

/-- A hypothetical counterexample yields ONE infinite play of the same sigma,
not a sequence of unrelated winning strategies. -/
theorem outside_play {V : Type} {A : Arena V} {F : V → Prop}
    {sigma : HistoryStrategy V} (hf : A.FinitelyBranching)
    (x : OutsideNode A F sigma) (hx : x.history = []) :
    ∃ rho, rho 0 = x.current ∧
      historyPlayConsistent A A.V_acc sigma rho ∧ ∀ n, ¬ F (rho n) := by
  let node := outsideChain hf x
  let rho : GamePlay V := fun n => (node n).current
  have hist : ∀ n, (node n).history = (List.range n).map rho := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      change ((node n).next hf).history = _
      rw [((node n).next_spec hf).1, ih, List.range_succ, List.map_append]
      rfl
  refine ⟨rho, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro n
    exact ((node n).next_spec hf).2.1
  · intro n ha
    have h := ((node n).next_spec hf).2.2 ha
    rw [hist n] at h
    exact h
  · intro n hF
    exact (node n).outside ⟨0, ⟨
      ⟨GameHistory.afterHistory sigma (node n).history, (node n).winning⟩, hF⟩⟩

/-- Historical Buchi victory enters a finite reachability stage on a
finitely branching arena, even if the vertex type is infinite. -/
theorem historical_has_stage {V : Type} (A : Arena V) (F : V → Prop)
    (hf : A.FinitelyBranching) (v : V) (hw : HistoricalRegion A F v) :
    ∃ n, Stage A (HistoricalRegion A F) F n v := by
  classical
  by_contra hout
  obtain ⟨sigma, hs⟩ := hw
  have hres : GameHistory.afterHistory sigma [] = sigma := by
    funext h w
    rfl
  let x : OutsideNode A F sigma :=
    ⟨[], v, by rw [hres]; exact hs, hout⟩
  obtain ⟨rho, hz, hc, hbad⟩ := outside_play hf x rfl
  obtain ⟨n, _, hF⟩ := hs.2 rho ⟨hz, hc⟩ 0
  exact hbad n hF

noncomputable def historicalCertificate {V : Type} (A : Arena V) (F : V → Prop)
    (hf : A.FinitelyBranching) : Certificate A F :=
  certificateOfStages A (HistoricalRegion A F) F
    (fun _ hw ha => historical_acc_closed hw ha)
    (fun _ _ hw hr he => historical_rej_closed hw hr he)
    (historical_has_stage A F hf)

theorem historical_implies_positional {V : Type} (A : Arena V) (F : V → Prop)
    (hf : A.FinitelyBranching) (v : V) (hw : HistoricalRegion A F v) :
    WinningRegionAcc (buchiGame A F) v :=
  (historicalCertificate A F hf).winning_region v hw

theorem historical_iff_positional {V : Type} (A : Arena V) (F : V → Prop)
    (hf : A.FinitelyBranching) (v : V) :
    HistoricalRegion A F v ↔ WinningRegionAcc (buchiGame A F) v := by
  constructor
  · exact historical_implies_positional A F hf v
  · rintro ⟨sigma, hs⟩
    exact ⟨historyOfMemoryless sigma,
      positional_win_is_history_win_acc (buchiGame A F) sigma v hs⟩

#print axioms successors_stage_bound
#print axioms outside_successor
#print axioms OutsideNode.next_spec
#print axioms outside_play
#print axioms historical_has_stage
#print axioms historicalCertificate
#print axioms historical_implies_positional
#print axioms historical_iff_positional

end BuchiProgress
