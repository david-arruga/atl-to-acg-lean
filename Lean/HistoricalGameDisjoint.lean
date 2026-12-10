import Games

/-!
Disjointness between a positional Accept winner and a historical Reject winner,
plus the Reject-owned dual of the `GameMemory` validity/invariant lemmas.

These results are generic game infrastructure used by the finite-to-semantic ACG
transport. They do not assume positional determinacy for the semantic arena.
-/
namespace HistoricalGameDisjoint

namespace RejectMemory

/-- `GameMemory.strategy` is globally legal when its chooser is legal at every
Reject-owned vertex. -/
theorem strategy_valid {V X : Type} (A : Arena V)
    (step : X → V → V → X) (initial : X) (choose : X → V → V)
    (hlegal : ∀ x v, A.V_rej v → A.E v (choose x v)) :
    validHistoryStrategy A A.V_rej (GameMemory.strategy step initial choose) :=
  fun _ v hv => hlegal _ v hv

/-- Reject-owned dual of `GameMemory.invariant`: the memory invariant advances
through the chosen edge at Reject vertices and through an arbitrary observed
legal edge at Accept vertices. -/
theorem invariant {V X : Type} (A : Arena V)
    (step : X → V → V → X) (initial : X) (choose : X → V → V)
    (I : X → V → Prop) (start : V) (hstart : I initial start)
    (hrej : ∀ x v, I x v → A.V_rej v →
      I (step x v (choose x v)) (choose x v))
    (hacc : ∀ x v w, I x v → A.V_acc v → A.E v w → I (step x v w) w)
    (rho : GamePlay V) (hzero : rho 0 = start)
    (hcons : historyPlayConsistent A A.V_rej
      (GameMemory.strategy step initial choose) rho) :
    ∀ n, I (GameMemory.trace step initial rho n) (rho n) := by
  intro n
  induction n with
  | zero => simpa only [GameMemory.trace, hzero] using hstart
  | succ n ih =>
    change I (step (GameMemory.trace step initial rho n) (rho n) (rho (n + 1)))
      (rho (n + 1))
    rcases arena_owner_cases A (rho n) with ha | hr
    · exact hacc _ _ _ ih ha (hcons.1 n)
    · have he := hcons.2 n hr
      rw [GameMemory.strategy_on_play] at he
      rw [he]
      exact hrej _ _ ih hr

#print axioms strategy_valid
#print axioms invariant

end RejectMemory

/-- Prefix state for the unique play obtained by combining one positional
Accept strategy with one historical Reject strategy. The first component is
exactly the history strictly before the current vertex; the second component is
the current vertex. Keeping the prefix explicitly makes the construction
structurally recursive on `Nat`. -/
noncomputable def pairedPosHistoryState {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (tau : HistoryStrategy V) (v : V) :
    Nat → List V × V
  | 0 => ([], v)
  | n + 1 => by
      classical
      let st := pairedPosHistoryState A sigma tau v n
      let h := st.1
      let x := st.2
      let y := if A.V_acc x then sigma x else tau h x
      exact (h ++ [x], y)

/-- Current vertex extracted from the explicit prefix state. -/
noncomputable def pairedPosHistoryPlay {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (tau : HistoryStrategy V) (v : V) :
    GamePlay V :=
  fun n => (pairedPosHistoryState A sigma tau v n).2

/-- The stored prefix is exactly the usual chronological history of the play. -/
theorem pairedPosHistoryState_history {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (tau : HistoryStrategy V) (v : V) (n : Nat) :
    (pairedPosHistoryState A sigma tau v n).1 =
      (List.range n).map (pairedPosHistoryPlay A sigma tau v) := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [pairedPosHistoryState, pairedPosHistoryPlay, List.range_succ, ih]

@[simp] theorem pairedPosHistoryPlay_zero {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (tau : HistoryStrategy V) (v : V) :
    pairedPosHistoryPlay A sigma tau v 0 = v := by
  rfl

/-- At an Accept-owned current vertex the next paired-play vertex is exactly the
positional Accept strategy move. -/
theorem pairedPosHistoryPlay_succ_acc {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (tau : HistoryStrategy V) (v : V) (n : Nat)
    (ha : A.V_acc (pairedPosHistoryPlay A sigma tau v n)) :
    pairedPosHistoryPlay A sigma tau v (n + 1) =
      sigma (pairedPosHistoryPlay A sigma tau v n) := by
  classical
  have ha' : A.V_acc (pairedPosHistoryState A sigma tau v n).2 := by
    simpa [pairedPosHistoryPlay] using ha
  change
    (if A.V_acc (pairedPosHistoryState A sigma tau v n).2 then
      sigma (pairedPosHistoryState A sigma tau v n).2
    else
      tau (pairedPosHistoryState A sigma tau v n).1
        (pairedPosHistoryState A sigma tau v n).2) =
      sigma (pairedPosHistoryState A sigma tau v n).2
  rw [if_pos ha']

/-- At a non-Accept current vertex the next paired-play vertex is exactly the
historical Reject strategy move on the chronological prefix. -/
theorem pairedPosHistoryPlay_succ_rej {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (tau : HistoryStrategy V) (v : V) (n : Nat)
    (hna : ¬ A.V_acc (pairedPosHistoryPlay A sigma tau v n)) :
    pairedPosHistoryPlay A sigma tau v (n + 1) =
      tau ((List.range n).map (pairedPosHistoryPlay A sigma tau v))
        (pairedPosHistoryPlay A sigma tau v n) := by
  classical
  change
    (if A.V_acc (pairedPosHistoryState A sigma tau v n).2 then
      sigma (pairedPosHistoryState A sigma tau v n).2
    else
      tau (pairedPosHistoryState A sigma tau v n).1
        (pairedPosHistoryState A sigma tau v n).2) = _
  have hna' : ¬ A.V_acc (pairedPosHistoryState A sigma tau v n).2 := by
    simpa [pairedPosHistoryPlay] using hna
  rw [if_neg hna', pairedPosHistoryState_history]
  rfl

/-- The paired play is simultaneously consistent with the positional Accept
strategy and the historical Reject strategy. -/
theorem pairedPosHistoryPlay_consistent {V : Type} (A : Arena V)
    (sigma : MemorylessStrategy V) (tau : HistoryStrategy V) (v : V)
    (hs : validMemorylessStrategy A A.V_acc sigma)
    (ht : validHistoryStrategy A A.V_rej tau) :
    playConsistentAcc A sigma (pairedPosHistoryPlay A sigma tau v) ∧
      historyPlayConsistent A A.V_rej tau (pairedPosHistoryPlay A sigma tau v) := by
  let rho := pairedPosHistoryPlay A sigma tau v
  have hvalid : validPlay A rho := by
    intro n
    by_cases ha : A.V_acc (rho n)
    · rw [show rho (n + 1) = sigma (rho n) by
        exact pairedPosHistoryPlay_succ_acc A sigma tau v n ha]
      exact hs (rho n) ha
    · rw [show rho (n + 1) =
          tau ((List.range n).map rho) (rho n) by
        exact pairedPosHistoryPlay_succ_rej A sigma tau v n ha]
      exact ht ((List.range n).map rho) (rho n)
        (arena_rej_of_not_acc A (rho n) ha)
  refine ⟨⟨hvalid, ?_⟩, ⟨hvalid, ?_⟩⟩
  · intro n ha
    exact pairedPosHistoryPlay_succ_acc A sigma tau v n ha
  · intro n hr
    have hna : ¬ A.V_acc (rho n) := by
      intro ha
      exact arena_owners_disjoint A (rho n) ⟨ha, hr⟩
    exact pairedPosHistoryPlay_succ_rej A sigma tau v n hna

/-- Positional Accept victory and historical Reject victory are disjoint from
one and the same start vertex. -/
theorem positionalAcc_historyRej_disjoint {V : Type} (G : Game V) (v : V) :
    ¬ (WinningRegionAcc G v ∧
      ∃ tau : HistoryStrategy V, HistoryWinningStrategyRej G tau v) := by
  rintro ⟨⟨sigma, hs⟩, ⟨tau, ht⟩⟩
  let rho := pairedPosHistoryPlay G.arena sigma tau v
  have hc := pairedPosHistoryPlay_consistent G.arena sigma tau v hs.1 ht.1
  have hz : rho 0 = v := by
    simp [rho]
  have hw := hs.2 rho ⟨hz, hc.1⟩
  exact ht.2 rho ⟨hz, hc.2⟩ hw

#print axioms pairedPosHistoryState_history
#print axioms pairedPosHistoryPlay_succ_acc
#print axioms pairedPosHistoryPlay_succ_rej
#print axioms pairedPosHistoryPlay_consistent
#print axioms positionalAcc_historyRej_disjoint

end HistoricalGameDisjoint
