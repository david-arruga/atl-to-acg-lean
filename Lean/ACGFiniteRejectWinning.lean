import ACGFiniteRejectTransport

/-!
Whole-game Reject transport from the indexed executable Büchi arena to the
semantic ACG acceptance game.

The transported semantic Reject strategy remembers one finite solver index.
At semantic Reject vertices it follows the finite positional Reject strategy.
At semantic Accept vertices it updates the remembered index to an executable
successor related to the observed semantic reply.  The only relaxed relation is
support/model containment, already isolated in `ACGFiniteRejectTransport`.
-/
namespace ACGFiniteRejectWinning

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteStrategyTransport ACGFiniteRejectTransport
open HistoricalGameDisjoint

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

abbrev SemPos := ACGGamePos C (ProgramState p)

abbrev FinArena (E : Listing C) (letter : S → P → Bool) :
    Arena (VertexIndex C p E letter) :=
  (adjacency C p E letter).toArena.toArena

noncomputable abbrev SemArena : Arena (SemPos C p) :=
  acgArena C (programACG decodeCoal flipCoal p)

abbrev decodeIndex (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) : SemPos C p :=
  decodeVertex C p (vertexAt C p E letter i)

/-- The relaxed support/model alternative can never turn a finite Accept vertex
into a semantic Reject model; hence finite Accept ownership transfers through
`Related` as well. -/
theorem related_finite_accept_implies_semantic_accept
    (E : Listing C) (letter : S → P → Bool)
    {i : VertexIndex C p E letter} {v : SemPos C p}
    (hrel : Related C p E letter i v)
    (hacc : (FinArena C p E letter).V_acc i) :
    (SemArena C p).V_acc v := by
  rcases hrel with hexact | hmodel
  · have hsem : (SemArena C p).V_acc (decodeIndex C p E letter i) :=
      (indexed_owner_correct C p E letter i).1 hacc
    change (SemArena C p).V_acc
      (decodeVertex C p (vertexAt C p E letter i)) at hsem
    change decodeVertex C p (vertexAt C p E letter i) = v at hexact
    rw [hexact] at hsem
    exact hsem
  · obtain ⟨s, H, L, hi, hv, hsub⟩ := hmodel
    subst v
    have hsem : (SemArena C p).V_acc (decodeIndex C p E letter i) :=
      (indexed_owner_correct C p E letter i).1 hacc
    change (SemArena C p).V_acc
      (decodeVertex C p (vertexAt C p E letter i)) at hsem
    rw [hi] at hsem
    simp [decodeVertex, SemArena, acgArena] at hsem

/-- At an observed semantic Accept move, choose any finite successor preserving
`Related` when one exists.  The proof below only uses this function under the
invariant, where existence is supplied by `related_accept_successor_exists`. -/
noncomputable def acceptFollow
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) (w : SemPos C p) :
    VertexIndex C p E letter := by
  classical
  exact if h : ∃ j : VertexIndex C p E letter,
      (FinArena C p E letter).E i j ∧ Related C p E letter j w then
    Classical.choose h
  else i

theorem acceptFollow_spec
    (E : Listing C) (letter : S → P → Bool)
    {i : VertexIndex C p E letter} {w : SemPos C p}
    (hex : ∃ j : VertexIndex C p E letter,
      (FinArena C p E letter).E i j ∧ Related C p E letter j w) :
    (FinArena C p E letter).E i (acceptFollow C p E letter i w) ∧
      Related C p E letter (acceptFollow C p E letter i w) w := by
  classical
  have hchosen := Classical.choose_spec hex
  simpa only [acceptFollow, dif_pos hex] using hchosen

/-- Memory update for the transported Reject strategy. -/
noncomputable def rejStep
    (E : Listing C) (letter : S → P → Bool)
    (tau : MemorylessStrategy (VertexIndex C p E letter)) :
    VertexIndex C p E letter → SemPos C p → SemPos C p →
      VertexIndex C p E letter := by
  classical
  exact fun i _ w =>
    if (FinArena C p E letter).V_rej i then tau i
    else acceptFollow C p E letter i w

/-- A legal finite Reject move is semantically legal from every semantic vertex
related to the finite memory index. -/
theorem related_reject_move_sound
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (tau : MemorylessStrategy (VertexIndex C p E letter))
    (htau : validMemorylessStrategy (FinArena C p E letter)
      (FinArena C p E letter).V_rej tau)
    {i : VertexIndex C p E letter} {v : SemPos C p}
    (hrel : Related C p E letter i v)
    (hrej : (SemArena C p).V_rej v) :
    (SemArena C p).E v (decodeIndex C p E letter (tau i)) := by
  have hfin : (FinArena C p E letter).V_rej i :=
    related_reject_implies_finite_reject C p E letter hrel hrej
  have hedge : (FinArena C p E letter).E i (tau i) := htau i hfin
  rcases hrel with hexact | hmodel
  · have hsem := indexed_edge_sound C p E letter hletter hedge
    change decodeVertex C p (vertexAt C p E letter i) = v at hexact
    change acgE C (programACG decodeCoal flipCoal p) v
      (decodeVertex C p (vertexAt C p E letter (tau i)))
    rw [← hexact]
    exact hsem
  · obtain ⟨s, H, L, hi, hv, hsub⟩ := hmodel
    subst v
    exact indexed_support_move_sound_under_model C p E letter
      s H L hi hsub hedge

/-- Semantic chooser reconstructed from the finite Reject strategy. Histories
outside the intended memory relation use the arena's default legal move. -/
noncomputable def rejChoose
    (E : Listing C) (letter : S → P → Bool)
    (tau : MemorylessStrategy (VertexIndex C p E letter)) :
    VertexIndex C p E letter → SemPos C p → SemPos C p := by
  classical
  exact fun i v =>
    if h : Related C p E letter i v ∧ (FinArena C p E letter).V_rej i then
      decodeIndex C p E letter (tau i)
    else
      defaultGameMove (SemArena C p) v

theorem rejChoose_legal
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (tau : MemorylessStrategy (VertexIndex C p E letter))
    (htau : validMemorylessStrategy (FinArena C p E letter)
      (FinArena C p E letter).V_rej tau) :
    ∀ i v, (SemArena C p).V_rej v →
      (SemArena C p).E v (rejChoose C p E letter tau i v) := by
  intro i v hv
  by_cases hr : Related C p E letter i v
  · have hfin : (FinArena C p E letter).V_rej i :=
      related_reject_implies_finite_reject C p E letter hr hv
    rw [rejChoose, dif_pos ⟨hr, hfin⟩]
    exact related_reject_move_sound C p E letter hletter tau htau hr hv
  · rw [rejChoose, dif_neg (fun h => hr h.1)]
    exact defaultGameMove_valid (SemArena C p) (SemArena C p).V_rej v hv

/-- A finite positional Reject winning strategy induces a semantic historical
Reject winning strategy from the decoded initial index. -/
theorem finite_reject_implies_semantic_history
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (i0 : VertexIndex C p E letter)
    (tau : MemorylessStrategy (VertexIndex C p E letter))
    (hwin : WinningStrategyRej
      (buchiGame (FinArena C p E letter)
        (fun i => i ∈ BuchiSolver.Worklist.maskSet (buchiVector C p E letter)))
      tau i0) :
    HistoryWinningStrategyRej
      (acgAcceptanceGame C (programACG decodeCoal flipCoal p))
      (GameMemory.strategy (rejStep C p E letter tau) i0
        (rejChoose C p E letter tau))
      (decodeIndex C p E letter i0) := by
  let step := rejStep C p E letter tau
  let choose := rejChoose C p E letter tau
  have hlegal : validHistoryStrategy (SemArena C p) (SemArena C p).V_rej
      (GameMemory.strategy step i0 choose) := by
    apply HistoricalGameDisjoint.RejectMemory.strategy_valid
    intro i v hv
    exact rejChoose_legal C p E letter hletter tau hwin.1 i v hv
  refine ⟨hlegal, ?_⟩
  intro rho hrho
  have hI : ∀ n, Related C p E letter
      (GameMemory.trace step i0 rho n) (rho n) := by
    apply HistoricalGameDisjoint.RejectMemory.invariant
      (SemArena C p) step i0 choose (Related C p E letter)
      (decodeIndex C p E letter i0)
    · exact Or.inl rfl
    · intro i v hi hv
      have hfin : (FinArena C p E letter).V_rej i :=
        related_reject_implies_finite_reject C p E letter hi hv
      have hchoose : choose i v = decodeIndex C p E letter (tau i) := by
        simp [choose, rejChoose, hi, hfin]
      have hstep : step i v (choose i v) = tau i := by
        simp [step, rejStep, hfin]
      rw [hstep, hchoose]
      exact Or.inl rfl
    · intro i v w hi hv he
      have hfinAcc : (FinArena C p E letter).V_acc i :=
        related_accept_implies_finite_accept C p E letter hi hv
      have hnotRej : ¬ (FinArena C p E letter).V_rej i := by
        intro hr
        exact arena_owners_disjoint (FinArena C p E letter) i ⟨hfinAcc, hr⟩
      obtain ⟨j, hij, hrelj⟩ :=
        related_accept_successor_exists C p E letter hletter hi hv he
      have hex : ∃ k : VertexIndex C p E letter,
          (FinArena C p E letter).E i k ∧ Related C p E letter k w :=
        ⟨j, hij, hrelj⟩
      have hf := acceptFollow_spec C p E letter hex
      change Related C p E letter (step i v w) w
      simpa [step, rejStep, hnotRej] using hf.2
    · exact hrho.1
    · exact hrho.2
  let pi : GamePlay (VertexIndex C p E letter) :=
    fun n => GameMemory.trace step i0 rho n
  have hpi_valid : validPlay (FinArena C p E letter) pi := by
    intro n
    by_cases hr : (FinArena C p E letter).V_rej (pi n)
    · have htau := hwin.1 (pi n) hr
      change (FinArena C p E letter).E (pi n) (tau (pi n)) at htau
      change (FinArena C p E letter).E (pi n) (pi (n + 1))
      change (FinArena C p E letter).E (pi n)
        (step (pi n) (rho n) (rho (n + 1)))
      simpa [step, rejStep, hr] using htau
    · have haccFin : (FinArena C p E letter).V_acc (pi n) :=
        ((FinArena C p E letter).partition (pi n)).mpr hr
      have hsemAcc : (SemArena C p).V_acc (rho n) :=
        related_finite_accept_implies_semantic_accept C p E letter
          (hI n) haccFin
      have heSem : (SemArena C p).E (rho n) (rho (n + 1)) :=
        hrho.2.1 n
      obtain ⟨j, hij, hrelj⟩ :=
        related_accept_successor_exists C p E letter hletter (hI n) hsemAcc heSem
      have hex : ∃ k : VertexIndex C p E letter,
          (FinArena C p E letter).E (pi n) k ∧
            Related C p E letter k (rho (n + 1)) :=
        ⟨j, hij, hrelj⟩
      have hf := acceptFollow_spec C p E letter hex
      change (FinArena C p E letter).E (pi n) (pi (n + 1))
      change (FinArena C p E letter).E (pi n)
        (step (pi n) (rho n) (rho (n + 1)))
      simpa [step, rejStep, hr] using hf.1
  have hpi_cons : playConsistentRej (FinArena C p E letter) tau pi := by
    refine ⟨hpi_valid, ?_⟩
    intro n hr
    change pi (n + 1) = tau (pi n)
    change step (pi n) (rho n) (rho (n + 1)) = tau (pi n)
    simp [step, rejStep, hr]
  have hpi_zero : pi 0 = i0 := rfl
  have hnotFin := hwin.2 pi ⟨hpi_zero, hpi_cons⟩
  intro hbSem
  apply hnotFin
  intro n
  obtain ⟨m, hnm, hm⟩ := hbSem n
  refine ⟨m, hnm, ?_⟩
  exact related_semantic_buchi_implies_finite C p E letter (hI m) hm

/-- Finite Reject victory therefore rules out semantic positional acceptance
from the corresponding decoded vertex. -/
theorem finite_reject_implies_not_semantic_accept
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (i0 : VertexIndex C p E letter)
    (tau : MemorylessStrategy (VertexIndex C p E letter))
    (hwin : WinningStrategyRej
      (buchiGame (FinArena C p E letter)
        (fun i => i ∈ BuchiSolver.Worklist.maskSet (buchiVector C p E letter)))
      tau i0) :
    ¬ WinningRegionAcc (acgAcceptanceGame C (programACG decodeCoal flipCoal p))
      (decodeIndex C p E letter i0) := by
  intro hacc
  have hh := finite_reject_implies_semantic_history
    C p E letter hletter i0 tau hwin
  exact HistoricalGameDisjoint.positionalAcc_historyRej_disjoint
    (acgAcceptanceGame C (programACG decodeCoal flipCoal p))
    (decodeIndex C p E letter i0) ⟨hacc, ⟨_, hh⟩⟩

#print axioms related_finite_accept_implies_semantic_accept
#print axioms acceptFollow_spec
#print axioms related_reject_move_sound
#print axioms rejChoose_legal
#print axioms finite_reject_implies_semantic_history
#print axioms finite_reject_implies_not_semantic_accept

end ACGFiniteRejectWinning
