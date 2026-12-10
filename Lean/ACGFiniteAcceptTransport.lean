import ACGFiniteStrategyTransport

/-!
Transport of Accept winning strategies from the indexed executable arena to the
full semantic ACG acceptance game.

The semantic strategy uses the current finite index as explicit memory. At
Accept vertices it decodes the finite positional move. At Reject vertices the
memory follows an indexed preimage of the semantic reply, whose existence is
provided by `indexed_reject_successor_complete`.
-/
namespace ACGFiniteAcceptTransport

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteStrategyTransport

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

/-- On a Reject-owned finite memory state, follow any semantic reply by choosing
one finite successor index decoding to that reply. Outside the invariant this
function is allowed to fall back to the old index. -/
noncomputable def rejectFollow
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) (w : SemPos C p) :
    VertexIndex C p E letter := by
  classical
  exact if h : ∃ j : VertexIndex C p E letter,
      (FinArena C p E letter).E i j ∧ decodeIndex C p E letter j = w then
    Classical.choose h
  else i

/-- Memory update for the transported Accept strategy. -/
noncomputable def accStep
    (E : Listing C) (letter : S → P → Bool)
    (sigma : MemorylessStrategy (VertexIndex C p E letter)) :
    VertexIndex C p E letter → SemPos C p → SemPos C p →
      VertexIndex C p E letter := by
  classical
  exact fun i _ w =>
    if (FinArena C p E letter).V_acc i then sigma i
    else rejectFollow C p E letter i w

/-- Semantic move selected from the finite memory. Histories violating the
memory/position invariant use the semantic arena's default legal move so that
the resulting history strategy remains globally legal. -/
noncomputable def accChoose
    (E : Listing C) (letter : S → P → Bool)
    (sigma : MemorylessStrategy (VertexIndex C p E letter)) :
    VertexIndex C p E letter → SemPos C p → SemPos C p := by
  classical
  exact fun i v =>
    if h : v = decodeIndex C p E letter i ∧ (FinArena C p E letter).V_acc i then
      decodeIndex C p E letter (sigma i)
    else
      defaultGameMove (SemArena C p) v

/-- The transported semantic chooser is legal at every Accept-owned semantic
position, including histories outside the intended memory invariant. -/
theorem accChoose_legal
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (sigma : MemorylessStrategy (VertexIndex C p E letter))
    (hsigma : validMemorylessStrategy (FinArena C p E letter)
      (FinArena C p E letter).V_acc sigma) :
    ∀ i v, (SemArena C p).V_acc v →
      (SemArena C p).E v (accChoose C p E letter sigma i v) := by
  intro i v hv
  by_cases hm : v = decodeIndex C p E letter i
  · have hsem : (SemArena C p).V_acc (decodeIndex C p E letter i) := by
      simpa only [hm] using hv
    have hfin : (FinArena C p E letter).V_acc i :=
      (indexed_owner_correct C p E letter i).2 hsem
    rw [accChoose, dif_pos ⟨hm, hfin⟩, hm]
    exact indexed_accept_move_sound C p E letter hletter sigma hsigma hfin
  · rw [accChoose, dif_neg (fun h => hm h.1)]
    exact defaultGameMove_valid (SemArena C p) (SemArena C p).V_acc v hv

/-- Along a semantic Reject edge satisfying the memory invariant, `accStep`
chooses a genuine finite successor and keeps the decoding invariant. -/
theorem accStep_reject
    (E : Listing C) (letter : S → P → Bool)
    (sigma : MemorylessStrategy (VertexIndex C p E letter))
    {i : VertexIndex C p E letter} {w : SemPos C p}
    (hrej : (SemArena C p).V_rej (decodeIndex C p E letter i))
    (hew : (SemArena C p).E (decodeIndex C p E letter i) w) :
    (FinArena C p E letter).E i
        (accStep C p E letter sigma i (decodeIndex C p E letter i) w) ∧
      decodeIndex C p E letter
        (accStep C p E letter sigma i (decodeIndex C p E letter i) w) = w := by
  have hnot : ¬ (FinArena C p E letter).V_acc i := by
    intro hi
    have hacc : (SemArena C p).V_acc (decodeIndex C p E letter i) :=
      (indexed_owner_correct C p E letter i).1 hi
    exact arena_owners_disjoint (SemArena C p) _ ⟨hacc, hrej⟩
  obtain ⟨j, hj, hdec⟩ :=
    indexed_reject_successor_complete C p E letter hrej hew
  have hex : ∃ k : VertexIndex C p E letter,
      (FinArena C p E letter).E i k ∧ decodeIndex C p E letter k = w :=
    ⟨j, hj, hdec⟩
  have hchosen := Classical.choose_spec hex
  simp only [accStep, if_neg hnot, rejectFollow, dif_pos hex]
  exact hchosen

/-- A finite positional Accept winning strategy induces a semantic historical
Accept winning strategy from the decoded initial index. -/
theorem finite_accept_implies_semantic_history
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (i0 : VertexIndex C p E letter)
    (sigma : MemorylessStrategy (VertexIndex C p E letter))
    (hwin : WinningStrategyAcc
      (buchiGame (FinArena C p E letter)
        (fun i => i ∈ BuchiSolver.Worklist.maskSet (buchiVector C p E letter)))
      sigma i0) :
    HistoryWinningStrategyAcc
      (acgAcceptanceGame C (programACG decodeCoal flipCoal p))
      (GameMemory.strategy (accStep C p E letter sigma) i0
        (accChoose C p E letter sigma))
      (decodeIndex C p E letter i0) := by
  let step := accStep C p E letter sigma
  let choose := accChoose C p E letter sigma
  let I : VertexIndex C p E letter → SemPos C p → Prop :=
    fun i v => decodeIndex C p E letter i = v
  have hlegal : validHistoryStrategy (SemArena C p) (SemArena C p).V_acc
      (GameMemory.strategy step i0 choose) := by
    apply GameMemory.strategy_valid
    intro i v hv
    exact accChoose_legal C p E letter hletter sigma hwin.1 i v hv
  refine ⟨hlegal, ?_⟩
  intro rho hrho
  have hI : ∀ n, I (GameMemory.trace step i0 rho n) (rho n) := by
    apply GameMemory.invariant (SemArena C p) step i0 choose I
      (decodeIndex C p E letter i0)
    · rfl
    · intro i v hi hv
      have hsem : (SemArena C p).V_acc (decodeIndex C p E letter i) := by
        rw [hi]
        exact hv
      have hfin : (FinArena C p E letter).V_acc i :=
        (indexed_owner_correct C p E letter i).2 hsem
      have hchoose : choose i v = decodeIndex C p E letter (sigma i) := by
        simp [choose, accChoose, hi.symm, hfin]
      have hstep : step i v (choose i v) = sigma i := by
        simp [step, accStep, hfin]
      rw [hstep, hchoose]
    · intro i v w hi hv he
      have hrej : (SemArena C p).V_rej (decodeIndex C p E letter i) := by
        rw [hi]
        exact hv
      have he' : (SemArena C p).E (decodeIndex C p E letter i) w := by
        rw [hi]
        exact he
      have hs := accStep_reject C p E letter sigma hrej he'
      change decodeIndex C p E letter (step i v w) = w
      simpa [step, accStep, hi] using hs.2
    · exact hrho.1
    · exact hrho.2
  let pi : GamePlay (VertexIndex C p E letter) :=
    fun n => GameMemory.trace step i0 rho n
  have hpi_valid : validPlay (FinArena C p E letter) pi := by
    intro n
    by_cases ha : (FinArena C p E letter).V_acc (pi n)
    · have hsigma := hwin.1 (pi n) ha
      change (FinArena C p E letter).E (pi n) (pi (n + 1))
      have hnext : pi (n + 1) = sigma (pi n) := by
        change step (pi n) (rho n) (rho (n + 1)) = sigma (pi n)
        simp [step, accStep, ha]
      rw [hnext]
      exact hsigma
    · have hnotSem : ¬ (SemArena C p).V_acc
          (decodeIndex C p E letter (pi n)) := by
        intro hs
        exact ha ((indexed_owner_correct C p E letter (pi n)).2 hs)
      have hrej : (SemArena C p).V_rej
          (decodeIndex C p E letter (pi n)) :=
        arena_rej_of_not_acc (SemArena C p) _ hnotSem
      have heSem : (SemArena C p).E
          (decodeIndex C p E letter (pi n)) (rho (n + 1)) := by
        have he := hrho.2.1 n
        rw [hI n]
        exact he
      have hs := accStep_reject C p E letter sigma hrej heSem
      change (FinArena C p E letter).E (pi n) (pi (n + 1))
      change (FinArena C p E letter).E (pi n)
        (step (pi n) (rho n) (rho (n + 1)))
      exact hs.1
  have hpi_cons : playConsistentAcc (FinArena C p E letter) sigma pi := by
    refine ⟨hpi_valid, ?_⟩
    intro n ha
    change pi (n + 1) = sigma (pi n)
    change step (pi n) (rho n) (rho (n + 1)) = sigma (pi n)
    simp [step, accStep, ha]
  have hpi_zero : pi 0 = i0 := rfl
  have hbuchiFin := hwin.2 pi ⟨hpi_zero, hpi_cons⟩
  intro n
  obtain ⟨m, hnm, hm⟩ := hbuchiFin n
  refine ⟨m, hnm, ?_⟩
  have hsem := (indexed_buchi_semantic_iff C p E letter (pi m)).1 hm
  have him := hI m
  change acgBuchiSet (programACG decodeCoal flipCoal p) (rho m)
  rw [← him]
  exact hsem

/-- The same transported strategy yields semantic positional victory because the
existing semantic ACG arena is finitely branching. -/
theorem finite_accept_implies_semantic
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    (i0 : VertexIndex C p E letter)
    (sigma : MemorylessStrategy (VertexIndex C p E letter))
    (hwin : WinningStrategyAcc
      (buchiGame (FinArena C p E letter)
        (fun i => i ∈ BuchiSolver.Worklist.maskSet (buchiVector C p E letter)))
      sigma i0) :
    WinningRegionAcc (acgAcceptanceGame C (programACG decodeCoal flipCoal p))
      (decodeIndex C p E letter i0) := by
  have hh := finite_accept_implies_semantic_history C p E letter hletter i0 sigma hwin
  exact BuchiProgress.historical_implies_positional
    (SemArena C p) (acgBuchiSet (programACG decodeCoal flipCoal p))
    (acg_arena_finitely_branching C (programACG decodeCoal flipCoal p))
    (decodeIndex C p E letter i0) ⟨_, hh⟩

#print axioms accChoose_legal
#print axioms accStep_reject
#print axioms finite_accept_implies_semantic_history
#print axioms finite_accept_implies_semantic

end ACGFiniteAcceptTransport
