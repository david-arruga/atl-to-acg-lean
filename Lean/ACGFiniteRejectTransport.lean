import ACGFiniteStrategyTransport
import HistoricalGameDisjoint

/-!
Transport ingredients for the finite Reject winning region.

The only place where the finite memory and semantic position are not literally
related by `decodeVertex` is the support/model phase: finite memory stores one
minimal support `H`, while the semantic state may have chosen an arbitrary
satisfying model `L` containing the decoding of `H`.
-/
namespace ACGFiniteRejectTransport

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteStrategyTransport ACGExecutableTransition ACGFiniteStatePruning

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

/-- Memory relation for Reject transport. Usually the semantic position is
exactly the decoding of the finite index. The sole relaxed phase relates an
executable minimal support `H` to an arbitrary semantic model `L` containing
all decoded atoms of `H`. -/
def Related (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) (v : SemPos C p) : Prop :=
  decodeIndex C p E letter i = v ∨
    ∃ (s : S) (H : Finset (ACGFiniteArena.ExecAtom p))
      (L : StrategicAtom (ProgramState p) Agt → Prop),
      vertexAt C p E letter i = Vertex.support (s, H) ∧
      v = .modelPos s L ∧
      ∀ a ∈ H, L (ACGExecutableTransition.Atom.decode decodeCoal a)

/-- A related semantic Accept vertex always carries an Accept-owned finite
index. The relaxed support/model alternative is impossible here because model
positions are Reject-owned. -/
theorem related_accept_implies_finite_accept
    (E : Listing C) (letter : S → P → Bool)
    {i : VertexIndex C p E letter} {v : SemPos C p}
    (hrel : Related C p E letter i v)
    (hacc : (SemArena C p).V_acc v) :
    (FinArena C p E letter).V_acc i := by
  rcases hrel with hexact | hmodel
  · apply (indexed_owner_correct C p E letter i).2
    change (SemArena C p).V_acc (decodeIndex C p E letter i)
    rw [hexact]
    exact hacc
  · obtain ⟨s, H, L, hi, hv, hsub⟩ := hmodel
    subst v
    simp [SemArena, acgArena] at hacc

/-- A related semantic Reject vertex always carries a Reject-owned finite
index. In the relaxed phase the finite vertex is a support, hence Reject-owned. -/
theorem related_reject_implies_finite_reject
    (E : Listing C) (letter : S → P → Bool)
    {i : VertexIndex C p E letter} {v : SemPos C p}
    (hrel : Related C p E letter i v)
    (hrej : (SemArena C p).V_rej v) :
    (FinArena C p E letter).V_rej i := by
  apply arena_rej_of_not_acc (FinArena C p E letter) i
  intro hfinAcc
  have hdecAcc : (SemArena C p).V_acc (decodeIndex C p E letter i) :=
    (indexed_owner_correct C p E letter i).1 hfinAcc
  rcases hrel with hexact | hmodel
  · rw [hexact] at hdecAcc
    exact arena_owners_disjoint (SemArena C p) v ⟨hdecAcc, hrej⟩
  · obtain ⟨s, H, L, hi, hv, hsub⟩ := hmodel
    change (SemArena C p).V_acc
      (decodeVertex C p (vertexAt C p E letter i)) at hdecAcc
    rw [hi] at hdecAcc
    simp [decodeVertex, SemArena, acgArena] at hdecAcc

/-- Büchi membership transfers from a related semantic position to the finite
solver mask. The relaxed support/model phase is non-Büchi on both sides. -/
theorem related_semantic_buchi_implies_finite
    (E : Listing C) (letter : S → P → Bool)
    {i : VertexIndex C p E letter} {v : SemPos C p}
    (hrel : Related C p E letter i v)
    (hb : acgBuchiSet (programACG decodeCoal flipCoal p) v) :
    i ∈ BuchiSolver.Worklist.maskSet (buchiVector C p E letter) := by
  rcases hrel with hexact | hmodel
  · apply (indexed_buchi_semantic_iff C p E letter i).2
    change acgBuchiSet (programACG decodeCoal flipCoal p)
      (decodeIndex C p E letter i)
    rw [hexact]
    exact hb
  · obtain ⟨s, H, L, hi, hv, hsub⟩ := hmodel
    subst v
    simp [acgBuchiSet] at hb

/-- A finite move out of a support `H` remains a legal semantic move from every
larger semantic model `L` containing all decoded atoms of `H`. -/
theorem support_successor_sound_under_model
    (letter : S → P → Bool)
    (s : S) (H : Finset (ACGFiniteArena.ExecAtom p))
    (L : StrategicAtom (ProgramState p) Agt → Prop)
    (hsub : ∀ a ∈ H, L (ACGExecutableTransition.Atom.decode decodeCoal a))
    {w : Vertex C p}
    (hw : w ∈ successors C p letter (Vertex.support (s, H))) :
    acgE C (programACG decodeCoal flipCoal p)
      (.modelPos s L) (decodeVertex C p w) := by
  simp only [successors, Finset.mem_union, Finset.mem_image,
    Finset.mem_singleton] at hw
  rcases hw with ⟨a, ha, rfl⟩ | rfl
  · exact ⟨rfl, hsub a ha⟩
  · trivial

/-- Indexed form used by a finite Reject strategy at the support/model phase. -/
theorem indexed_support_move_sound_under_model
    (E : Listing C) (letter : S → P → Bool)
    {i j : VertexIndex C p E letter}
    (s : S) (H : Finset (ACGFiniteArena.ExecAtom p))
    (L : StrategicAtom (ProgramState p) Agt → Prop)
    (hi : vertexAt C p E letter i = Vertex.support (s, H))
    (hsub : ∀ a ∈ H, L (ACGExecutableTransition.Atom.decode decodeCoal a))
    (hij : (FinArena C p E letter).E i j) :
    acgE C (programACG decodeCoal flipCoal p)
      (.modelPos s L) (decodeIndex C p E letter j) := by
  have hj : vertexAt C p E letter j ∈
      successors C p letter (vertexAt C p E letter i) :=
    (mem_toArena_succ C p E letter i j).1 hij
  rw [hi] at hj
  exact support_successor_sound_under_model C p letter s H L hsub hj

/-- Any semantic Accept move from a related position can be followed by a real
finite edge while preserving the Reject-memory relation. The only non-exact
case created here is `state -> model`, where state pruning chooses a minimal
support contained in the semantic model. -/
theorem related_accept_successor_exists
    (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    {i : VertexIndex C p E letter} {v w : SemPos C p}
    (hrel : Related C p E letter i v)
    (hacc : (SemArena C p).V_acc v)
    (hew : (SemArena C p).E v w) :
    ∃ j : VertexIndex C p E letter,
      (FinArena C p E letter).E i j ∧ Related C p E letter j w := by
  rcases hrel with hexact | hmodel
  · by_cases hs : ∃ q s, vertexAt C p E letter i = Vertex.state (q, s)
    · obtain ⟨q, s, hi⟩ := hs
      have hz : acgE C (programACG decodeCoal flipCoal p) (.statePos q s) w := by
        have hz0 := hew
        rw [← hexact] at hz0
        change acgE C (programACG decodeCoal flipCoal p)
          (decodeVertex C p (vertexAt C p E letter i)) w at hz0
        rw [hi] at hz0
        exact hz0
      rcases acgE_state_inv hz with hmod | hbot
      · obtain ⟨L, rfl, hL⟩ := hmod
        obtain ⟨H, j, hj, hH, hsub⟩ :=
          satisfying_model_has_support_index C p E letter hletter q s L hL
        have hij : (FinArena C p E letter).E i j := by
          change j ∈ (adjacency C p E letter).toArena.succ i
          apply (mem_toArena_succ C p E letter i j).2
          rw [hi, hj]
          simp [successors, hH]
        refine ⟨j, hij, Or.inr ?_⟩
        exact ⟨s, H, L, hj, rfl, hsub⟩
      · subst w
        obtain ⟨j, hj⟩ := exists_index_of_mem C p E letter
          (bot_mem_vertexList C p E letter)
        have hij : (FinArena C p E letter).E i j := by
          change j ∈ (adjacency C p E letter).toArena.succ i
          apply (mem_toArena_succ C p E letter i j).2
          rw [hi, hj]
          simp [successors]
        refine ⟨j, hij, Or.inl ?_⟩
        change decodeVertex C p (vertexAt C p E letter j) = .botPos
        rw [hj]
        rfl
    · have hstate : ∀ q s, vertexAt C p E letter i ≠ Vertex.state (q, s) := by
        intro q s h
        exact hs ⟨q, s, h⟩
      have hz : acgE C (programACG decodeCoal flipCoal p)
          (decodeIndex C p E letter i) w := by
        rw [hexact]
        exact hew
      obtain ⟨j, hij, hdec⟩ :=
        indexed_successor_complete_nonstate C p E letter hstate hz
      exact ⟨j, hij, Or.inl hdec⟩
  · obtain ⟨s, H, L, hi, hv, hsub⟩ := hmodel
    subst v
    simp [SemArena, acgArena] at hacc

#print axioms related_accept_implies_finite_accept
#print axioms related_reject_implies_finite_reject
#print axioms related_semantic_buchi_implies_finite
#print axioms support_successor_sound_under_model
#print axioms indexed_support_move_sound_under_model
#print axioms related_accept_successor_exists

end ACGFiniteRejectTransport
