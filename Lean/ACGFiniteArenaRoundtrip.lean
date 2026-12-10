import ACGFiniteAdjacency

/-!
Local round-trip completeness for the executable ACG × CGS arena.

`ACGFiniteArena.successor_sound` already proves that every executable edge
decodes to a semantic `acgE` edge. The theorem below proves the converse at
every executable phase except `state`: once a concrete support has been chosen,
all semantic continuations are represented by executable successors.

The excluded state phase is intentional. The full semantic game permits an
arbitrary Prop-valued satisfying model there, whereas the executable arena
keeps only exact minimal finite supports. Showing that this restriction
preserves winning strategies is the next global obligation; it is not assumed
here.
-/
namespace ACGFiniteArenaRoundtrip

open ATLExecutable ACGExecutableTransition ACGFiniteMoves
open ACGFiniteArena

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Every semantic continuation of a decoded executable vertex is represented
by an executable successor, except at the state/model-selection phase. -/
theorem successor_complete_nonstate
    (letter : S → P → Bool) {v : Vertex C p}
    (hstate : ∀ q s, v ≠ Vertex.state (q, s))
    {z : ACGGamePos C (ProgramState p)}
    (hz : acgE C (programACG decodeCoal flipCoal p) (decodeVertex C p v) z) :
    ∃ w, w ∈ successors C p letter v ∧ decodeVertex C p w = z := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      exact False.elim (hstate q s rfl)
  | support sh =>
      rcases sh with ⟨s, H⟩
      cases z with
      | atomPos t a =>
          change s = t ∧ supportPred p H a at hz
          rcases hz with ⟨rfl, x, hx, hdecode⟩
          refine ⟨Vertex.atom (s, x), ?_, ?_⟩
          · simp [successors, hx]
          · simp [decodeVertex, hdecode]
      | topPos =>
          exact ⟨Vertex.top, by simp [successors], rfl⟩
      | statePos _ _ => simp [decodeVertex, acgE] at hz
      | modelPos _ _ => simp [decodeVertex, acgE] at hz
      | boxChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | diaChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | botPos => simp [decodeVertex, acgE] at hz
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q =>
          let s0 := s
          let q0 := q
          cases z with
          | statePos r t =>
              have hs : acgE C (programACG decodeCoal flipCoal p)
                  (.atomPos s0 (.silent q0)) (.statePos r t) := by
                simpa [s0, q0, decodeVertex, Atom.decode] using hz
              rcases (acg_silent_step_iff C
                (programACG decodeCoal flipCoal p) q0 r s0 t).1 hs with ⟨rfl, rfl⟩
              refine ⟨Vertex.state (q0, s0), ?_, ?_⟩
              · simp [successors, s0, q0]
              · simp [decodeVertex, s0, q0]
          | modelPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | atomPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | boxChoice _ _ _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | diaChoice _ _ _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | topPos => simp [decodeVertex, Atom.decode, acgE] at hz
          | botPos => simp [decodeVertex, Atom.decode, acgE] at hz
      | box q A =>
          cases z with
          | boxChoice t r B mu =>
              change s = t ∧ q = r ∧ decodeCoal A = B at hz
              rcases hz with ⟨rfl, rfl, hB⟩
              subst B
              let code : CoalitionMoveCode C A s := encodeCoalition C A s mu
              refine ⟨Vertex.boxChoice ⟨s, q, ⟨A, code⟩⟩, ?_, ?_⟩
              · simp [successors, code]
              · simp [decodeVertex, code]
          | botPos =>
              exact ⟨Vertex.bot, by simp [successors], rfl⟩
          | statePos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | modelPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | atomPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | diaChoice _ _ _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | topPos => simp [decodeVertex, Atom.decode, acgE] at hz
      | diamond q A =>
          cases z with
          | diaChoice t r B nu =>
              change s = t ∧ q = r ∧ decodeCoal A = B at hz
              rcases hz with ⟨rfl, rfl, hB⟩
              subst B
              let code : CoalitionMoveCode C (flipCoal A) s :=
                encodeComplement C A s nu
              refine ⟨Vertex.diaChoice ⟨s, q, ⟨A, code⟩⟩, ?_, ?_⟩
              · simp [successors, code]
              · change ACGGamePos.diaChoice s q (decodeCoal A)
                    (decodeComplement C A s code) =
                  ACGGamePos.diaChoice s q (decodeCoal A) nu
                rw [show decodeComplement C A s code = nu by
                  simpa only [code] using decode_encode_complement C A s nu]
          | topPos =>
              exact ⟨Vertex.top, by simp [successors], rfl⟩
          | statePos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | modelPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | atomPos _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | boxChoice _ _ _ _ => simp [decodeVertex, Atom.decode, acgE] at hz
          | botPos => simp [decodeVertex, Atom.decode, acgE] at hz
  | boxChoice x =>
      rcases x with ⟨s, q, A, mu⟩
      let q0 := q
      cases z with
      | statePos r t =>
          change r = q0 ∧ ∃ nu : CoalitionMove C (complement (decodeCoal A)) s,
            t = C.tau s (combineMoves C (decodeCoal A) s
              (decodeCoalition C A s mu) nu) at hz
          rcases hz with ⟨rfl, hresp⟩
          have hm : moveOutcome C (decodeCoal A) s
              (decodeCoalition C A s mu) t :=
            (acg_box_response_iff C (programACG decodeCoal flipCoal p)
              q0 s t (decodeCoal A) (decodeCoalition C A s mu)).1
              ⟨rfl, hresp⟩
          have ht : t ∈ responseStates C A s mu :=
            (mem_responseStates_iff C A s t mu).2 hm
          refine ⟨Vertex.state (q0, t), ?_, ?_⟩
          · simp [successors, ht, q0]
          · simp [decodeVertex, q0]
      | topPos =>
          exact ⟨Vertex.top, by simp [successors], rfl⟩
      | modelPos _ _ => simp [decodeVertex, acgE] at hz
      | atomPos _ _ => simp [decodeVertex, acgE] at hz
      | boxChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | diaChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | botPos => simp [decodeVertex, acgE] at hz
  | diaChoice x =>
      rcases x with ⟨s, q, A, nu⟩
      let q0 := q
      cases z with
      | statePos r t =>
          change r = q0 ∧ ∃ mu : CoalitionMove C (decodeCoal A) s,
            t = C.tau s (combineMoves C (decodeCoal A) s mu
              (decodeComplement C A s nu)) at hz
          rcases hz with ⟨rfl, hresp⟩
          have hm : moveOutcome C (fun a => ¬ decodeCoal A a) s
              (decodeComplement C A s nu) t :=
            (acg_diamond_response_iff C (programACG decodeCoal flipCoal p)
              q0 s t (decodeCoal A) (decodeComplement C A s nu)).1
              ⟨rfl, hresp⟩
          have ht : t ∈ diamondResponseStates C A s nu :=
            (mem_diamondResponseStates_iff C A s t nu).2 hm
          refine ⟨Vertex.state (q0, t), ?_, ?_⟩
          · simp [successors, ht, q0]
          · simp [decodeVertex, q0]
      | botPos =>
          exact ⟨Vertex.bot, by simp [successors], rfl⟩
      | modelPos _ _ => simp [decodeVertex, acgE] at hz
      | atomPos _ _ => simp [decodeVertex, acgE] at hz
      | boxChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | diaChoice _ _ _ _ => simp [decodeVertex, acgE] at hz
      | topPos => simp [decodeVertex, acgE] at hz
  | top =>
      have hz' := (acgE_top_iff C (programACG decodeCoal flipCoal p) z).1 hz
      subst z
      exact ⟨Vertex.top, by simp [successors], rfl⟩
  | bot =>
      have hz' := (acgE_bot_iff C (programACG decodeCoal flipCoal p) z).1 hz
      subst z
      exact ⟨Vertex.bot, by simp [successors], rfl⟩

#print axioms successor_complete_nonstate

end ACGFiniteArenaRoundtrip
