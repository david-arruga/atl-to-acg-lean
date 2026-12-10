import ACGFiniteMoves

/-!
Finite executable vertices and local successor enumeration for the compiled
ACG × finite CGS acceptance arena.

The semantic game contains arbitrary Prop-valued model vertices. Those cannot
be enumerated. Executable model vertices therefore store one of the exact
minimal finite supports produced by `programSupports`.

This module constructs a concrete finite universe for one Boolean-labelled CGS,
proves that executable successors stay inside it, and proves local soundness of
every executable edge under decoding into the existing semantic `acgE`.
It deliberately does NOT yet claim global winning-region equivalence between
the restricted finite arena and the full semantic arena.
-/
namespace ACGFiniteArena

open ATLExecutable ACGExecutableTransition ACGFiniteMoves

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))

abbrev Q := ProgramState p
abbrev ExecAtom := Atom (CoalitionCode Agt) (Q p)

instance execAtomFintype [Fintype Agt] [DecidableEq Agt] : Fintype (ExecAtom p) where
  elems :=
    (Finset.univ.image Atom.silent) ∪
      (Finset.univ.product Finset.univ).image (fun x => Atom.box x.1 x.2) ∪
      (Finset.univ.product Finset.univ).image (fun x => Atom.diamond x.1 x.2)
  complete := by
    intro a
    cases a <;> simp

abbrev BoxChoiceCode :=
  Σ s : S, Q p × (Σ A : CoalitionCode Agt, CoalitionMoveCode C A s)

abbrev DiaChoiceCode :=
  Σ s : S, Q p × (Σ A : CoalitionCode Agt, CoalitionMoveCode C (flipCoal A) s)

instance boxChoiceCodeDecidableEq [Fintype Agt] [DecidableEq Agt] [DecidableEq S] :
    DecidableEq (BoxChoiceCode C p) := by
  intro x y
  rcases x with ⟨s, q, A, mu⟩
  rcases y with ⟨t, r, B, nu⟩
  by_cases hs : s = t
  · subst t
    by_cases hq : q = r
    · subst r
      by_cases hA : A = B
      · subst B
        by_cases hm : mu = nu
        · subst nu
          exact isTrue rfl
        · exact isFalse (by intro h; cases h; exact hm rfl)
      · exact isFalse (by intro h; cases h; exact hA rfl)
    · exact isFalse (by intro h; cases h; exact hq rfl)
  · exact isFalse (by intro h; cases h; exact hs rfl)

instance diaChoiceCodeDecidableEq [Fintype Agt] [DecidableEq Agt] [DecidableEq S] :
    DecidableEq (DiaChoiceCode C p) := by
  intro x y
  rcases x with ⟨s, q, A, mu⟩
  rcases y with ⟨t, r, B, nu⟩
  by_cases hs : s = t
  · subst t
    by_cases hq : q = r
    · subst r
      by_cases hA : A = B
      · subst B
        by_cases hm : mu = nu
        · subst nu
          exact isTrue rfl
        · exact isFalse (by intro h; cases h; exact hm rfl)
      · exact isFalse (by intro h; cases h; exact hA rfl)
    · exact isFalse (by intro h; cases h; exact hq rfl)
  · exact isFalse (by intro h; cases h; exact hs rfl)

inductive Vertex (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
  | state : Q p × S → Vertex C p
  | support : S × Finset (ExecAtom p) → Vertex C p
  | atom : S × ExecAtom p → Vertex C p
  | boxChoice : BoxChoiceCode C p → Vertex C p
  | diaChoice : DiaChoiceCode C p → Vertex C p
  | top
  | bot

/-- Executable equality by exhaustive constructor analysis. No classical
propositional equality oracle is used for the vertex type. -/
instance vertexDecidableEq [Fintype Agt] [DecidableEq Agt] [DecidableEq S] :
    DecidableEq (Vertex C p) := by
  intro x y
  cases x <;> cases y <;>
    first
    | exact isTrue rfl
    | (rename_i a b
       exact match decEq a b with
       | isTrue h => isTrue (by cases h; rfl)
       | isFalse h => isFalse (by intro hv; cases hv; exact h rfl))
    | exact isFalse (by intro h; cases h)

def supportPred (H : Finset (ExecAtom p)) : StrategicAtom (Q p) Agt → Prop :=
  fun a => ∃ x ∈ H, Atom.decode decodeCoal x = a

def decodeVertex : Vertex C p → ACGGamePos C (Q p)
  | .state qs => .statePos qs.1 qs.2
  | .support sh => .modelPos sh.1 (supportPred p sh.2)
  | .atom sa => .atomPos sa.1 (Atom.decode decodeCoal sa.2)
  | .boxChoice v =>
      .boxChoice v.1 v.2.1 (decodeCoal v.2.2.1)
        (decodeCoalition C v.2.2.1 v.1 v.2.2.2)
  | .diaChoice v =>
      .diaChoice v.1 v.2.1 (decodeCoal v.2.2.1)
        (decodeComplement C v.2.2.1 v.1 v.2.2.2)
  | .top => .topPos
  | .bot => .botPos

def ownerAcc : Vertex C p → Bool
  | .state _ => true
  | .support _ => false
  | .atom (_, .silent _) => false
  | .atom (_, .box _ _) => true
  | .atom (_, .diamond _ _) => false
  | .boxChoice _ => false
  | .diaChoice _ => true
  | .top => true
  | .bot => false

def buchiBit : Vertex C p → Bool
  | .state qs => programAccepting p qs.1
  | .top => true
  | _ => false

def successors [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]
    (letter : S → P → Bool) : Vertex C p → Finset (Vertex C p)
  | .state qs =>
      (programSupports flipCoal p qs.1 (letter qs.2)).image
          (fun H => Vertex.support (qs.2, H)) ∪ {Vertex.bot}
  | .support sh =>
      sh.2.image (fun a => Vertex.atom (sh.1, a)) ∪ {Vertex.top}
  | .atom (s, .silent q) => {Vertex.state (q, s)}
  | .atom (s, .box q A) =>
      (coalitionMoves C A s).image
          (fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ∪ {Vertex.bot}
  | .atom (s, .diamond q A) =>
      (coalitionMoves C (flipCoal A) s).image
          (fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ∪ {Vertex.top}
  | .boxChoice v =>
      (responseStates C v.2.2.1 v.1 v.2.2.2).image
          (fun t => Vertex.state (v.2.1, t)) ∪ {Vertex.top}
  | .diaChoice v =>
      (diamondResponseStates C v.2.2.1 v.1 v.2.2.2).image
          (fun t => Vertex.state (v.2.1, t)) ∪ {Vertex.bot}
  | .top => {Vertex.top}
  | .bot => {Vertex.bot}

def stateVertices [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S] :
    Finset (Vertex C p) :=
  ((Finset.univ : Finset (Q p)).product (Finset.univ : Finset S)).image Vertex.state

def supportVertices [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]
    (letter : S → P → Bool) : Finset (Vertex C p) :=
  (Finset.univ : Finset S).biUnion fun s =>
    (Finset.univ : Finset (Q p)).biUnion fun q =>
      (programSupports flipCoal p q (letter s)).image
        (fun H => Vertex.support (s, H))

def atomVertices [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S] :
    Finset (Vertex C p) :=
  ((Finset.univ : Finset S).product (Finset.univ : Finset (ExecAtom p))).image Vertex.atom

def boxVertices [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S] :
    Finset (Vertex C p) :=
  (Finset.univ : Finset S).biUnion fun s =>
    (Finset.univ : Finset (Q p)).biUnion fun q =>
      (Finset.univ : Finset (CoalitionCode Agt)).biUnion fun A =>
        (coalitionMoves C A s).image
          (fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩)

def diaVertices [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S] :
    Finset (Vertex C p) :=
  (Finset.univ : Finset S).biUnion fun s =>
    (Finset.univ : Finset (Q p)).biUnion fun q =>
      (Finset.univ : Finset (CoalitionCode Agt)).biUnion fun A =>
        (coalitionMoves C (flipCoal A) s).image
          (fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩)

def vertices [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]
    (letter : S → P → Bool) : Finset (Vertex C p) :=
  stateVertices C p ∪ supportVertices C p letter ∪ atomVertices C p ∪
    boxVertices C p ∪ diaVertices C p ∪ {Vertex.top, Vertex.bot}

@[simp] theorem state_mem_vertices [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool) (q : Q p) (s : S) :
    Vertex.state (q, s) ∈ vertices C p letter := by
  simp [vertices, stateVertices]

@[simp] theorem support_mem_vertices [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool) (q : Q p) (s : S)
    (H : Finset (ExecAtom p)) (hH : H ∈ programSupports flipCoal p q (letter s)) :
    Vertex.support (s, H) ∈ vertices C p letter := by
  have hs : Vertex.support (s, H) ∈ supportVertices C p letter := by
    apply Finset.mem_biUnion.mpr
    refine ⟨s, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨q, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨H, hH, rfl⟩
  simp [vertices, hs]

@[simp] theorem atom_mem_vertices [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool) (s : S) (a : ExecAtom p) :
    Vertex.atom (s, a) ∈ vertices C p letter := by
  simp [vertices, atomVertices]

@[simp] theorem box_mem_vertices [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool) (s : S) (q : Q p)
    (A : CoalitionCode Agt) (mu : CoalitionMoveCode C A s) :
    Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩ ∈ vertices C p letter := by
  have hb : Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩ ∈ boxVertices C p := by
    apply Finset.mem_biUnion.mpr
    refine ⟨s, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨q, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨A, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨mu, mem_coalitionMoves C A s mu, rfl⟩
  simp [vertices, hb]

@[simp] theorem dia_mem_vertices [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool) (s : S) (q : Q p)
    (A : CoalitionCode Agt) (nu : CoalitionMoveCode C (flipCoal A) s) :
    Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩ ∈ vertices C p letter := by
  have hd : Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩ ∈ diaVertices C p := by
    apply Finset.mem_biUnion.mpr
    refine ⟨s, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨q, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨A, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨nu, mem_coalitionMoves C (flipCoal A) s nu, rfl⟩
  simp [vertices, hd]

@[simp] theorem top_mem_vertices [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool) :
    (Vertex.top : Vertex C p) ∈ vertices C p letter := by
  simp [vertices]

@[simp] theorem bot_mem_vertices [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool) :
    (Vertex.bot : Vertex C p) ∈ vertices C p letter := by
  simp [vertices]

theorem successors_closed [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool)
    {v w : Vertex C p} (hw : w ∈ successors C p letter v) :
    w ∈ vertices C p letter := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨H, hH, rfl⟩ | rfl
      · exact support_mem_vertices C p letter q s H hH
      · exact bot_mem_vertices C p letter
  | support sh =>
      rcases sh with ⟨s, H⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨a, ha, rfl⟩ | rfl
      · exact atom_mem_vertices C p letter s a
      · exact top_mem_vertices C p letter
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q =>
          simp only [successors, Finset.mem_singleton] at hw
          subst w
          exact state_mem_vertices C p letter q s
      | box q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨mu, _, rfl⟩ | rfl
          · exact box_mem_vertices C p letter s q A mu
          · exact bot_mem_vertices C p letter
      | diamond q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨nu, _, rfl⟩ | rfl
          · exact dia_mem_vertices C p letter s q A nu
          · exact top_mem_vertices C p letter
  | boxChoice x =>
      rcases x with ⟨s, q, A, mu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, _, rfl⟩ | rfl
      · exact state_mem_vertices C p letter q t
      · exact top_mem_vertices C p letter
  | diaChoice x =>
      rcases x with ⟨s, q, A, nu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, _, rfl⟩ | rfl
      · exact state_mem_vertices C p letter q t
      · exact bot_mem_vertices C p letter
  | top =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      exact top_mem_vertices C p letter
  | bot =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      exact bot_mem_vertices C p letter

theorem successors_nonempty [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool) (v : Vertex C p) :
    ∃ w, w ∈ successors C p letter v := by
  cases v with
  | state qs => exact ⟨.bot, by simp [successors]⟩
  | support sh => exact ⟨.top, by simp [successors]⟩
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q => exact ⟨.state (q, s), by simp [successors]⟩
      | box q A => exact ⟨.bot, by simp [successors]⟩
      | diamond q A => exact ⟨.top, by simp [successors]⟩
  | boxChoice v => exact ⟨.top, by simp [successors]⟩
  | diaChoice v => exact ⟨.bot, by simp [successors]⟩
  | top => exact ⟨.top, by simp [successors]⟩
  | bot => exact ⟨.bot, by simp [successors]⟩

theorem ownerAcc_correct (v : Vertex C p) :
    ownerAcc C p v = true ↔
      (acgArena C (programACG decodeCoal flipCoal p)).V_acc (decodeVertex C p v) := by
  cases v with
  | state qs => simp [ownerAcc, decodeVertex, acgArena]
  | support sh => simp [ownerAcc, decodeVertex, acgArena]
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a <;> simp [ownerAcc, decodeVertex, acgArena, Atom.decode]
  | boxChoice v => simp [ownerAcc, decodeVertex, acgArena]
  | diaChoice v => simp [ownerAcc, decodeVertex, acgArena]
  | top => simp [ownerAcc, decodeVertex, acgArena]
  | bot => simp [ownerAcc, decodeVertex, acgArena]

theorem buchiBit_correct (v : Vertex C p) :
    buchiBit C p v = true ↔
      acgBuchiSet (programACG decodeCoal flipCoal p) (decodeVertex C p v) := by
  cases v <;> simp [buchiBit, decodeVertex, acgBuchiSet, programACG]

theorem successor_sound [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S]
    (letter : S → P → Bool)
    (hletter : ∀ s a, letter s a = true ↔ C.labeling s a)
    {v w : Vertex C p} (hw : w ∈ successors C p letter v) :
    acgE C (programACG decodeCoal flipCoal p) (decodeVertex C p v) (decodeVertex C p w) := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨H, hH, rfl⟩ | rfl
      · change s = s ∧ evalPosBool (supportPred p H)
          ((programACG decodeCoal flipCoal p).delta q (C.labeling s))
        refine ⟨rfl, ?_⟩
        have hEval : evalPosBool (supportPred p H)
            ((programACG decodeCoal flipCoal p).delta q
              (fun a => letter s a = true)) := by
          apply (programSupports_coverage decodeCoal flipCoal p q (letter s)
            (supportPred p H)).2
          exact ⟨H, hH, fun a ha => ⟨a, ha, rfl⟩⟩
        have hsigma : (fun a => letter s a = true) = C.labeling s := by
          funext a
          exact propext (hletter s a)
        simpa only [hsigma] using hEval
      · trivial
  | support sh =>
      rcases sh with ⟨s, H⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨a, ha, rfl⟩ | rfl
      · exact ⟨rfl, a, ha, rfl⟩
      · trivial
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q =>
          simp only [successors, Finset.mem_singleton] at hw
          subst w
          exact ⟨rfl, rfl⟩
      | box q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨mu, _, rfl⟩ | rfl
          · exact ⟨rfl, rfl, rfl⟩
          · trivial
      | diamond q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨nu, _, rfl⟩ | rfl
          · exact ⟨rfl, rfl, rfl⟩
          · trivial
  | boxChoice x =>
      rcases x with ⟨s, q, A, mu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, ht, rfl⟩ | rfl
      · apply (acg_box_response_iff C (programACG decodeCoal flipCoal p)
          q s t (decodeCoal A) (decodeCoalition C A s mu)).2
        exact (mem_responseStates_iff C A s t mu).1 ht
      · trivial
  | diaChoice x =>
      rcases x with ⟨s, q, A, nu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, ht, rfl⟩ | rfl
      · apply (acg_diamond_response_iff C (programACG decodeCoal flipCoal p)
          q s t (decodeCoal A) (decodeComplement C A s nu)).2
        exact (mem_diamondResponseStates_iff C A s t nu).1 ht
      · trivial
  | top =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      trivial
  | bot =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      trivial

theorem silent_successors [Fintype Agt] [DecidableEq Agt]
    [Fintype S] [DecidableEq S] (letter : S → P → Bool)
    (s : S) (q : Q p) :
    successors C p letter (.atom (s, .silent q)) = {.state (q, s)} := by
  rfl

#print axioms successors_closed
#print axioms successors_nonempty
#print axioms ownerAcc_correct
#print axioms buchiBit_correct
#print axioms successor_sound
#print axioms silent_successors

end ACGFiniteArena