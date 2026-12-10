import ACGFiniteArena

/-!
Executable list enumeration for the concrete finite ACG × CGS arena.

A mathematical `Fintype` packages a finite set, but turning an unordered
`Finset` into an execution order is not the representation used here. The
solver-facing layer instead receives an explicit complete listing of CGS
states, coalition codes and local coalition-move codes. This keeps the
numbering data executable and exposes, rather than hides, the representation
contract needed by the later `Fin n` indexing step.

The list deliberately enumerates the same closed vertex universe as
`ACGFiniteArena.vertices`, including locally well-typed atoms and move choices
that need not be reachable from a compiled transition. This module still does
NOT construct `BuchiSolver.Worklist.Adjacency n` and does NOT prove whole-game
winning-region equivalence with the reduced/full semantic acceptance game.
-/
namespace ACGFiniteEnumeration

open ATLExecutable ACGMinimalSupports ACGExecutableTransition ACGFiniteMoves
open ACGFiniteArena

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))

abbrev Q := ProgramState p
abbrev ExecAtom := Atom (CoalitionCode Agt) (Q p)

/-- A native ordered list containing exactly the minimal supports. The list is
obtained by filtering the native candidate list, not by converting the output
`Finset` to a list. -/
def minimalSupportList {X : Type} [DecidableEq X] (f : PosBool X) :
    List (Finset X) :=
  (candidateList f).filter fun H => decide (H ∈ minimalSupports f)

theorem mem_minimalSupportList_iff {X : Type} [DecidableEq X]
    (f : PosBool X) (H : Finset X) :
    H ∈ minimalSupportList f ↔ H ∈ minimalSupports f := by
  constructor
  · intro h
    have hd : decide (H ∈ minimalSupports f) = true :=
      (List.mem_filter.mp h).2
    simpa using hd
  · intro h
    apply List.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · exact List.mem_toFinset.mp (Finset.mem_filter.mp h).1
    · simpa using h

/-- Ordered program-state enumeration. `ProgramState p` is definitionally
`Fin p.store.next × Bool`, so no finite-choice principle is needed. -/
def programStateList : List (Q p) :=
  (List.finRange p.store.next).flatMap fun i => [(i, false), (i, true)]

@[simp] theorem mem_programStateList (q : Q p) : q ∈ programStateList p := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [programStateList]

/-- Ordered minimal supports for one concrete program transition. -/
def programSupportList [Fintype Agt] (q : Q p) (letter : P → Bool) :
    List (Finset (ExecAtom p)) :=
  minimalSupportList
    (evaluate (resolveRef p) letter (programSchema flipCoal p q))

@[simp] theorem mem_programSupportList_iff [Fintype Agt]
    (q : Q p) (letter : P → Bool) (H : Finset (ExecAtom p)) :
    H ∈ programSupportList p q letter ↔
      H ∈ programSupports flipCoal p q letter := by
  exact mem_minimalSupportList_iff _ _

/-- Explicit execution-order contract for a finite CGS. Completeness is the
important semantic requirement; no ordering of the mathematical state type is
assumed. -/
structure Listing [Fintype Agt] [DecidableEq Agt] where
  states : List S
  states_nodup : states.Nodup
  states_complete : ∀ s : S, s ∈ states
  coalitions : List (CoalitionCode Agt)
  coalitions_nodup : coalitions.Nodup
  coalitions_complete : ∀ A : CoalitionCode Agt, A ∈ coalitions
  moves : (A : CoalitionCode Agt) → (s : S) → List (CoalitionMoveCode C A s)
  moves_nodup : ∀ A s, (moves A s).Nodup
  moves_complete : ∀ A s (mu : CoalitionMoveCode C A s), mu ∈ moves A s

variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

/-- Every executable atom code. Coalition masks are taken from the explicit
listing, while program states use their canonical native enumeration. -/
def atomCodeList (E : Listing C) : List (ExecAtom p) :=
  (programStateList p).flatMap fun q =>
    .silent q :: E.coalitions.flatMap fun A => [.box q A, .diamond q A]

@[simp] theorem mem_atomCodeList (E : Listing C) (a : ExecAtom p) :
    a ∈ atomCodeList C p E := by
  cases a with
  | silent q =>
      apply List.mem_flatMap.mpr
      refine ⟨q, mem_programStateList p q, ?_⟩
      simp
  | box q A =>
      apply List.mem_flatMap.mpr
      refine ⟨q, mem_programStateList p q, ?_⟩
      simp only [List.mem_cons]
      right
      apply List.mem_flatMap.mpr
      refine ⟨A, E.coalitions_complete A, ?_⟩
      simp
  | diamond q A =>
      apply List.mem_flatMap.mpr
      refine ⟨q, mem_programStateList p q, ?_⟩
      simp only [List.mem_cons]
      right
      apply List.mem_flatMap.mpr
      refine ⟨A, E.coalitions_complete A, ?_⟩
      simp

/-- State vertices. -/
def stateVertexList (E : Listing C) : List (Vertex C p) :=
  E.states.flatMap fun s =>
    (programStateList p).map fun q => .state (q, s)

@[simp] theorem state_mem_stateVertexList (E : Listing C) (q : Q p) (s : S) :
    Vertex.state (q, s) ∈ stateVertexList C p E := by
  unfold stateVertexList
  apply List.mem_flatMap.mpr
  refine ⟨s, E.states_complete s, ?_⟩
  exact List.mem_map.mpr ⟨q, mem_programStateList p q, rfl⟩

/-- Minimal-support vertices for all listed CGS and program states. -/
def supportVertexList (E : Listing C) (letter : S → P → Bool) :
    List (Vertex C p) :=
  E.states.flatMap fun s =>
    (programStateList p).flatMap fun q =>
      (programSupportList p q (letter s)).map fun H => .support (s, H)

@[simp] theorem support_mem_supportVertexList (E : Listing C)
    (letter : S → P → Bool) (q : Q p) (s : S) (H : Finset (ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s)) :
    Vertex.support (s, H) ∈ supportVertexList C p E letter := by
  have hHL : H ∈ programSupportList p q (letter s) :=
    (mem_programSupportList_iff p q (letter s) H).2 hH
  unfold supportVertexList
  apply List.mem_flatMap.mpr
  refine ⟨s, E.states_complete s, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q, mem_programStateList p q, ?_⟩
  exact List.mem_map.mpr ⟨H, hHL, rfl⟩

/-- Atom vertices. -/
def atomVertexList (E : Listing C) : List (Vertex C p) :=
  E.states.flatMap fun s =>
    (atomCodeList C p E).map fun a => .atom (s, a)

@[simp] theorem atom_mem_atomVertexList (E : Listing C) (s : S) (a : ExecAtom p) :
    Vertex.atom (s, a) ∈ atomVertexList C p E := by
  unfold atomVertexList
  apply List.mem_flatMap.mpr
  refine ⟨s, E.states_complete s, ?_⟩
  exact List.mem_map.mpr ⟨a, mem_atomCodeList C p E a, rfl⟩

/-- First-player choices for box atoms. -/
def boxVertexList (E : Listing C) : List (Vertex C p) :=
  E.states.flatMap fun s =>
    (programStateList p).flatMap fun q =>
      E.coalitions.flatMap fun A =>
        (E.moves A s).map fun mu => .boxChoice ⟨s, q, ⟨A, mu⟩⟩

@[simp] theorem box_mem_boxVertexList (E : Listing C) (s : S) (q : Q p)
    (A : CoalitionCode Agt) (mu : CoalitionMoveCode C A s) :
    Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩ ∈ boxVertexList C p E := by
  unfold boxVertexList
  apply List.mem_flatMap.mpr
  refine ⟨s, E.states_complete s, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q, mem_programStateList p q, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨A, E.coalitions_complete A, ?_⟩
  exact List.mem_map.mpr ⟨mu, E.moves_complete A s mu, rfl⟩

/-- First-player choices for diamond atoms use a move of the Boolean complement. -/
def diaVertexList (E : Listing C) : List (Vertex C p) :=
  E.states.flatMap fun s =>
    (programStateList p).flatMap fun q =>
      E.coalitions.flatMap fun A =>
        (E.moves (flipCoal A) s).map fun nu => .diaChoice ⟨s, q, ⟨A, nu⟩⟩

@[simp] theorem dia_mem_diaVertexList (E : Listing C) (s : S) (q : Q p)
    (A : CoalitionCode Agt) (nu : CoalitionMoveCode C (flipCoal A) s) :
    Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩ ∈ diaVertexList C p E := by
  unfold diaVertexList
  apply List.mem_flatMap.mpr
  refine ⟨s, E.states_complete s, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q, mem_programStateList p q, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨A, E.coalitions_complete A, ?_⟩
  exact List.mem_map.mpr ⟨nu, E.moves_complete (flipCoal A) s nu, rfl⟩

/-- Raw concatenation before duplicate elimination. -/
def rawVertexList (E : Listing C) (letter : S → P → Bool) : List (Vertex C p) :=
  stateVertexList C p E ++ supportVertexList C p E letter ++
    atomVertexList C p E ++ boxVertexList C p E ++ diaVertexList C p E ++
    [.top, .bot]

/-- Canonical duplicate-free list used by the future `Fin n` layer. -/
def vertexList (E : Listing C) (letter : S → P → Bool) : List (Vertex C p) :=
  (rawVertexList C p E letter).dedup

theorem raw_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    {v : Vertex C p} (hv : v ∈ rawVertexList C p E letter) :
    v ∈ vertexList C p E letter := by
  exact List.mem_dedup.mpr hv

@[simp] theorem state_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (q : Q p) (s : S) : Vertex.state (q, s) ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList]

@[simp] theorem support_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (q : Q p) (s : S) (H : Finset (ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s)) :
    Vertex.support (s, H) ∈ vertexList C p E letter := by
  have hs : Vertex.support (s, H) ∈ supportVertexList C p E letter :=
    support_mem_supportVertexList C p E letter q s H hH
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList, hs]

@[simp] theorem atom_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (s : S) (a : ExecAtom p) :
    Vertex.atom (s, a) ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList]

@[simp] theorem box_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (s : S) (q : Q p) (A : CoalitionCode Agt) (mu : CoalitionMoveCode C A s) :
    Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩ ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList]

@[simp] theorem dia_mem_vertexList (E : Listing C) (letter : S → P → Bool)
    (s : S) (q : Q p) (A : CoalitionCode Agt)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩ ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList]

@[simp] theorem top_mem_vertexList (E : Listing C) (letter : S → P → Bool) :
    (Vertex.top : Vertex C p) ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList]

@[simp] theorem bot_mem_vertexList (E : Listing C) (letter : S → P → Bool) :
    (Vertex.bot : Vertex C p) ∈ vertexList C p E letter := by
  apply raw_mem_vertexList C p E letter
  simp [rawVertexList]

theorem vertexList_nodup (E : Listing C) (letter : S → P → Bool) :
    (vertexList C p E letter).Nodup := by
  exact List.nodup_dedup _

/-- Every locally generated successor has an executable list index waiting for
it. This is the list-level closure theorem used by the future adjacency rows. -/
theorem successors_mem_vertexList [Fintype S]
    (E : Listing C) (letter : S → P → Bool)
    {v w : Vertex C p} (hw : w ∈ successors C p letter v) :
    w ∈ vertexList C p E letter := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨H, hH, rfl⟩ | rfl
      · exact support_mem_vertexList C p E letter q s H hH
      · exact bot_mem_vertexList C p E letter
  | support sh =>
      rcases sh with ⟨s, H⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨a, ha, rfl⟩ | rfl
      · exact atom_mem_vertexList C p E letter s a
      · exact top_mem_vertexList C p E letter
  | atom sa =>
      rcases sa with ⟨s, a⟩
      cases a with
      | silent q =>
          simp only [successors, Finset.mem_singleton] at hw
          subst w
          exact state_mem_vertexList C p E letter q s
      | box q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨mu, _, rfl⟩ | rfl
          · exact box_mem_vertexList C p E letter s q A mu
          · exact bot_mem_vertexList C p E letter
      | diamond q A =>
          simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
          rcases hw with ⟨nu, _, rfl⟩ | rfl
          · exact dia_mem_vertexList C p E letter s q A nu
          · exact top_mem_vertexList C p E letter
  | boxChoice x =>
      rcases x with ⟨s, q, A, mu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, _, rfl⟩ | rfl
      · exact state_mem_vertexList C p E letter q t
      · exact top_mem_vertexList C p E letter
  | diaChoice x =>
      rcases x with ⟨s, q, A, nu⟩
      simp only [successors, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ⟨t, _, rfl⟩ | rfl
      · exact state_mem_vertexList C p E letter q t
      · exact bot_mem_vertexList C p E letter
  | top =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      exact top_mem_vertexList C p E letter
  | bot =>
      simp only [successors, Finset.mem_singleton] at hw
      subst w
      exact bot_mem_vertexList C p E letter

#print axioms mem_minimalSupportList_iff
#print axioms mem_programStateList
#print axioms mem_programSupportList_iff
#print axioms mem_atomCodeList
#print axioms vertexList_nodup
#print axioms successors_mem_vertexList

end ACGFiniteEnumeration
