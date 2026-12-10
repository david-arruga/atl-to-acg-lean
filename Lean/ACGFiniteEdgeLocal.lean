import ACGFiniteAdjacency
import ACGFiniteMoveVolume

/-!
Local edge-count bridges for the solver-facing finite arena.

This file does not yet sum all adjacency rows.  It connects one indexed solver
row to the structural successor Finset and bounds the response-state Finsets by
the corresponding encoded move spaces.  These are the local ingredients needed
for the global edge-volume proof.
-/
namespace ACGFiniteEdgeLocal

open ATLExecutable ACGFiniteMoves ACGFiniteArena ACGFiniteEnumeration
open ACGExecutableTransition ACGFiniteAdjacency ACGFiniteMoveVolume

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Structural outgoing degree before indexing. -/
def outDegree (letter : S → P → Bool) (v : Vertex C p) : Nat :=
  (successors C p letter v).card

/-- Because `vertexList` is duplicate-free, decoding solver indices is
injective. -/
theorem vertexAt_injective (E : Listing C) (letter : S → P → Bool) :
    Function.Injective (vertexAt C p E letter) := by
  intro i j hij
  change (vertexList C p E letter).get i =
    (vertexList C p E letter).get j at hij
  exact (List.Nodup.get_inj_iff (vertexList_nodup C p E letter)).mp hij

/-- Every concrete indexed successor row injects into the corresponding
structural successor Finset.  Surjectivity is not needed for the complexity
upper bound. -/
theorem succRow_length_le_outDegree
    (E : Listing C) (letter : S → P → Bool)
    (i : VertexIndex C p E letter) :
    (succRow C p E letter i).length ≤
      outDegree C p letter (vertexAt C p E letter i) := by
  let r : Finset (VertexIndex C p E letter) :=
    (succRow C p E letter i).toFinset
  let t : Finset (Vertex C p) :=
    successors C p letter (vertexAt C p E letter i)
  have hmaps : Set.MapsTo (vertexAt C p E letter) (r : Set _) (t : Set _) := by
    intro j hj
    have hjlist : j ∈ succRow C p E letter i := by
      exact List.mem_toFinset.mp hj
    exact (mem_succRow C p E letter i j).1 hjlist
  have hinj : (r : Set _).InjOn (vertexAt C p E letter) :=
    (vertexAt_injective C p E letter).injOn
  have hcard : r.card ≤ t.card :=
    Finset.card_le_card_of_injOn (vertexAt C p E letter) hmaps hinj
  calc
    (succRow C p E letter i).length = r.card := by
      exact (List.toFinset_card_of_nodup
        (succRow_nodup C p E letter i)).symm
    _ ≤ t.card := hcard
    _ = outDegree C p letter (vertexAt C p E letter i) := rfl

/-- A fixed coalition move has no more distinct response states than encoded
complement moves.  Different responses may collapse to the same CGS state. -/
theorem responseStates_card_le
    (A : CoalitionCode Agt) (s : S) (mu : CoalitionMoveCode C A s) :
    (responseStates C A s mu).card ≤ coalitionMoveCount C (flipCoal A) s := by
  calc
    (responseStates C A s mu).card
        ≤ (coalitionMoves C (flipCoal A) s).card := Finset.card_image_le
    _ = Fintype.card (CoalitionMoveCode C (flipCoal A) s) := by
      simp [coalitionMoves]
    _ = coalitionMoveCount C (flipCoal A) s := rfl

/-- Diamond responses satisfy the symmetric bound by coalition moves. -/
theorem diamondResponseStates_card_le
    (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    (diamondResponseStates C A s nu).card ≤ coalitionMoveCount C A s := by
  calc
    (diamondResponseStates C A s nu).card
        ≤ (coalitionMoves C A s).card := Finset.card_image_le
    _ = Fintype.card (CoalitionMoveCode C A s) := by
      simp [coalitionMoves]
    _ = coalitionMoveCount C A s := rfl

/-- State positions have at most two minimal supports plus the explicit
surrender edge to `.bot`. -/
theorem outDegree_state_le_three
    (letter : S → P → Bool) (q : ProgramState p) (s : S) :
    outDegree C p letter (.state (q, s)) ≤ 3 := by
  change
    ((programSupports flipCoal p q (letter s)).image
        (fun H => Vertex.support (s, H)) ∪ {Vertex.bot}).card ≤ 3
  calc
    _ ≤ ((programSupports flipCoal p q (letter s)).image
          (fun H => Vertex.support (s, H))).card + ({Vertex.bot} : Finset (Vertex C p)).card :=
      Finset.card_union_le _ _
    _ ≤ (programSupports flipCoal p q (letter s)).card + 1 := by
      exact Nat.add_le_add Finset.card_image_le (by simp)
    _ ≤ 3 := by
      have h := (programSupports_bounds flipCoal p q (letter s)).1
      omega

/-- A support position exposes at most one edge per support atom plus the
explicit `.top` edge. -/
theorem outDegree_support_le
    (letter : S → P → Bool) (s : S) (H : Finset (ACGFiniteArena.ExecAtom p)) :
    outDegree C p letter (.support (s, H)) ≤ H.card + 1 := by
  change
    (H.image (fun a => Vertex.atom (s, a)) ∪ {Vertex.top}).card ≤ H.card + 1
  calc
    _ ≤ (H.image (fun a => Vertex.atom (s, a))).card +
        ({Vertex.top} : Finset (Vertex C p)).card := Finset.card_union_le _ _
    _ ≤ H.card + 1 := by
      exact Nat.add_le_add Finset.card_image_le (by simp)

/-- A support that actually comes from the compiled transition has degree at
most three because emitted minimal supports have cardinality at most two. -/
theorem outDegree_compiled_support_le_three
    (letter : S → P → Bool) (q : ProgramState p) (s : S)
    (H : Finset (ACGFiniteArena.ExecAtom p))
    (hH : H ∈ programSupports flipCoal p q (letter s)) :
    outDegree C p letter (.support (s, H)) ≤ 3 := by
  have hd := outDegree_support_le C p letter s H
  have hh := (programSupports_bounds flipCoal p q (letter s)).2 H hH
  omega

@[simp] theorem outDegree_silent
    (letter : S → P → Bool) (s : S) (q : ProgramState p) :
    outDegree C p letter (.atom (s, .silent q)) = 1 := by
  simp [outDegree, successors]

/-- A box atom branches over coalition moves plus the explicit surrender edge. -/
theorem outDegree_box_le
    (letter : S → P → Bool) (s : S) (q : ProgramState p)
    (A : CoalitionCode Agt) :
    outDegree C p letter (.atom (s, .box q A)) ≤
      coalitionMoveCount C A s + 1 := by
  change
    ((coalitionMoves C A s).image
        (fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ∪ {Vertex.bot}).card ≤
      coalitionMoveCount C A s + 1
  calc
    _ ≤ ((coalitionMoves C A s).image
          (fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩)).card +
        ({Vertex.bot} : Finset (Vertex C p)).card := Finset.card_union_le _ _
    _ ≤ (coalitionMoves C A s).card + 1 := by
      exact Nat.add_le_add Finset.card_image_le (by simp)
    _ = coalitionMoveCount C A s + 1 := by
      simp [coalitionMoves, coalitionMoveCount]

/-- A diamond atom branches over complement moves plus the explicit top edge. -/
theorem outDegree_diamond_le
    (letter : S → P → Bool) (s : S) (q : ProgramState p)
    (A : CoalitionCode Agt) :
    outDegree C p letter (.atom (s, .diamond q A)) ≤
      coalitionMoveCount C (flipCoal A) s + 1 := by
  change
    ((coalitionMoves C (flipCoal A) s).image
        (fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ∪ {Vertex.top}).card ≤
      coalitionMoveCount C (flipCoal A) s + 1
  calc
    _ ≤ ((coalitionMoves C (flipCoal A) s).image
          (fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩)).card +
        ({Vertex.top} : Finset (Vertex C p)).card := Finset.card_union_le _ _
    _ ≤ (coalitionMoves C (flipCoal A) s).card + 1 := by
      exact Nat.add_le_add Finset.card_image_le (by simp)
    _ = coalitionMoveCount C (flipCoal A) s + 1 := by
      simp [coalitionMoves, coalitionMoveCount]

/-- A box-choice response row is bounded by complement move codes plus the
explicit top edge. -/
theorem outDegree_boxChoice_le
    (letter : S → P → Bool) (s : S) (q : ProgramState p)
    (A : CoalitionCode Agt) (mu : CoalitionMoveCode C A s) :
    outDegree C p letter (.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ≤
      coalitionMoveCount C (flipCoal A) s + 1 := by
  change
    ((responseStates C A s mu).image
        (fun t => Vertex.state (q, t)) ∪ {Vertex.top}).card ≤
      coalitionMoveCount C (flipCoal A) s + 1
  calc
    _ ≤ ((responseStates C A s mu).image
          (fun t => Vertex.state (q, t))).card +
        ({Vertex.top} : Finset (Vertex C p)).card := Finset.card_union_le _ _
    _ ≤ (responseStates C A s mu).card + 1 := by
      exact Nat.add_le_add Finset.card_image_le (by simp)
    _ ≤ coalitionMoveCount C (flipCoal A) s + 1 := by
      exact Nat.add_le_add_right (responseStates_card_le C A s mu) 1

/-- Diamond-choice response rows are bounded symmetrically. -/
theorem outDegree_diaChoice_le
    (letter : S → P → Bool) (s : S) (q : ProgramState p)
    (A : CoalitionCode Agt)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    outDegree C p letter (.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ≤
      coalitionMoveCount C A s + 1 := by
  change
    ((diamondResponseStates C A s nu).image
        (fun t => Vertex.state (q, t)) ∪ {Vertex.bot}).card ≤
      coalitionMoveCount C A s + 1
  calc
    _ ≤ ((diamondResponseStates C A s nu).image
          (fun t => Vertex.state (q, t))).card +
        ({Vertex.bot} : Finset (Vertex C p)).card := Finset.card_union_le _ _
    _ ≤ (diamondResponseStates C A s nu).card + 1 := by
      exact Nat.add_le_add Finset.card_image_le (by simp)
    _ ≤ coalitionMoveCount C A s + 1 := by
      exact Nat.add_le_add_right (diamondResponseStates_card_le C A s nu) 1

/-- Uniform local bound for any executable atom at CGS state `s`.
Silent atoms have degree one; strategic atoms are bounded by the relevant
partial-move count, itself at most the full joint-move count `d_s`. -/
theorem outDegree_atom_le_joint_succ
    (letter : S → P → Bool) (s : S) (a : ACGFiniteArena.ExecAtom p) :
    outDegree C p letter (.atom (s, a)) ≤ jointMoveCount C s + 1 := by
  cases a with
  | silent q =>
      rw [outDegree_silent C p letter s q]
      exact Nat.le_add_left 1 (jointMoveCount C s)
  | box q A =>
      exact (outDegree_box_le C p letter s q A).trans
        (Nat.add_le_add_right (coalitionMoveCount_le_joint C A s) 1)
  | diamond q A =>
      exact (outDegree_diamond_le C p letter s q A).trans
        (Nat.add_le_add_right
          (coalitionMoveCount_le_joint C (flipCoal A) s) 1)

#print axioms outDegree_atom_le_joint_succ

@[simp] theorem outDegree_top
    (letter : S → P → Bool) :
    outDegree C p letter (Vertex.top : Vertex C p) = 1 := by
  simp [outDegree, successors]

@[simp] theorem outDegree_bot
    (letter : S → P → Bool) :
    outDegree C p letter (Vertex.bot : Vertex C p) = 1 := by
  simp [outDegree, successors]

#print axioms outDegree_state_le_three
#print axioms outDegree_support_le
#print axioms outDegree_compiled_support_le_three
#print axioms outDegree_silent
#print axioms outDegree_box_le
#print axioms outDegree_diamond_le
#print axioms outDegree_boxChoice_le
#print axioms outDegree_diaChoice_le
#print axioms outDegree_top
#print axioms outDegree_bot

#print axioms vertexAt_injective
#print axioms succRow_length_le_outDegree
#print axioms responseStates_card_le
#print axioms diamondResponseStates_card_le

end ACGFiniteEdgeLocal
