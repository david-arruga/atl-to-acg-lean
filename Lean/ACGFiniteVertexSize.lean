import ACGFiniteEnumerationSize
import ACGFiniteMoveVolume

/-!
Vertex-count bounds for the actual solver-facing executable arena.

The bounds in this file are intentionally stated first in structural form. They
apply to `rawVertexList` and then to `vertexList = rawVertexList.dedup`, so the
final quantity is exactly the `ArenaSize` used by `ACGFiniteAdjacency` and the
indexed Buchi solver.

This is a count bound, not yet a runtime bound for constructing adjacency rows.
-/
namespace ACGFiniteVertexSize

open ATLExecutable ACGFiniteMoves ACGFiniteArena ACGFiniteEnumeration
open ACGFiniteEnumerationSize ACGFiniteMoveVolume

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

abbrev programStateCount : Nat := (programStateList p).length
abbrev modelStateCount (E : Listing C) : Nat := E.states.length
abbrev coalitionCount (E : Listing C) : Nat := E.coalitions.length

private theorem length_flatMap_le_mul {X Y : Type}
    (xs : List X) (g : X → List Y) (k : Nat)
    (h : ∀ x ∈ xs, (g x).length ≤ k) :
    (xs.flatMap g).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : (g x).length ≤ k := h x (by simp)
      have ht : ∀ y ∈ xs, (g y).length ≤ k := by
        intro y hy
        exact h y (by simp [hy])
      have hi := ih ht
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Nat.add_le_add hx hi

private theorem length_flatMap_le_sum_map {X Y : Type}
    (xs : List X) (g : X → List Y) (b : X → Nat)
    (h : ∀ x ∈ xs, (g x).length ≤ b x) :
    (xs.flatMap g).length ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : (g x).length ≤ b x := h x (by simp)
      have ht : ∀ y ∈ xs, (g y).length ≤ b y := by
        intro y hy
        exact h y (by simp [hy])
      have hi := ih ht
      simpa using Nat.add_le_add hx hi

private theorem sum_map_mul_left {X : Type}
    (xs : List X) (f : X → Nat) (k : Nat) :
    (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

/-- State-position contribution: one vertex for every program-state / CGS-state
pair. -/
theorem stateVertexList_length_le (E : Listing C) :
    (stateVertexList C p E).length ≤
      modelStateCount C E * programStateCount p := by
  apply length_flatMap_le_mul E.states
    (fun s => (programStateList p).map fun q => Vertex.state (q, s))
    (programStateCount p)
  intro s hs
  simp [programStateCount]

/-- At most two support vertices are emitted per program-state / CGS-state
pair. -/
theorem supportVertexList_length_le (E : Listing C) (letter : S → P → Bool) :
    (supportVertexList C p E letter).length ≤
      modelStateCount C E * (programStateCount p * 2) := by
  apply length_flatMap_le_mul E.states
    (fun s => (programStateList p).flatMap fun q =>
      (programSupportList p q (letter s)).map fun H => Vertex.support (s, H))
    (programStateCount p * 2)
  intro s hs
  apply length_flatMap_le_mul (programStateList p)
    (fun q => (programSupportList p q (letter s)).map fun H => Vertex.support (s, H)) 2
  intro q hq
  simpa using programSupportList_length_le_two (p := p) q (letter s)

/-- Atom-position contribution of the current generic arena. This is where the
full Boolean-coalition factor enters. -/
theorem atomVertexList_length_le (E : Listing C) :
    (atomVertexList C p E).length ≤
      modelStateCount C E *
        (programStateCount p * (1 + 2 * coalitionCount C E)) := by
  apply length_flatMap_le_mul E.states
    (fun s => (atomCodeList C p E).map fun a => Vertex.atom (s, a))
    (programStateCount p * (1 + 2 * coalitionCount C E))
  intro s hs
  rw [List.length_map, atomCodeList_length C p E]

/-- Box-choice vertices are bounded by `(q*c) * T`: for each coalition the
number of partial moves is at most the complete joint-move count `d_s`. -/
theorem boxVertexList_length_le (E : Listing C) :
    (boxVertexList C p E).length ≤
      (programStateCount p * coalitionCount C E) * moveVolume C E := by
  have hout :
      (boxVertexList C p E).length ≤
        (E.states.map (fun s =>
          (programStateCount p * coalitionCount C E) * jointMoveCount C s)).sum := by
    apply length_flatMap_le_sum_map E.states
      (fun s => (programStateList p).flatMap fun q =>
        E.coalitions.flatMap fun A =>
          (E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩)
      (fun s => (programStateCount p * coalitionCount C E) * jointMoveCount C s)
    intro s hs
    have hq :
        ((programStateList p).flatMap fun q =>
          E.coalitions.flatMap fun A =>
            (E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩).length ≤
          programStateCount p * (coalitionCount C E * jointMoveCount C s) := by
      apply length_flatMap_le_mul (programStateList p)
        (fun q => E.coalitions.flatMap fun A =>
          (E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩)
        (coalitionCount C E * jointMoveCount C s)
      intro q hqmem
      apply length_flatMap_le_mul E.coalitions
        (fun A => (E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩)
        (jointMoveCount C s)
      intro A hA
      rw [List.length_map, listing_moves_length C E A s]
      exact coalitionMoveCount_le_joint C A s
    simpa [Nat.mul_assoc] using hq
  calc
    (boxVertexList C p E).length ≤
        (E.states.map (fun s =>
          (programStateCount p * coalitionCount C E) * jointMoveCount C s)).sum := hout
    _ = (programStateCount p * coalitionCount C E) * moveVolume C E := by
      simpa [moveVolume] using
        (sum_map_mul_left E.states (jointMoveCount C)
          (programStateCount p * coalitionCount C E))

/-- Diamond-choice vertices satisfy the same bound, using complementary partial
moves. -/
theorem diaVertexList_length_le (E : Listing C) :
    (diaVertexList C p E).length ≤
      (programStateCount p * coalitionCount C E) * moveVolume C E := by
  have hout :
      (diaVertexList C p E).length ≤
        (E.states.map (fun s =>
          (programStateCount p * coalitionCount C E) * jointMoveCount C s)).sum := by
    apply length_flatMap_le_sum_map E.states
      (fun s => (programStateList p).flatMap fun q =>
        E.coalitions.flatMap fun A =>
          (E.moves (flipCoal A) s).map fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩)
      (fun s => (programStateCount p * coalitionCount C E) * jointMoveCount C s)
    intro s hs
    have hq :
        ((programStateList p).flatMap fun q =>
          E.coalitions.flatMap fun A =>
            (E.moves (flipCoal A) s).map fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩).length ≤
          programStateCount p * (coalitionCount C E * jointMoveCount C s) := by
      apply length_flatMap_le_mul (programStateList p)
        (fun q => E.coalitions.flatMap fun A =>
          (E.moves (flipCoal A) s).map fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩)
        (coalitionCount C E * jointMoveCount C s)
      intro q hqmem
      apply length_flatMap_le_mul E.coalitions
        (fun A => (E.moves (flipCoal A) s).map fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩)
        (jointMoveCount C s)
      intro A hA
      rw [List.length_map, listing_moves_length C E (flipCoal A) s]
      exact coalitionMoveCount_le_joint C (flipCoal A) s
    simpa [Nat.mul_assoc] using hq
  calc
    (diaVertexList C p E).length ≤
        (E.states.map (fun s =>
          (programStateCount p * coalitionCount C E) * jointMoveCount C s)).sum := hout
    _ = (programStateCount p * coalitionCount C E) * moveVolume C E := by
      simpa [moveVolume] using
        (sum_map_mul_left E.states (jointMoveCount C)
          (programStateCount p * coalitionCount C E))

/-- Structural bound for the exact raw list from which the indexed solver
universe is deduplicated. -/
theorem rawVertexList_length_le (E : Listing C) (letter : S → P → Bool) :
    (rawVertexList C p E letter).length ≤
      modelStateCount C E * programStateCount p +
      modelStateCount C E * (programStateCount p * 2) +
      modelStateCount C E *
        (programStateCount p * (1 + 2 * coalitionCount C E)) +
      (programStateCount p * coalitionCount C E) * moveVolume C E +
      (programStateCount p * coalitionCount C E) * moveVolume C E + 2 := by
  have hstate := stateVertexList_length_le C p E
  have hsupport := supportVertexList_length_le C p E letter
  have hatom := atomVertexList_length_le C p E
  have hbox := boxVertexList_length_le C p E
  have hdia := diaVertexList_length_le C p E
  simp only [rawVertexList, List.length_append, List.length_cons, List.length_nil]
  omega

/-- `dedup` can only decrease length, so the structural raw-list bound applies
directly to the actual indexed solver vertex universe. -/
theorem vertexList_length_le (E : Listing C) (letter : S → P → Bool) :
    (vertexList C p E letter).length ≤
      modelStateCount C E * programStateCount p +
      modelStateCount C E * (programStateCount p * 2) +
      modelStateCount C E *
        (programStateCount p * (1 + 2 * coalitionCount C E)) +
      (programStateCount p * coalitionCount C E) * moveVolume C E +
      (programStateCount p * coalitionCount C E) * moveVolume C E + 2 := by
  calc
    (vertexList C p E letter).length
        = (rawVertexList C p E letter).dedup.length := rfl
    _ ≤ (rawVertexList C p E letter).length :=
      (List.dedup_sublist (rawVertexList C p E letter)).length_le
    _ ≤ _ := rawVertexList_length_le C p E letter

/-- Replacing `m` by `T` using nonempty local move sets. This is the immediate
fixed-agent-ready form; the factor `coalitionCount` is still explicit. -/
theorem vertexList_length_le_moveVolume (E : Listing C) (letter : S → P → Bool) :
    (vertexList C p E letter).length ≤
      moveVolume C E * programStateCount p +
      moveVolume C E * (programStateCount p * 2) +
      moveVolume C E *
        (programStateCount p * (1 + 2 * coalitionCount C E)) +
      (programStateCount p * coalitionCount C E) * moveVolume C E +
      (programStateCount p * coalitionCount C E) * moveVolume C E + 2 := by
  have hv := vertexList_length_le C p E letter
  have hm := states_length_le_moveVolume C E
  have h1 := Nat.mul_le_mul_right (programStateCount p) hm
  have h2 := Nat.mul_le_mul_right (programStateCount p * 2) hm
  have h3 := Nat.mul_le_mul_right
    (programStateCount p * (1 + 2 * coalitionCount C E)) hm
  have h123 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have h4 := Nat.add_le_add_right h123
    ((programStateCount p * coalitionCount C E) * moveVolume C E)
  have h5 := Nat.add_le_add_right h4
    ((programStateCount p * coalitionCount C E) * moveVolume C E)
  have h6 := Nat.add_le_add_right h5 2
  exact hv.trans h6

/-- Agent-count-explicit form of the solver-facing vertex bound.  The only
agent-universe dependence of the current generic enumeration is now visible as
`2 ^ Fintype.card Agt`. -/
theorem vertexList_length_le_agents (E : Listing C) (letter : S → P → Bool) :
    (vertexList C p E letter).length ≤
      moveVolume C E * programStateCount p +
      moveVolume C E * (programStateCount p * 2) +
      moveVolume C E *
        (programStateCount p * (1 + 2 * (2 ^ Fintype.card Agt))) +
      (programStateCount p * (2 ^ Fintype.card Agt)) * moveVolume C E +
      (programStateCount p * (2 ^ Fintype.card Agt)) * moveVolume C E + 2 := by
  simpa [coalitionCount, listing_coalitions_length C E] using
    vertexList_length_le_moveVolume C p E letter

/-- Single-parameter form of the expanded solver-facing vertex bound.
With `X = q*c*T`, where `c` is the explicitly listed coalition count,
the actual indexed vertex universe satisfies `|V| <= 8*X + 2`. -/
theorem vertexList_length_le_eight
    (E : Listing C) (letter : S → P → Bool) :
    (vertexList C p E letter).length ≤
      8 * ((programStateCount p * coalitionCount C E) * moveVolume C E) + 2 := by
  have hv := vertexList_length_le_moveVolume C p E letter
  let A0 : CoalitionCode Agt := fun _ => false
  have hmem : A0 ∈ E.coalitions := E.coalitions_complete A0
  have hcpos : 0 < coalitionCount C E := by
    change 0 < E.coalitions.length
    exact List.length_pos_iff_exists_mem.mpr ⟨A0, hmem⟩
  have hc : 1 ≤ coalitionCount C E := Nat.succ_le_iff.mpr hcpos
  let q := programStateCount p
  let cc := coalitionCount C E
  let t := moveVolume C E
  let x := (q * cc) * t
  have hq : q ≤ q * cc := by
    simpa using Nat.mul_le_mul_left q hc
  have hqt : q * t ≤ x := by
    have h := Nat.mul_le_mul_right t hq
    simpa [x, Nat.mul_assoc] using h
  have hcoef : 1 + 2 * cc ≤ 3 * cc := by omega
  have hthird : t * (q * (1 + 2 * cc)) ≤ 3 * x := by
    have h0 := Nat.mul_le_mul_left q hcoef
    have h1 := Nat.mul_le_mul_left t h0
    simpa [x, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h1
  have hfirst : t * q ≤ x := by
    simpa [Nat.mul_comm] using hqt
  have hsecond : t * (q * 2) ≤ 2 * x := by
    have h := Nat.mul_le_mul_left 2 hqt
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hv' :
      (vertexList C p E letter).length ≤
        t * q + t * (q * 2) + t * (q * (1 + 2 * cc)) +
        (q * cc) * t + (q * cc) * t + 2 := by
    simpa [q, cc, t] using hv
  dsimp [x] at hfirst hsecond hthird
  change (vertexList C p E letter).length ≤
    8 * ((q * cc) * t) + 2
  omega

#print axioms vertexList_length_le_eight

#print axioms vertexList_length_le_agents

#print axioms stateVertexList_length_le
#print axioms supportVertexList_length_le
#print axioms atomVertexList_length_le
#print axioms boxVertexList_length_le
#print axioms diaVertexList_length_le
#print axioms rawVertexList_length_le
#print axioms vertexList_length_le
#print axioms vertexList_length_le_moveVolume

end ACGFiniteVertexSize
