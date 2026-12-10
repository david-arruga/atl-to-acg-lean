import ACGFiniteEdgeSize

/-!
Constructor-family out-degree sums for the executable ACG × CGS arena.

This module is intentionally separate from the exact `edgeCount -> outMass`
bridge.  It accumulates the already-verified local out-degree bounds over the
actual raw vertex families.
-/
namespace ACGFiniteEdgeFamilies

open ATLExecutable ACGExecutableTransition ACGFiniteArena ACGFiniteEnumeration
open ACGFiniteAdjacency ACGFiniteEnumerationSize ACGFiniteMoveVolume
open ACGFiniteVertexSize ACGFiniteEdgeLocal ACGFiniteEdgeSize

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

private theorem sum_map_le_mul_length {X : Type}
    (xs : List X) (f : X → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) :
    (xs.map f).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : f x ≤ k := h x (by simp)
      have hxs : ∀ y ∈ xs, f y ≤ k := by
        intro y hy
        exact h y (by simp [hy])
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Nat.add_le_add hx (ih hxs)

/-- State vertices contribute at most three outgoing edges each. -/
theorem stateVertexList_outMass_le
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (stateVertexList C p E) ≤
      (modelStateCount C E * programStateCount p) * 3 := by
  unfold outMass
  have hlocal :
      ∀ v ∈ stateVertexList C p E, outDegree C p letter v ≤ 3 := by
    intro v hv
    unfold stateVertexList at hv
    rcases List.mem_flatMap.mp hv with ⟨s, hs, hv⟩
    rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
    exact outDegree_state_le_three C p letter q s
  have hsum := sum_map_le_mul_length
    (stateVertexList C p E) (outDegree C p letter) 3 hlocal
  exact hsum.trans
    (Nat.mul_le_mul_right 3 (stateVertexList_length_le C p E))

/-- Every listed support is a compiled minimal support, hence has degree at most
three; there are at most two supports per program-state / CGS-state pair. -/
theorem supportVertexList_outMass_le
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (supportVertexList C p E letter) ≤
      (modelStateCount C E * (programStateCount p * 2)) * 3 := by
  unfold outMass
  have hlocal :
      ∀ v ∈ supportVertexList C p E letter, outDegree C p letter v ≤ 3 := by
    intro v hv
    unfold supportVertexList at hv
    rcases List.mem_flatMap.mp hv with ⟨s, hs, hv⟩
    rcases List.mem_flatMap.mp hv with ⟨q, hq, hv⟩
    rcases List.mem_map.mp hv with ⟨H, hHL, rfl⟩
    have hH : H ∈ programSupports flipCoal p q (letter s) :=
      (mem_programSupportList_iff p q (letter s) H).1 hHL
    exact outDegree_compiled_support_le_three C p letter q s H hH
  have hsum := sum_map_le_mul_length
    (supportVertexList C p E letter) (outDegree C p letter) 3 hlocal
  exact hsum.trans
    (Nat.mul_le_mul_right 3 (supportVertexList_length_le C p E letter))


private theorem outMass_flatMap_le_sum {X : Type}
    (letter : S → P → Bool) (xs : List X)
    (g : X → List (Vertex C p)) (b : X → Nat)
    (h : ∀ x ∈ xs, outMass C p letter (g x) ≤ b x) :
    outMass C p letter (xs.flatMap g) ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp [outMass]
  | cons x xs ih =>
      have hx := h x (by simp)
      have hxs : ∀ y ∈ xs, outMass C p letter (g y) ≤ b y := by
        intro y hy
        exact h y (by simp [hy])
      simpa [outMass, List.map_append, List.sum_append] using
        Nat.add_le_add hx (ih hxs)

private theorem sum_map_mul_left {X : Type}
    (xs : List X) (f : X → Nat) (k : Nat) :
    (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp [ih, Nat.mul_add]

/-- The generic atom universe at each model state has
`q * (1 + 2*c)` entries.  Every such atom has degree at most `d_s + 1`,
which is at most `2*d_s` because `d_s >= 1`. -/
theorem atomVertexList_outMass_le
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (atomVertexList C p E) ≤
      ((programStateCount p * (1 + 2 * coalitionCount C E)) * 2) *
        moveVolume C E := by
  let k := programStateCount p * (1 + 2 * coalitionCount C E)
  have hstate :
      ∀ s ∈ E.states,
        outMass C p letter
          ((atomCodeList C p E).map fun a => Vertex.atom (s, a)) ≤
        k * (2 * jointMoveCount C s) := by
    intro s hs
    unfold outMass
    have hdeg :
        ∀ v ∈ (atomCodeList C p E).map (fun a => Vertex.atom (s, a)),
          outDegree C p letter v ≤ 2 * jointMoveCount C s := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
      have hlocal := outDegree_atom_le_joint_succ C p letter s a
      have hone := one_le_jointMoveCount C s
      omega
    have hsum := sum_map_le_mul_length
      ((atomCodeList C p E).map fun a => Vertex.atom (s, a))
      (outDegree C p letter) (2 * jointMoveCount C s) hdeg
    have hlen :
        ((atomCodeList C p E).map
          fun a => (Vertex.atom (s, a) : Vertex C p)).length = k := by
      simp [k, atomCodeList_length C p E]
    simpa [hlen] using hsum
  have hflat := outMass_flatMap_le_sum C p letter E.states
    (fun s => (atomCodeList C p E).map fun a => Vertex.atom (s, a))
    (fun s => k * (2 * jointMoveCount C s)) hstate
  have hsum :
      (E.states.map (fun s => k * (2 * jointMoveCount C s))).sum =
        (k * 2) * moveVolume C E := by
    calc
      _ = (E.states.map (fun s => (k * 2) * jointMoveCount C s)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro s hs
        simp [Nat.mul_assoc]
      _ = (k * 2) * (E.states.map (jointMoveCount C)).sum :=
        sum_map_mul_left E.states (jointMoveCount C) (k * 2)
      _ = (k * 2) * moveVolume C E := rfl
  simpa [atomVertexList, k] using hflat.trans_eq hsum


private theorem outMass_flatMap_le_mul {X : Type}
    (letter : S → P → Bool) (xs : List X)
    (g : X → List (Vertex C p)) (k : Nat)
    (h : ∀ x ∈ xs, outMass C p letter (g x) ≤ k) :
    outMass C p letter (xs.flatMap g) ≤ xs.length * k := by
  have hs := outMass_flatMap_le_sum C p letter xs g (fun _ => k) h
  simpa using hs

private theorem boxMoveFamily_outMass_le_two_joint
    (E : Listing C) (letter : S → P → Bool)
    (s : S) (q : ProgramState p) (A : CoalitionCode Agt) :
    outMass C p letter
      ((E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ≤
      2 * jointMoveCount C s := by
  unfold outMass
  have hdeg :
      ∀ v ∈ (E.moves A s).map (fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩),
        outDegree C p letter v ≤ coalitionMoveCount C (flipCoal A) s + 1 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨mu, hmu, rfl⟩
    exact outDegree_boxChoice_le C p letter s q A mu
  have hsum := sum_map_le_mul_length
    ((E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩)
    (outDegree C p letter) (coalitionMoveCount C (flipCoal A) s + 1) hdeg
  have hlen : (E.moves A s).length = coalitionMoveCount C A s :=
    listing_moves_length C E A s
  have hpair := coalitionMoveCount_pair C A s
  have hpart := coalitionMoveCount_le_joint C A s
  simp only [List.length_map] at hsum
  rw [hlen] at hsum
  have hmul :
      coalitionMoveCount C A s *
          (coalitionMoveCount C (flipCoal A) s + 1) =
        jointMoveCount C s + coalitionMoveCount C A s := by
    rw [Nat.mul_add, Nat.mul_one, hpair]
  have hbound :
      coalitionMoveCount C A s *
          (coalitionMoveCount C (flipCoal A) s + 1) ≤
        2 * jointMoveCount C s := by
    calc
      _ = jointMoveCount C s + coalitionMoveCount C A s := hmul
      _ ≤ jointMoveCount C s + jointMoveCount C s :=
        Nat.add_le_add_left hpart (jointMoveCount C s)
      _ = 2 * jointMoveCount C s := by omega
  exact hsum.trans hbound

private theorem diaMoveFamily_outMass_le_two_joint
    (E : Listing C) (letter : S → P → Bool)
    (s : S) (q : ProgramState p) (A : CoalitionCode Agt) :
    outMass C p letter
      ((E.moves (flipCoal A) s).map
        fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ≤
      2 * jointMoveCount C s := by
  unfold outMass
  have hdeg :
      ∀ v ∈ (E.moves (flipCoal A) s).map
          (fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩),
        outDegree C p letter v ≤ coalitionMoveCount C A s + 1 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨nu, hnu, rfl⟩
    exact outDegree_diaChoice_le C p letter s q A nu
  have hsum := sum_map_le_mul_length
    ((E.moves (flipCoal A) s).map
      fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩)
    (outDegree C p letter) (coalitionMoveCount C A s + 1) hdeg
  have hlen :
      (E.moves (flipCoal A) s).length =
        coalitionMoveCount C (flipCoal A) s :=
    listing_moves_length C E (flipCoal A) s
  have hpair :
      coalitionMoveCount C (flipCoal A) s * coalitionMoveCount C A s =
        jointMoveCount C s := by
    calc
      _ = coalitionMoveCount C A s * coalitionMoveCount C (flipCoal A) s :=
        Nat.mul_comm _ _
      _ = jointMoveCount C s := coalitionMoveCount_pair C A s
  have hpart := coalitionMoveCount_le_joint C (flipCoal A) s
  simp only [List.length_map] at hsum
  rw [hlen] at hsum
  have hmul :
      coalitionMoveCount C (flipCoal A) s *
          (coalitionMoveCount C A s + 1) =
        jointMoveCount C s + coalitionMoveCount C (flipCoal A) s := by
    rw [Nat.mul_add, Nat.mul_one, hpair]
  have hbound :
      coalitionMoveCount C (flipCoal A) s *
          (coalitionMoveCount C A s + 1) ≤
        2 * jointMoveCount C s := by
    calc
      _ = jointMoveCount C s + coalitionMoveCount C (flipCoal A) s := hmul
      _ ≤ jointMoveCount C s + jointMoveCount C s :=
        Nat.add_le_add_left hpart (jointMoveCount C s)
      _ = 2 * jointMoveCount C s := by omega
  exact hsum.trans hbound

/-- The entire box-choice family contributes at most `2*q*c*T`. -/
theorem boxVertexList_outMass_le
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (boxVertexList C p E) ≤
      ((programStateCount p * coalitionCount C E) * 2) * moveVolume C E := by
  let k := (programStateCount p * coalitionCount C E) * 2
  have hstate :
      ∀ s ∈ E.states,
        outMass C p letter
          ((programStateList p).flatMap fun q =>
            E.coalitions.flatMap fun A =>
              (E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ≤
        k * jointMoveCount C s := by
    intro s hs
    have hq :
        ∀ q ∈ programStateList p,
          outMass C p letter
            (E.coalitions.flatMap fun A =>
              (E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩) ≤
          coalitionCount C E * (2 * jointMoveCount C s) := by
      intro q hqmem
      exact outMass_flatMap_le_mul C p letter E.coalitions
        (fun A => (E.moves A s).map fun mu =>
          Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩)
        (2 * jointMoveCount C s)
        (fun A hA => boxMoveFamily_outMass_le_two_joint C p E letter s q A)
    have hsQ := outMass_flatMap_le_mul C p letter (programStateList p)
      (fun q => E.coalitions.flatMap fun A =>
        (E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩)
      (coalitionCount C E * (2 * jointMoveCount C s)) hq
    simpa [k, programStateCount, coalitionCount, Nat.mul_assoc] using hsQ
  have hall := outMass_flatMap_le_sum C p letter E.states
    (fun s => (programStateList p).flatMap fun q =>
      E.coalitions.flatMap fun A =>
        (E.moves A s).map fun mu => Vertex.boxChoice ⟨s, q, ⟨A, mu⟩⟩)
    (fun s => k * jointMoveCount C s) hstate
  have hsum :
      (E.states.map (fun s => k * jointMoveCount C s)).sum =
        k * moveVolume C E := by
    simpa [moveVolume] using sum_map_mul_left E.states (jointMoveCount C) k
  simpa [boxVertexList, k] using hall.trans_eq hsum

/-- The entire diamond-choice family contributes at most `2*q*c*T`. -/
theorem diaVertexList_outMass_le
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (diaVertexList C p E) ≤
      ((programStateCount p * coalitionCount C E) * 2) * moveVolume C E := by
  let k := (programStateCount p * coalitionCount C E) * 2
  have hstate :
      ∀ s ∈ E.states,
        outMass C p letter
          ((programStateList p).flatMap fun q =>
            E.coalitions.flatMap fun A =>
              (E.moves (flipCoal A) s).map
                fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ≤
        k * jointMoveCount C s := by
    intro s hs
    have hq :
        ∀ q ∈ programStateList p,
          outMass C p letter
            (E.coalitions.flatMap fun A =>
              (E.moves (flipCoal A) s).map
                fun nu => Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩) ≤
          coalitionCount C E * (2 * jointMoveCount C s) := by
      intro q hqmem
      exact outMass_flatMap_le_mul C p letter E.coalitions
        (fun A => (E.moves (flipCoal A) s).map fun nu =>
          Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩)
        (2 * jointMoveCount C s)
        (fun A hA => diaMoveFamily_outMass_le_two_joint C p E letter s q A)
    have hsQ := outMass_flatMap_le_mul C p letter (programStateList p)
      (fun q => E.coalitions.flatMap fun A =>
        (E.moves (flipCoal A) s).map fun nu =>
          Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩)
      (coalitionCount C E * (2 * jointMoveCount C s)) hq
    simpa [k, programStateCount, coalitionCount, Nat.mul_assoc] using hsQ
  have hall := outMass_flatMap_le_sum C p letter E.states
    (fun s => (programStateList p).flatMap fun q =>
      E.coalitions.flatMap fun A =>
        (E.moves (flipCoal A) s).map fun nu =>
          Vertex.diaChoice ⟨s, q, ⟨A, nu⟩⟩)
    (fun s => k * jointMoveCount C s) hstate
  have hsum :
      (E.states.map (fun s => k * jointMoveCount C s)).sum =
        k * moveVolume C E := by
    simpa [moveVolume] using sum_map_mul_left E.states (jointMoveCount C) k
  simpa [diaVertexList, k] using hall.trans_eq hsum

/-- The two explicit sinks contribute exactly two self-loop rows in the raw
enumeration. -/
@[simp] theorem sink_outMass
    (letter : S → P → Bool) :
    outMass C p letter ([Vertex.top, Vertex.bot] : List (Vertex C p)) = 2 := by
  simp [outMass, outDegree_top, outDegree_bot]

/-- Raw out-degree mass splits exactly along the five constructor families plus
the two sinks. -/
theorem raw_outMass_decompose
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (rawVertexList C p E letter) =
      outMass C p letter (stateVertexList C p E) +
      outMass C p letter (supportVertexList C p E letter) +
      outMass C p letter (atomVertexList C p E) +
      outMass C p letter (boxVertexList C p E) +
      outMass C p letter (diaVertexList C p E) + 2 := by
  simp [outMass, rawVertexList, List.map_append, List.sum_append,
    outDegree_top, outDegree_bot, Nat.add_assoc]


/-- Structural sum of all five raw vertex families.  This is still stated with
the explicit model-state count `m` and coalition count `c`. -/
theorem raw_outMass_structural_bound
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (rawVertexList C p E letter) ≤
      (modelStateCount C E * programStateCount p) * 3 +
      (modelStateCount C E * (programStateCount p * 2)) * 3 +
      ((programStateCount p * (1 + 2 * coalitionCount C E)) * 2) *
        moveVolume C E +
      ((programStateCount p * coalitionCount C E) * 2) * moveVolume C E +
      ((programStateCount p * coalitionCount C E) * 2) * moveVolume C E + 2 := by
  rw [raw_outMass_decompose C p E letter]
  have hstate := stateVertexList_outMass_le C p E letter
  have hsupport := supportVertexList_outMass_le C p E letter
  have hatom := atomVertexList_outMass_le C p E letter
  have hbox := boxVertexList_outMass_le C p E letter
  have hdia := diaVertexList_outMass_le C p E letter
  omega

/-- The explicit coalition list is nonempty because it is complete. -/
theorem one_le_coalitionCount (E : Listing C) :
    1 ≤ coalitionCount C E := by
  let A0 : CoalitionCode Agt := fun _ => false
  have hmem : A0 ∈ E.coalitions := E.coalitions_complete A0
  have hpos : 0 < E.coalitions.length := List.length_pos_iff_exists_mem.mpr ⟨A0, hmem⟩
  exact Nat.succ_le_iff.mpr hpos

/-- Fixed-agent-ready edge bound for the expanded solver-facing arena:
`E <= 19*q*c*T + 2`. -/
theorem raw_outMass_le_nineteen
    (E : Listing C) (letter : S → P → Bool) :
    outMass C p letter (rawVertexList C p E letter) ≤
      19 * ((programStateCount p * coalitionCount C E) * moveVolume C E) + 2 := by
  have hraw := raw_outMass_structural_bound C p E letter
  have hm := states_length_le_moveVolume C E
  have hc := one_le_coalitionCount C E
  let q := programStateCount p
  let m := modelStateCount C E
  let cc := coalitionCount C E
  let t := moveVolume C E
  let x := (q * cc) * t
  have hmq : m * q ≤ x := by
    have hmq0 : m * q ≤ t * q := Nat.mul_le_mul_right q hm
    have hmq1 : m * q ≤ q * t := by
      simpa [Nat.mul_comm] using hmq0
    have hqc : q ≤ q * cc := by
      simpa using Nat.mul_le_mul_left q hc
    have hqt : q * t ≤ (q * cc) * t := Nat.mul_le_mul_right t hqc
    exact hmq1.trans hqt
  have hcoef : 1 + 2 * cc ≤ 3 * cc := by omega
  have hatomCoef : q * (1 + 2 * cc) ≤ 3 * (q * cc) := by
    have h := Nat.mul_le_mul_left q hcoef
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hatomX :
      ((q * (1 + 2 * cc)) * 2) * t ≤ 6 * x := by
    calc
      ((q * (1 + 2 * cc)) * 2) * t
          = (q * (1 + 2 * cc)) * (2 * t) := by ac_rfl
      _ ≤ (3 * (q * cc)) * (2 * t) :=
        Nat.mul_le_mul_right (2 * t) hatomCoef
      _ = 6 * x := by
        simp [x]
        ac_rfl
  have hstateX : (m * q) * 3 ≤ 3 * x := by
    have h := Nat.mul_le_mul_right 3 hmq
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hsupportX : (m * (q * 2)) * 3 ≤ 6 * x := by
    have h := Nat.mul_le_mul_right 6 hmq
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hchoice :
      ((q * cc) * 2) * t = 2 * x := by
    simp [x, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hraw' :
      outMass C p letter (rawVertexList C p E letter) ≤
        (m * q) * 3 + (m * (q * 2)) * 3 +
        ((q * (1 + 2 * cc)) * 2) * t +
        ((q * cc) * 2) * t + ((q * cc) * 2) * t + 2 := by
    simpa [q, m, cc, t] using hraw
  have hstruct :
      (m * q) * 3 + (m * (q * 2)) * 3 +
        ((q * (1 + 2 * cc)) * 2) * t +
        ((q * cc) * 2) * t + ((q * cc) * 2) * t + 2 ≤
      19 * x + 2 := by
    omega
  have hgoal :
      outMass C p letter (rawVertexList C p E letter) ≤ 19 * x + 2 :=
    hraw'.trans hstruct
  simpa [x, q, cc, t] using hgoal

/-- The exact adjacency edge count consumed by the indexed solver inherits the
same `19*q*c*T+2` bound. -/
theorem edgeCount_le_nineteen
    (E : Listing C) (letter : S → P → Bool) :
    BuchiSolver.Worklist.AdjacencyCost.edgeCount (adjacency C p E letter) ≤
      19 * ((programStateCount p * coalitionCount C E) * moveVolume C E) + 2 :=
  (edgeCount_le_raw_outMass C p E letter).trans
    (raw_outMass_le_nineteen C p E letter)

#print axioms raw_outMass_structural_bound
#print axioms one_le_coalitionCount
#print axioms raw_outMass_le_nineteen
#print axioms edgeCount_le_nineteen

#print axioms stateVertexList_outMass_le
#print axioms supportVertexList_outMass_le
#print axioms sink_outMass
#print axioms raw_outMass_decompose

end ACGFiniteEdgeFamilies
