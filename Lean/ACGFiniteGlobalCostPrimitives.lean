import ACGFiniteLocalRowPreparationCost

/-!
Reusable bounds for global enumeration. All list operations below are the
previously instrumented traversals. This module adds proofs, a flattening
wrapper, and the representation bound needed for arbitrary move queries.
It does not reprove arena acceptance or solver correctness.
-/
namespace ACGFiniteGlobalCostPrimitives

open ACGFiniteListCost ACGFinitePreparationPrimitives

variable {X Y : Type}

/-- Output length, including multiplicity, for the actual flatMap traversal. -/
theorem flatMapTimed_length_le (f : X → List Y × Nat) (b : Nat) (xs : List X)
    (h : ∀ x ∈ xs, (f x).1.length ≤ b) :
    (flatMapTimed f xs).1.length ≤ b * xs.length := by
  induction xs with
  | nil => simp [flatMapTimed]
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [flatMapTimed, appendTimed_value, List.length_append,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Simultaneous bounds compose without forgetting intermediate list lengths. -/
theorem flatMapTimed_bounds (f : X → List Y × Nat) (a b : Nat) (xs : List X)
    (h : ∀ x ∈ xs, (f x).2 ≤ a ∧ (f x).1.length ≤ b) :
    (flatMapTimed f xs).2 ≤ 1 + (a + 3 * b + 4) * xs.length ∧
    (flatMapTimed f xs).1.length ≤ b * xs.length :=
  ⟨flatMapTimed_bound f a b xs (fun x hx => (h x hx).1)
      (fun x hx => (h x hx).2),
    flatMapTimed_length_le f b xs (fun x hx => (h x hx).2)⟩

/-- Product traversal with shared right-hand input and unit-priced embedding. -/
def gridTimed (xs : List X) (ys : List Y) {Z : Type} (f : X → Y → Z) :
    List Z × Nat :=
  flatMapTimed (fun x => mapTimed 1 (f x) ys) xs

@[simp] theorem gridTimed_value (xs : List X) (ys : List Y) {Z : Type}
    (f : X → Y → Z) :
    (gridTimed xs ys f).1 = xs.flatMap (fun x => ys.map (f x)) := by
  simp [gridTimed]

theorem gridTimed_bounds (xs : List X) (ys : List Y) {Z : Type}
    (f : X → Y → Z) :
    (gridTimed xs ys f).2 ≤ 1 + (5 + 7 * ys.length) * xs.length ∧
    (gridTimed xs ys f).1.length ≤ ys.length * xs.length := by
  have h := flatMapTimed_bounds (fun x => mapTimed 1 (f x) ys)
    (1 + 4 * ys.length) ys.length xs
    (by intro x hx; simp [mapTimed_cost])
  constructor
  · calc
      _ ≤ 1 + (1 + 4 * ys.length + 3 * ys.length + 4) * xs.length := h.1
      _ = 1 + (5 + 7 * ys.length) * xs.length := by ring
  · exact h.2

/-- Concatenate prepared families. The list of families is supplied here;
its construction is charged separately by the caller. -/
def flattenTimed (xss : List (List X)) : List X × Nat :=
  flatMapTimed (fun xs => (xs, 0)) xss

@[simp] theorem flattenTimed_value (xss : List (List X)) :
    (flattenTimed xss).1 = xss.flatten := by
  simp [flattenTimed]

theorem flattenTimed_cost (xss : List (List X)) :
    (flattenTimed xss).2 = 1 + 4 * xss.length +
      3 * ACGFiniteDirectIndexCost.ListIndex.rowMass xss := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
      change 0 + (flattenTimed xss).2 + (appendTimed xs _).2 + 3 = _
      rw [ih, appendTimed_cost]
      simp only [List.length_cons, ACGFiniteDirectIndexCost.ListIndex.rowMass]
      ring

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume

/-- Finite input-size bound. No new assumption about strategic moves is used. -/
theorem listing_moves_le_volume {P Agt S : Type} (C : CGS P Agt S)
    [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (E : Listing C) (A : CoalitionCode Agt) (s : S) :
    (E.moves A s).length ≤ moveVolume C E := by
  rw [listing_moves_length C E A s]
  apply (coalitionMoveCount_le_joint C A s).trans
  have h : ∀ (xs : List S), s ∈ xs → jointMoveCount C s ≤
      (xs.map (jointMoveCount C)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        intro hs
        rcases List.mem_cons.mp hs with rfl | hs
        · simp
        · exact (ih hs).trans (by simp only [List.map_cons, List.sum_cons]; omega)
  exact h E.states (E.states_complete s)

example : flattenTimed ([[1, 2], [], [3]] : List (List Nat)) = ([1, 2, 3], 22) := by decide

#print axioms flatMapTimed_length_le
#print axioms flatMapTimed_bounds
#print axioms gridTimed_value
#print axioms gridTimed_bounds
#print axioms flattenTimed_value
#print axioms flattenTimed_cost
#print axioms listing_moves_le_volume

end ACGFiniteGlobalCostPrimitives
