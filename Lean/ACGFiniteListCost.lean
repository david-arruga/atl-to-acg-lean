import ACGFiniteDirectIndexCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
List operations for the staged structural-successor builder.

The counters describe an abstract, explicitly charged source-operation model.
A query price is NOT a theorem about the machine implementation of DecidableEq
or a callback. The timed functions actually traverse and construct their lists;
value theorems erase the counters. In particular dedupTimed recursively checks
the already deduplicated tail and keeps the RIGHTMOST occurrence, as List.dedup.
We prove a cost for this implementation, not equality of its trace with mathlib's
backend implementation. Constant callback prices must be refined separately for
physical runtime/bit complexity. Existing solver and index-cost code is unchanged.
-/
namespace ACGFiniteListCost

variable {α β : Type}

/-- Sum of charges; this function is used in specifications, not to compute
an extra traversal inside the timed algorithms. -/
def chargeSum (c : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => c x + chargeSum c xs

/-- A traversal with a genuinely timed callback. Empty case: 1;
list case/constructor/continuation overhead: 3 per element. -/
def traverseTimed (f : α → β × Nat) : List α → List β × Nat
  | [] => ([], 1)
  | x :: xs =>
      let h := f x
      let t := traverseTimed f xs
      (h.1 :: t.1, h.2 + t.2 + 3)

theorem traverseTimed_value (f : α → β × Nat) (xs : List α) :
    (traverseTimed f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [traverseTimed, ih]

theorem traverseTimed_cost (f : α → β × Nat) (xs : List α) :
    (traverseTimed f xs).2 = 1 + chargeSum (fun x => (f x).2 + 3) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [traverseTimed, chargeSum, ih]
      omega

theorem chargeSum_mono (c d : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, c x ≤ d x) : chargeSum c xs ≤ chargeSum d xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      exact Nat.add_le_add (h x (by simp))
        (ih (fun y hy => h y (by simp [hy])))

theorem traverseTimed_bound (f : α → β × Nat) (b : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, (f x).2 ≤ b x) :
    (traverseTimed f xs).2 ≤ 1 + chargeSum (fun x => b x + 3) xs := by
  rw [traverseTimed_cost]
  apply Nat.add_le_add_left
  exact chargeSum_mono _ _ xs (fun x hx => Nat.add_le_add_right (h x hx) 3)

/-- k is the assigned charge for one call to f. -/
def mapTimed (k : Nat) (f : α → β) (xs : List α) : List β × Nat :=
  traverseTimed (fun x => (f x, k)) xs

@[simp] theorem mapTimed_value (k : Nat) (f : α → β) (xs : List α) :
    (mapTimed k f xs).1 = xs.map f := traverseTimed_value _ _

theorem mapTimed_cost (k : Nat) (f : α → β) (xs : List α) :
    (mapTimed k f xs).2 = 1 + (k + 3) * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change k + (mapTimed k f xs).2 + 3 = _
      rw [ih, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Every predicate call is charged k; traversal/branch/constructor budget 4.
The same safe overhead is charged when the element is discarded. -/
def filterTimed (k : Nat) (test : α → Bool) : List α → List α × Nat
  | [] => ([], 1)
  | x :: xs =>
      let b := test x
      let t := filterTimed k test xs
      ((if b then x :: t.1 else t.1), t.2 + k + 4)

@[simp] theorem filterTimed_value (k : Nat) (test : α → Bool) (xs : List α) :
    (filterTimed k test xs).1 = xs.filter test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [filterTimed, h, ih]

theorem filterTimed_cost (k : Nat) (test : α → Bool) (xs : List α) :
    (filterTimed k test xs).2 = 1 + (k + 4) * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [filterTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Append traverses only the left list; the right list is shared. -/
def appendTimed : List α → List α → List α × Nat
  | [], ys => (ys, 1)
  | x :: xs, ys =>
      let t := appendTimed xs ys
      (x :: t.1, t.2 + 3)

@[simp] theorem appendTimed_value (xs ys : List α) :
    (appendTimed xs ys).1 = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendTimed, ih]

theorem appendTimed_cost (xs ys : List α) :
    (appendTimed xs ys).2 = 1 + 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [appendTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Map followed by appending one sink. The extra 3 charges singleton creation
and the composition step; k prices the embedding callback. -/
def mapSinkTimed (k : Nat) (f : α → β) (xs : List α) (sink : β) : List β × Nat :=
  let a := mapTimed k f xs
  let b := appendTimed a.1 [sink]
  (b.1, a.2 + b.2 + 3)

@[simp] theorem mapSinkTimed_value (k : Nat) (f : α → β) (xs : List α) (sink : β) :
    (mapSinkTimed k f xs sink).1 = xs.map f ++ [sink] := by
  simp [mapSinkTimed]

theorem mapSinkTimed_cost (k : Nat) (f : α → β) (xs : List α) (sink : β) :
    (mapSinkTimed k f xs sink).2 = 5 + (k + 6) * xs.length := by
  simp only [mapSinkTimed, mapTimed_cost, appendTimed_cost, mapTimed_value,
    List.length_map]
  ring

section Equality
variable [DecidableEq α]

/-- Early-stopping membership test. Query price k; empty 1, hit k+2,
miss recursive cost+k+3. -/
def containsTimed (k : Nat) (x : α) : List α → Bool × Nat
  | [] => (false, 1)
  | y :: ys =>
      if x = y then (true, k + 2)
      else
        let t := containsTimed k x ys
        (t.1, t.2 + k + 3)

@[simp] theorem containsTimed_value (k : Nat) (x : α) (xs : List α) :
    (containsTimed k x xs).1 = decide (x ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih => by_cases h : x = y <;> simp [containsTimed, h, ih]

theorem containsTimed_bound (k : Nat) (x : α) (xs : List α) :
    (containsTimed k x xs).2 ≤ 1 + (k + 3) * xs.length := by
  induction xs with
  | nil => simp [containsTimed]
  | cons y ys ih =>
      by_cases h : x = y <;>
        simp only [containsTimed, h, if_true, if_false, List.length_cons,
          Nat.mul_add, Nat.mul_one] <;> omega

/-- Rightmost-preserving deduplication with all membership traversals charged. -/
def dedupTimed (k : Nat) : List α → List α × Nat
  | [] => ([], 1)
  | x :: xs =>
      let t := dedupTimed k xs
      let c := containsTimed k x t.1
      ((if c.1 then t.1 else x :: t.1), t.2 + c.2 + 3)

@[simp] theorem dedupTimed_value (k : Nat) (xs : List α) :
    (dedupTimed k xs).1 = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [dedupTimed, containsTimed_value, ih, List.dedup_cons']
      simp

/-- A deliberately loose polynomial bound; n counts INPUT entries, including
all duplicates, rather than the number of distinct output values. -/
def dedupBudget (k n : Nat) : Nat := 1 + 4 * n + (k + 3) * n * n

theorem dedupBudget_mono (k : Nat) {n m : Nat} (h : n ≤ m) :
    dedupBudget k n ≤ dedupBudget k m := by
  unfold dedupBudget
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 1)
    (Nat.mul_le_mul (Nat.mul_le_mul_left (k + 3) h) h)

theorem dedupTimed_bound (k : Nat) (xs : List α) :
    (dedupTimed k xs).2 ≤ dedupBudget k xs.length := by
  induction xs with
  | nil => simp [dedupTimed, dedupBudget]
  | cons x xs ih =>
      have hl : (dedupTimed k xs).1.length ≤ xs.length := by
        rw [dedupTimed_value]
        exact (List.dedup_sublist xs).length_le
      have hc := (containsTimed_bound k x (dedupTimed k xs).1).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left (k + 3) hl) 1)
      simp only [dedupTimed, List.length_cons]
      unfold dedupBudget at *
      nlinarith [Nat.zero_le ((k + 3) * xs.length)]

end Equality

/-- Generate every response first, then deduplicate it. -/
def mapDedupTimed (keq kmap : Nat) (f : α → β) [DecidableEq β]
    (xs : List α) : List β × Nat :=
  let m := mapTimed kmap f xs
  let d := dedupTimed keq m.1
  (d.1, m.2 + d.2 + 1)

@[simp] theorem mapDedupTimed_value (keq kmap : Nat) (f : α → β) [DecidableEq β]
    (xs : List α) : (mapDedupTimed keq kmap f xs).1 = (xs.map f).dedup := by
  simp [mapDedupTimed]

def mapDedupBudget (keq kmap n : Nat) : Nat :=
  2 + (kmap + 3) * n + dedupBudget keq n

theorem mapDedupTimed_bound (keq kmap : Nat) (f : α → β) [DecidableEq β]
    (xs : List α) :
    (mapDedupTimed keq kmap f xs).2 ≤ mapDedupBudget keq kmap xs.length := by
  have hd := dedupTimed_bound keq (mapTimed kmap f xs).1
  simp only [mapTimed_value, List.length_map] at hd
  simp only [mapDedupTimed, mapTimed_cost, mapTimed_value, mapDedupBudget]
  omega

example : (dedupTimed 1 ([1, 2, 1] : List Nat)) = ([2, 1], 23) := by decide
example : (dedupTimed 1 ([1, 1, 1] : List Nat)) = ([1], 17) := by decide
example : (dedupTimed 1 ([] : List Nat)) = ([], 1) := by decide
example : mapDedupTimed 1 2 (fun _ : Nat => 7) [1, 2, 3] = ([7], 34) := by decide

#print axioms traverseTimed_value
#print axioms traverseTimed_cost
#print axioms traverseTimed_bound
#print axioms mapTimed_value
#print axioms mapTimed_cost
#print axioms filterTimed_value
#print axioms filterTimed_cost
#print axioms appendTimed_value
#print axioms appendTimed_cost
#print axioms mapSinkTimed_value
#print axioms mapSinkTimed_cost
#print axioms containsTimed_value
#print axioms containsTimed_bound
#print axioms dedupTimed_value
#print axioms dedupBudget_mono
#print axioms dedupTimed_bound
#print axioms mapDedupTimed_value
#print axioms mapDedupTimed_bound

end ACGFiniteListCost
