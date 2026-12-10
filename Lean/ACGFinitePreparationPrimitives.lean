import ACGFinitePreparedRowsCost

/-!
Actual list traversals used by input preparation. Counters charge an abstract
source-operation model, not machine runtime. Callback charges are explicit.
No previously generated list is returned as if its construction were free.
-/
namespace ACGFinitePreparationPrimitives

open ACGFiniteListCost
variable {α β : Type}

/-- Callback, recursive traversal and the append traversal are all charged. -/
def flatMapTimed (f : α → List β × Nat) : List α → List β × Nat
  | [] => ([], 1)
  | x :: xs =>
      let a := f x
      let t := flatMapTimed f xs
      let b := appendTimed a.1 t.1
      (b.1, a.2 + t.2 + b.2 + 3)

@[simp] theorem flatMapTimed_value (f : α → List β × Nat) (xs : List α) :
    (flatMapTimed f xs).1 = xs.flatMap (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flatMapTimed, ih]

theorem flatMapTimed_bound (f : α → List β × Nat) (a b : Nat) (xs : List α)
    (hc : ∀ x ∈ xs, (f x).2 ≤ a) (hl : ∀ x ∈ xs, (f x).1.length ≤ b) :
    (flatMapTimed f xs).2 ≤ 1 + (a + 3 * b + 4) * xs.length := by
  induction xs with
  | nil => simp [flatMapTimed]
  | cons x xs ih =>
      have hx := hc x (by simp)
      have lx := hl x (by simp)
      have ht := ih (fun y hy => hc y (by simp [hy]))
        (fun y hy => hl y (by simp [hy]))
      simp only [flatMapTimed, appendTimed_cost, List.length_cons,
        Nat.mul_add, Nat.mul_one]
      omega

/-- Unlike filterTimed, the predicate supplies its own measured traversal. -/
def filterWithTimed (f : α → Bool × Nat) : List α → List α × Nat
  | [] => ([], 1)
  | x :: xs =>
      let b := f x
      let t := filterWithTimed f xs
      ((if b.1 then x :: t.1 else t.1), b.2 + t.2 + 4)

@[simp] theorem filterWithTimed_value (f : α → Bool × Nat) (xs : List α) :
    (filterWithTimed f xs).1 = xs.filter (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases h : (f x).1 <;> simp [filterWithTimed, h, ih]

theorem filterWithTimed_bound (f : α → Bool × Nat) (k : Nat) (xs : List α)
    (h : ∀ x ∈ xs, (f x).2 ≤ k) :
    (filterWithTimed f xs).2 ≤ 1 + (k + 4) * xs.length := by
  induction xs with
  | nil => simp [filterWithTimed]
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [filterWithTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- All entries are visited, including after a false predicate. The charge k
is for a predicate query. This is intentionally not a short-circuit algorithm. -/
def allTimed (k : Nat) (test : α → Bool) : List α → Bool × Nat
  | [] => (true, 1)
  | x :: xs =>
      let b := test x
      let t := allTimed k test xs
      (b && t.1, t.2 + k + 3)

@[simp] theorem allTimed_value (k : Nat) (test : α → Bool) (xs : List α) :
    (allTimed k test xs).1 = xs.all test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [allTimed, ih]

theorem allTimed_cost (k : Nat) (test : α → Bool) (xs : List α) :
    (allTimed k test xs).2 = 1 + (k + 3) * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [allTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Tail construction of the ascending prefix [0,...,m-1] in Fin n. Neither
List.finRange nor a completed enumeration is used in the executable body. -/
def rangeAccTimed (n : Nat) : (m : Nat) → m ≤ n → List (Fin n) → List (Fin n) × Nat
  | 0, _, acc => (acc, 1)
  | m + 1, h, acc =>
      let t := rangeAccTimed n m (by omega) (⟨m, by omega⟩ :: acc)
      (t.1, t.2 + 3)

theorem rangeAccTimed_value (n m : Nat) (h : m ≤ n) (acc : List (Fin n)) :
    (rangeAccTimed n m h acc).1 =
      (List.finRange m).map (fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ : Fin n)) ++ acc := by
  induction m generalizing acc with
  | zero => simp [rangeAccTimed]
  | succ m ih =>
      simp only [rangeAccTimed, ih, List.finRange_succ_last, List.map_append,
        List.map_map, List.map_singleton, List.append_assoc, List.singleton_append]
      rfl

theorem rangeAccTimed_cost (n m : Nat) (h : m ≤ n) (acc : List (Fin n)) :
    (rangeAccTimed n m h acc).2 = 1 + 3 * m := by
  induction m generalizing acc with
  | zero => rfl
  | succ m ih => simp [rangeAccTimed, ih]; omega

def finRangeTimed (n : Nat) : List (Fin n) × Nat :=
  rangeAccTimed n n (Nat.le_refl n) []

@[simp] theorem finRangeTimed_value (n : Nat) :
    (finRangeTimed n).1 = List.finRange n := by
  simpa [finRangeTimed] using rangeAccTimed_value n n (Nat.le_refl n) []

theorem finRangeTimed_cost (n : Nat) : (finRangeTimed n).2 = 1 + 3 * n :=
  rangeAccTimed_cost n n (Nat.le_refl n) []

example : (finRangeTimed 3).1.map Fin.val = [0, 1, 2] := by decide
example : (finRangeTimed 3).2 = 10 := by decide
example : allTimed 2 (fun n : Nat => n < 2) [0, 3, 1] = (false, 16) := by decide

#print axioms flatMapTimed_value
#print axioms flatMapTimed_bound
#print axioms filterWithTimed_value
#print axioms filterWithTimed_bound
#print axioms allTimed_value
#print axioms allTimed_cost
#print axioms rangeAccTimed_value
#print axioms rangeAccTimed_cost
#print axioms finRangeTimed_value
#print axioms finRangeTimed_cost

end ACGFinitePreparationPrimitives
