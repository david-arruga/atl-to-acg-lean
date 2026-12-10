import ACGFiniteGlobalRowsCost

/-!
Packing primitives for the generated arena. Array construction really traverses
its input and pushes each entry; no uncharged List.toArray is used. One push is
assigned an abstract unit price, as are fixed-size records and Nat operations.
This is not a machine/bit-complexity or allocator theorem. Array/list views in
proofs are specifications, not extra traversals executed by the algorithm.

Nat-to-Fin conversion receives an already PROVED bound. It does not assume a
bound for arbitrary input, test and discard targets, or replace invalid indices
with zero/modulo. Callers must discharge the proof from the generated data.
-/
namespace ACGFiniteVectorPackingCost

open ACGFiniteDirectIndexCost.ListIndex

variable {X : Type}

def arrayAccTimed : List X → Array X → Array X × Nat
  | [], acc => (acc, 1)
  | x :: xs, acc =>
      let t := arrayAccTimed xs (acc.push x)
      (t.1, t.2 + 3)

@[simp] theorem arrayAccTimed_value (xs : List X) (acc : Array X) :
    (arrayAccTimed xs acc).1.toList = acc.toList ++ xs := by
  induction xs generalizing acc with
  | nil => simp [arrayAccTimed]
  | cons x xs ih => simp [arrayAccTimed, ih, List.append_assoc]

theorem arrayAccTimed_cost (xs : List X) (acc : Array X) :
    (arrayAccTimed xs acc).2 = 1 + 3 * xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [arrayAccTimed, ih]; omega

/-- The dimension equality is proof-only; no traversal of xs.length occurs in
this body. Allocation starts with an empty array and visits each list entry. -/
def vectorTimed {n : Nat} (xs : List X) (h : xs.length = n) : Vector X n × Nat :=
  let a := arrayAccTimed xs #[]
  (⟨a.1, by
    have hs := congrArg List.length (arrayAccTimed_value xs (#[] : Array X))
    simpa only [Array.length_toList, Array.size_empty, List.length_append,
      List.length_nil, Nat.zero_add, h] using hs⟩, a.2 + 1)

@[simp] theorem vectorTimed_value {n : Nat} (xs : List X) (h : xs.length = n) :
    (vectorTimed xs h).1.toList = xs := by
  simpa [vectorTimed, Vector.toList] using arrayAccTimed_value xs (#[] : Array X)

theorem vectorTimed_cost {n : Nat} (xs : List X) (h : xs.length = n) :
    (vectorTimed xs h).2 = 2 + 3 * xs.length := by
  simp [vectorTimed, arrayAccTimed_cost]; omega

/-- Compute the runtime dimension from the generated list, not by evaluating
ArenaSize's reference enumeration a second time. -/
def lengthTimed : List X → Nat × Nat
  | [] => (0, 1)
  | _ :: xs =>
      let t := lengthTimed xs
      (t.1 + 1, t.2 + 3)

@[simp] theorem lengthTimed_value (xs : List X) : (lengthTimed xs).1 = xs.length := by
  induction xs <;> simp_all [lengthTimed]

theorem lengthTimed_cost (xs : List X) : (lengthTimed xs).2 = 1 + 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lengthTimed, ih]; omega

/-- A real traversal converting only the stored index values. -/
def finRowTimed (n : Nat) : (xs : List Nat) → (∀ j ∈ xs, j < n) → List (Fin n) × Nat
  | [], _ => ([], 1)
  | x :: xs, h =>
      let t := finRowTimed n xs (fun j hj => h j (List.mem_cons_of_mem x hj))
      (⟨x, h x (by simp)⟩ :: t.1, t.2 + 3)

@[simp] theorem finRowTimed_value (n : Nat) (xs : List Nat) (h : ∀ j ∈ xs, j < n) :
    (finRowTimed n xs h).1.map Fin.val = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [finRowTimed, ih]

theorem finRowTimed_length (n : Nat) (xs : List Nat) (h : ∀ j ∈ xs, j < n) :
    (finRowTimed n xs h).1.length = xs.length := by
  simpa only [List.length_map] using congrArg List.length (finRowTimed_value n xs h)

theorem finRowTimed_cost (n : Nat) (xs : List Nat) (h : ∀ j ∈ xs, j < n) :
    (finRowTimed n xs h).2 = 1 + 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [finRowTimed, ih]; omega

/-- Injectivity is proved once; no validation or comparison runs in conversion. -/
theorem finList_eq_of_vals {n : Nat} (xs ys : List (Fin n))
    (h : xs.map Fin.val = ys.map Fin.val) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simpa using h
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          have hh := List.cons.inj h
          have he : x = y := Fin.ext hh.1
          exact congrArg₂ List.cons he (ih ys hh.2)

theorem finRowTimed_roundtrip {n : Nat} (xs : List (Fin n))
    (h : ∀ j ∈ xs.map Fin.val, j < n) :
    (finRowTimed n (xs.map Fin.val) h).1 = xs :=
  finList_eq_of_vals _ _ (finRowTimed_value n _ h)

def finRowsTimed (n : Nat) : (rows : List (List Nat)) →
    (∀ xs ∈ rows, ∀ j ∈ xs, j < n) → List (List (Fin n)) × Nat
  | [], _ => ([], 1)
  | xs :: xss, h =>
      let r := finRowTimed n xs (h xs (by simp))
      let t := finRowsTimed n xss (fun ys hy => h ys (List.mem_cons_of_mem xs hy))
      (r.1 :: t.1, r.2 + t.2 + 3)

@[simp] theorem finRowsTimed_value (n : Nat) (rows : List (List Nat))
    (h : ∀ xs ∈ rows, ∀ j ∈ xs, j < n) :
    (finRowsTimed n rows h).1.map (List.map Fin.val) = rows := by
  induction rows with
  | nil => rfl
  | cons xs xss ih => simp [finRowsTimed, ih]

theorem finRowsTimed_length (n : Nat) (rows : List (List Nat))
    (h : ∀ xs ∈ rows, ∀ j ∈ xs, j < n) :
    (finRowsTimed n rows h).1.length = rows.length := by
  simpa only [List.length_map] using congrArg List.length (finRowsTimed_value n rows h)

theorem finRowsTimed_cost (n : Nat) (rows : List (List Nat))
    (h : ∀ xs ∈ rows, ∀ j ∈ xs, j < n) :
    (finRowsTimed n rows h).2 = 1 + 4 * rows.length + 3 * rowMass rows := by
  induction rows with
  | nil => rfl
  | cons xs xss ih =>
      simp only [finRowsTimed, finRowTimed_cost, ih, rowMass, List.length_cons]
      ring

theorem finRowsTimed_roundtrip {n : Nat} (rows : List (List (Fin n)))
    (h : ∀ xs ∈ rows.map (List.map Fin.val), ∀ j ∈ xs, j < n) :
    (finRowsTimed n (rows.map (List.map Fin.val)) h).1 = rows := by
  induction rows with
  | nil => rfl
  | cons xs xss ih => simp [finRowsTimed, finRowTimed_roundtrip, ih]

example : (vectorTimed ([4, 1, 4] : List Nat) rfl).1.toList = [4, 1, 4] := by decide
example : (vectorTimed ([4, 1, 4] : List Nat) rfl).2 = 11 := by decide
example : (finRowsTimed 3 [[2, 0], [1]] (by simp)).2 = 18 := by decide

#print axioms arrayAccTimed_value
#print axioms arrayAccTimed_cost
#print axioms vectorTimed_value
#print axioms vectorTimed_cost
#print axioms lengthTimed_value
#print axioms lengthTimed_cost
#print axioms finRowTimed_value
#print axioms finRowTimed_length
#print axioms finRowTimed_cost
#print axioms finList_eq_of_vals
#print axioms finRowTimed_roundtrip
#print axioms finRowsTimed_value
#print axioms finRowsTimed_length
#print axioms finRowsTimed_cost
#print axioms finRowsTimed_roundtrip

end ACGFiniteVectorPackingCost
