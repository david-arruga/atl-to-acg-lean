import BuchiAttractorIndexed
import BuchiAttractorAdjacencyCost
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Explicit abstract work of the EXISTING FIFO loop.

Indexed reads/writes, bounded comparisons, natural arithmetic, and elementary
list/record operations have unit budgets. Branch budgets below are explicit
conservative constants, not measured machine instructions. Reverse traversals
are charged linearly, then amortized by twice the rear-list length.

The instrumented routines erase to the production routines. Their own cost
bookkeeping is not the work being measured. Backend copying, allocation in
bytes, stack/GC and bit-complexity remain outside this abstract model.
-/
namespace BuchiSolver.Worklist.QueueCost

variable {n : Nat}

/-- Tail-recursive reversal: one final case; case plus cons per element. -/
def reverseTimed {α : Type} : List α → List α → List α × Nat
  | [], acc => (acc, 1)
  | v :: vs, acc =>
    let t := reverseTimed vs (v :: acc)
    (t.1, t.2 + 2)

theorem reverseTimed_value {α : Type} (xs acc : List α) :
    (reverseTimed xs acc).1 = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [reverseTimed]
  | cons v vs ih => simp [reverseTimed, ih, List.reverse_cons, List.append_assoc]

theorem reverseTimed_cost {α : Type} (xs acc : List α) :
    (reverseTimed xs acc).2 = 1 + 2 * xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons v vs ih => simp [reverseTimed, ih, Nat.mul_add, Nat.add_assoc]

/-- Reversing the rear is charged, including when it is empty. -/
def popTimed {α : Type} (q : Queue α) : Option (α × Queue α) × Nat :=
  match q.front with
  | v :: vs => (some (v, ⟨vs, q.rear⟩), 3)
  | [] =>
    let r := reverseTimed q.rear []
    (match r.1 with
      | [] => none
      | v :: vs => some (v, ⟨vs, []⟩), r.2 + 3)

theorem popTimed_value {α : Type} (q : Queue α) : (popTimed q).1 = q.pop := by
  rcases q with ⟨f, r⟩
  cases f with
  | nil =>
    cases h : r.reverse <;> simp [popTimed, Queue.pop, reverseTimed_value, h]
  | cons v vs => rfl

theorem popTimed_bound {α : Type} (q : Queue α) :
    (popTimed q).2 ≤ 4 + 2 * q.rear.length := by
  rcases q with ⟨f, r⟩
  cases f <;> simp [popTimed, reverseTimed_cost] <;> omega

/-- Potential pays for occasional reversal; no constant worst-case pop is assumed. -/
theorem popTimed_potential {α : Type} (q tail : Queue α) (v : α)
    (h : q.pop = some (v, tail)) :
    (popTimed q).2 + 2 * tail.rear.length ≤ 4 + 2 * q.rear.length := by
  rcases q with ⟨f, r⟩
  cases f with
  | nil =>
    simp only [Queue.pop] at h
    cases he : r.reverse with
    | nil => simp [he] at h
    | cons w ws =>
      simp only [he] at h
      cases h
      simp [popTimed, reverseTimed_cost] <;> omega
  | cons w ws =>
    simp only [Queue.pop] at h
    cases h
    simp [popTimed]

def decrementTimed : List (Fin n) → Vector Nat n → Vector Nat n × Nat
  | [], a => (a, 1)
  | v :: vs, a =>
    let t := decrementTimed vs (a.set v.val (a[v.val] - 1) v.isLt)
    (t.1, t.2 + 4)

theorem decrementTimed_value (vs : List (Fin n)) (a : Vector Nat n) :
    (decrementTimed vs a).1 = decrementMany vs a := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => simp [decrementTimed, decrementMany, ih]

theorem decrementTimed_cost (vs : List (Fin n)) (a : Vector Nat n) :
    (decrementTimed vs a).2 = 1 + 4 * vs.length := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => simp [decrementTimed, ih, Nat.mul_add, Nat.add_assoc]

def markTimed : List (Fin n) → Vector Bool n → Vector Bool n × Nat
  | [], a => (a, 1)
  | v :: vs, a =>
    let t := markTimed vs (a.set v.val true v.isLt)
    (t.1, t.2 + 3)

theorem markTimed_value (vs : List (Fin n)) (a : Vector Bool n) :
    (markTimed vs a).1 = markMany vs a := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => simp [markTimed, markMany, ih]

theorem markTimed_cost (vs : List (Fin n)) (a : Vector Bool n) :
    (markTimed vs a).2 = 1 + 3 * vs.length := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => simp [markTimed, ih, Nat.mul_add, Nat.add_assoc]

/-- Ten units budget the case, indexed tests and Boolean combination;
a retained item additionally charges its list constructor. -/
def selectTimed (d : Data n) (i : Bool) (flags : Vector Bool n)
    (c : Vector Nat n) : List (Fin n) → List (Fin n) × Nat
  | [] => ([], 1)
  | v :: vs =>
    let t := selectTimed d i flags c vs
    if flags[v.val] ≠ true ∧ (d.owner[v.val] = i ∨ c[v.val] = 0) then
      (v :: t.1, t.2 + 11)
    else (t.1, t.2 + 10)

theorem selectTimed_value (d : Data n) (i : Bool) (flags : Vector Bool n)
    (c : Vector Nat n) (vs : List (Fin n)) :
    (selectTimed d i flags c vs).1 = vs.filter (fun v => decide
      (flags[v.val] ≠ true ∧ (d.owner[v.val] = i ∨ c[v.val] = 0))) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases hf : flags[v.val] <;>
      by_cases ho : d.owner[v.val] = i <;>
      by_cases hc : c[v.val] = 0 <;>
      simp [selectTimed, ih, hf, ho, hc]

theorem selectTimed_bounds (d : Data n) (i : Bool) (flags : Vector Bool n)
    (c : Vector Nat n) (vs : List (Fin n)) :
    (selectTimed d i flags c vs).1.length ≤ vs.length ∧
      (selectTimed d i flags c vs).2 ≤ 1 + 11 * vs.length := by
  induction vs with
  | nil => simp [selectTimed]
  | cons v vs ih =>
    by_cases h : flags[v.val] ≠ true ∧ (d.owner[v.val] = i ∨ c[v.val] = 0)
    · simp only [selectTimed, if_pos h, List.length_cons]
      constructor <;> omega
    · simp only [selectTimed, if_neg h, List.length_cons]
      constructor <;> omega

def pushListTimed {α : Type} (q : Queue α) : List α → Queue α × Nat
  | [] => (q, 1)
  | v :: vs =>
    let t := pushListTimed (q.push v) vs
    (t.1, t.2 + 3)

theorem pushListTimed_value {α : Type} (q : Queue α) (vs : List α) :
    (pushListTimed q vs).1 = q.pushList vs := by
  induction vs generalizing q with
  | nil => rfl
  | cons v vs ih => simp [pushListTimed, Queue.pushList, ih]

theorem pushListTimed_cost {α : Type} (q : Queue α) (vs : List α) :
    (pushListTimed q vs).2 = 1 + 3 * vs.length := by
  induction vs generalizing q with
  | nil => rfl
  | cons v vs ih => simp [pushListTimed, ih, Nat.mul_add, Nat.add_assoc]

theorem rear_pushList {α : Type} (q : Queue α) (vs : List α) :
    (q.pushList vs).rear.length = q.rear.length + vs.length := by
  induction vs generalizing q with
  | nil => simp [Queue.pushList]
  | cons v vs ih =>
    simp only [Queue.pushList, ih, Queue.push, List.length_cons]
    omega

/-- Same two predecessor passes, marking and enqueueing as advance.
The overhead six charges table/record accesses and assembly. -/
def advanceTimed (d : Data n) (i : Bool) (s : State n) (w : Fin n)
    (tail : Queue (Fin n)) : State n × Nat :=
  let c := decrementTimed d.pred[w.val] s.left
  let added := selectTimed d i s.flags c.1 d.pred[w.val]
  let marked := markTimed added.1 s.flags
  let q := pushListTimed tail added.1
  (⟨marked.1, c.1, q.1⟩, c.2 + added.2 + marked.2 + q.2 + 6)

theorem advanceTimed_value (d : Data n) (i : Bool) (s : State n) (w : Fin n)
    (tail : Queue (Fin n)) :
    (advanceTimed d i s w tail).1 = advance d i s w tail := by
  simp [advanceTimed, advance, decrementTimed_value, selectTimed_value,
    markTimed_value, pushListTimed_value]

/-- Includes the potential of newly enqueued vertices, charged to this row. -/
theorem advanceTimed_potential (d : Data n) (i : Bool) (s : State n) (w : Fin n)
    (tail : Queue (Fin n)) :
    (advanceTimed d i s w tail).2 +
      2 * (advance d i s w tail).todo.rear.length ≤
        10 + 30 * d.pred[w.val].length + 2 * tail.rear.length := by
  have hb := selectTimed_bounds d i s.flags
    (decrementMany d.pred[w.val] s.left) d.pred[w.val]
  have hq : (advance d i s w tail).todo.rear.length =
      tail.rear.length +
        (selectTimed d i s.flags (decrementMany d.pred[w.val] s.left) d.pred[w.val]).1.length := by
    simp [advance, rear_pushList, selectTimed_value]
  simp only [advanceTimed, decrementTimed_cost, decrementTimed_value,
    markTimed_cost, pushListTimed_cost]
  rw [hq]
  omega

/-- Work instrumentation follows the same fuel and same actual states. -/
def runTimed (d : Data n) (i : Bool) : Nat → State n → State n × Nat
  | 0, s => (s, 1)
  | fuel + 1, s =>
    let p := popTimed s.todo
    match p.1 with
    | none => (s, p.2 + 1)
    | some (w, tail) =>
      let a := advanceTimed d i s w tail
      let t := runTimed d i fuel a.1
      (t.1, p.2 + a.2 + t.2 + 2)

theorem runTimed_value (d : Data n) (i : Bool) (fuel : Nat) (s : State n) :
    (runTimed d i fuel s).1 = run d i fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases hp : s.todo.pop with
    | none => simp [runTimed, popTimed_value, hp, run]
    | some pair =>
      rcases pair with ⟨w, tail⟩
      simp [runTimed, popTimed_value, hp, ih, advanceTimed_value, run]

#print axioms reverseTimed_value
#print axioms reverseTimed_cost
#print axioms popTimed_value
#print axioms popTimed_potential
#print axioms decrementTimed_value
#print axioms markTimed_value
#print axioms selectTimed_value
#print axioms selectTimed_bounds
#print axioms pushListTimed_value
#print axioms advanceTimed_value
#print axioms advanceTimed_potential
#print axioms runTimed_value
end BuchiSolver.Worklist.QueueCost
