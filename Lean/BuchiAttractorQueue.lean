import BuchiSolver
import Init.Data.Vector.Lemmas
import Init.Data.Vector.OfFn
import Mathlib.Data.List.FinRange

/-!
Executable FIFO/counter attractor kernel, with indexed arrays.

The preparation routine below is a simple finite scan, NOT a linear-time
adjacency builder. Functional correctness and preparation cost are separate.
The core processes only the predecessor list of each dequeued vertex.
It decrements counters even for already marked vertices (an irrelevant
extra update compared with the thesis); marking/enqueueing is still once.
The counter invariant therefore holds for ALL vertices of the subarena.
-/
namespace BuchiSolver.Worklist

structure Queue (α : Type) where
  front : List α
  rear : List α
  deriving Repr

def Queue.view {α : Type} (q : Queue α) : List α := q.front ++ q.rear.reverse

def Queue.push {α : Type} (q : Queue α) (v : α) : Queue α :=
  ⟨q.front, v :: q.rear⟩

def Queue.pushList {α : Type} (q : Queue α) : List α → Queue α
  | [] => q
  | v :: vs => (q.push v).pushList vs

def Queue.pop {α : Type} (q : Queue α) : Option (α × Queue α) :=
  match q.front with
  | v :: vs => some (v, ⟨vs, q.rear⟩)
  | [] => match q.rear.reverse with
    | [] => none
    | v :: vs => some (v, ⟨vs, []⟩)

@[simp] theorem Queue.view_push {α : Type} (q : Queue α) (v : α) :
    (q.push v).view = q.view ++ [v] := by
  simp [push, view, List.append_assoc]

@[simp] theorem Queue.view_pushList {α : Type} (q : Queue α) (vs : List α) :
    (q.pushList vs).view = q.view ++ vs := by
  induction vs generalizing q with
  | nil => simp [pushList]
  | cons v vs ih => simp [pushList, ih, List.append_assoc]

theorem Queue.pop_some {α : Type} (q tail : Queue α) (v : α)
    (h : q.pop = some (v, tail)) : q.view = v :: tail.view := by
  rcases q with ⟨front, rear⟩
  cases front with
  | nil =>
    simp only [pop] at h
    split at h
    · contradiction
    · rename_i w ws he
      cases h
      simp [view, he]
  | cons w ws =>
    simp only [pop] at h
    cases h
    rfl

theorem Queue.pop_none {α : Type} (q : Queue α)
    (h : q.pop = none) : q.view = [] := by
  rcases q with ⟨front, rear⟩
  cases front with
  | nil =>
    simp only [pop] at h
    split at h
    · rename_i he
      simp [view, he]
    · contradiction
  | cons w ws => simp [pop] at h

variable {n : Nat}

/-- A canonical list used only in preparation and initial target enumeration. -/
def vertices (K : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∈ K))

@[simp] theorem mem_vertices (K : Finset (Fin n)) (v : Fin n) :
    v ∈ vertices K ↔ v ∈ K := by simp [vertices]

theorem vertices_nodup (K : Finset (Fin n)) : (vertices K).Nodup :=
  (List.nodup_finRange n).filter _

structure Data (n : Nat) where
  owner : Vector Bool n
  pred : Vector (List (Fin n)) n
  degree : Vector Nat n

/-- This contract is proved for prepare, not assumed about arbitrary tables. -/
structure Data.Realizes (d : Data n) (G : FiniteArena n)
    (K : Finset (Fin n)) : Prop where
  owner : ∀ v : Fin n, d.owner[v.val] = G.owner v
  pred_nodup : ∀ w : Fin n, (d.pred[w.val]).Nodup
  pred_mem : ∀ v w : Fin n,
    v ∈ d.pred[w.val] ↔ v ∈ K ∧ w ∈ K ∧ w ∈ G.succ v
  degree : ∀ v : Fin n, d.degree[v.val] = (G.succ v ∩ K).card

/-- Materialize all tables once. This deliberately simple adapter scans
finite vertex pairs; NO linear preparation bound is claimed. -/
def prepare (G : FiniteArena n) (K : Finset (Fin n)) : Data n where
  owner := Vector.ofFn G.owner
  pred := Vector.ofFn fun w => (vertices K).filter
    (fun v => decide (w ∈ K ∧ w ∈ G.succ v))
  degree := Vector.ofFn fun v => (G.succ v ∩ K).card

theorem prepare_realizes (G : FiniteArena n) (K : Finset (Fin n)) :
    (prepare G K).Realizes G K := by
  constructor
  · intro v; simp [prepare]
  · intro w
    simpa only [prepare, Vector.getElem_ofFn] using
      (vertices_nodup K).filter (fun v => decide (w ∈ K ∧ w ∈ G.succ v))
  · intro v w; simp [prepare]
  · intro v; simp [prepare]

/-- Explicit array writes, one for each predecessor-list entry. -/
def decrementMany : List (Fin n) → Vector Nat n → Vector Nat n
  | [], a => a
  | v :: vs, a => decrementMany vs (a.set v.val (a[v.val] - 1) v.isLt)

theorem decrementMany_get (vs : List (Fin n)) (a : Vector Nat n)
    (hn : vs.Nodup) (v : Fin n) :
    (decrementMany vs a)[v.val] = if v ∈ vs then a[v.val] - 1 else a[v.val] := by
  induction vs generalizing a with
  | nil => simp [decrementMany]
  | cons w ws ih =>
    have hw := (List.nodup_cons.mp hn).1
    have hws := (List.nodup_cons.mp hn).2
    by_cases hv : v = w
    · subst v
      simp [decrementMany, ih _ hws, hw]
    · have hval : v.val ≠ w.val := fun h => hv (Fin.ext h)
      have hval' : w.val ≠ v.val := Ne.symm hval
      simp [decrementMany, ih _ hws, hv, hval, hval']

def markMany : List (Fin n) → Vector Bool n → Vector Bool n
  | [], a => a
  | v :: vs, a => markMany vs (a.set v.val true v.isLt)

theorem markMany_get (vs : List (Fin n)) (a : Vector Bool n) (v : Fin n) :
    (markMany vs a)[v.val] = true ↔ a[v.val] = true ∨ v ∈ vs := by
  induction vs generalizing a with
  | nil => simp [markMany]
  | cons w ws ih =>
    by_cases hv : v = w
    · subst v; simp [markMany, ih]
    · have hval : v.val ≠ w.val := fun h => hv (Fin.ext h)
      have hval' : w.val ≠ v.val := Ne.symm hval
      simp [markMany, ih, hv, hval, hval']

structure State (n : Nat) where
  flags : Vector Bool n
  left : Vector Nat n
  todo : Queue (Fin n)

def marked (s : State n) : Finset (Fin n) :=
  Finset.univ.filter fun v => s.flags[v.val] = true

@[simp] theorem mem_marked (s : State n) (v : Fin n) :
    v ∈ marked s ↔ s.flags[v.val] = true := by simp [marked]

def countsAfter (d : Data n) (s : State n) (w : Fin n) : Vector Nat n :=
  decrementMany d.pred[w.val] s.left

def fresh (d : Data n) (i : Bool) (s : State n) (w : Fin n) : List (Fin n) :=
  let c := countsAfter d s w
  d.pred[w.val].filter fun v => decide
    (s.flags[v.val] ≠ true ∧ (d.owner[v.val] = i ∨ c[v.val] = 0))

/-- One queue iteration. The decremented table is shared with the filter;
there is no recomputation of successor-set cardinalities in this loop. -/
def advance (d : Data n) (i : Bool) (s : State n) (w : Fin n)
    (tail : Queue (Fin n)) : State n :=
  let c := decrementMany d.pred[w.val] s.left
  let added := d.pred[w.val].filter fun v => decide
    (s.flags[v.val] ≠ true ∧ (d.owner[v.val] = i ∨ c[v.val] = 0))
  ⟨markMany added s.flags, c, tail.pushList added⟩

theorem fresh_mem (d : Data n) (i : Bool) (s : State n) (w v : Fin n) :
    v ∈ fresh d i s w ↔ v ∈ d.pred[w.val] ∧ v ∉ marked s ∧
      (d.owner[v.val] = i ∨ (countsAfter d s w)[v.val] = 0) := by
  simp [fresh]

theorem advance_marked (d : Data n) (i : Bool) (s : State n) (w : Fin n)
    (tail : Queue (Fin n)) :
    marked (advance d i s w tail) = marked s ∪ (fresh d i s w).toFinset := by
  ext v
  simp [advance, marked, markMany_get, fresh, countsAfter]

theorem advance_left (d : Data n) (i : Bool) (s : State n) (w : Fin n)
    (tail : Queue (Fin n)) : (advance d i s w tail).left = countsAfter d s w := rfl

theorem advance_view (d : Data n) (i : Bool) (s : State n) (w : Fin n)
    (tail : Queue (Fin n)) :
    (advance d i s w tail).todo.view = tail.view ++ fresh d i s w := by
  exact Queue.view_pushList tail (fresh d i s w)

def initial (d : Data n) (U : Finset (Fin n)) : State n :=
  ⟨Vector.ofFn (fun v => decide (v ∈ U)), d.degree, ⟨vertices U, []⟩⟩

@[simp] theorem marked_initial (d : Data n) (U : Finset (Fin n)) :
    marked (initial d U) = U := by
  ext v
  simp [marked, initial]

/-- The finite bound is n dequeues. The correctness module proves that a
valid initial state drains within this bound, so fuel never truncates work. -/
def run (d : Data n) (i : Bool) : Nat → State n → State n
  | 0, s => s
  | fuel + 1, s => match s.todo.pop with
    | none => s
    | some (w, tail) => run d i fuel (advance d i s w tail)

def attractorPrepared (d : Data n) (i : Bool) (U : Finset (Fin n)) :
    Finset (Fin n) := marked (run d i n (initial d U))

/-- Effective adapter from the existing arena; targets outside K are ignored,
exactly as in BuchiSolver.attractor. Its contract requires TotalOn G K. -/
def attractorQueue (G : FiniteArena n) (K : Finset (Fin n)) (i : Bool)
    (U : Finset (Fin n)) : Finset (Fin n) :=
  attractorPrepared (prepare G K) i (U ∩ K)

#print axioms prepare_realizes
#print axioms decrementMany_get
#print axioms markMany_get
#print axioms advance_marked
end BuchiSolver.Worklist
