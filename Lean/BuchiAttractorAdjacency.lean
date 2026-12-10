import BuchiAttractorQueueCorrectness

/-!
Adjacency-based preparation for the verified FIFO attractor.

The executable input consists of indexed successor lists and an indexed
subarena mask. It does not search all pairs of vertices or ask Finset
membership questions inside the preparation loops. The old `prepare`
remains available as a reference adapter.

No parser, conversion cost from arbitrary Finsets, or backend running-time
guarantee is asserted by the functional theorems in this file.
-/
namespace BuchiSolver.Worklist

/-- Explicit, duplicate-free, total adjacency input on the existing vertices.
Proof fields do not execute when preparing the tables. -/
structure Adjacency (n : Nat) where
  owner : Vector Bool n
  succ : Vector (List (Fin n)) n
  nodup : ∀ v : Fin n, (succ[v.val]).Nodup
  total : ∀ v : Fin n, ∃ w, w ∈ succ[v.val]

variable {n : Nat}

/-- The existing mathematical arena represented by the adjacency input. -/
def Adjacency.toArena (a : Adjacency n) : FiniteArena n where
  owner v := a.owner[v.val]
  succ v := (a.succ[v.val]).toFinset
  total v := by
    obtain ⟨w, hw⟩ := a.total v
    exact ⟨w, by simpa only [List.mem_toFinset] using hw⟩

/-- A mask denotes a subarena; no closure or nonemptiness is built into it. -/
def maskSet (active : Vector Bool n) : Finset (Fin n) :=
  Finset.univ.filter fun v => active[v.val] = true

@[simp] theorem mem_maskSet (active : Vector Bool n) (v : Fin n) :
    v ∈ maskSet active ↔ active[v.val] = true := by simp [maskSet]

/-- Traverse only the given outgoing row, selecting targets in the mask. -/
def localTargets (a : Adjacency n) (active : Vector Bool n) (v : Fin n) :
    List (Fin n) := a.succ[v.val].filter fun w => active[w.val]

@[simp] theorem mem_localTargets (a : Adjacency n) (active : Vector Bool n)
    (v w : Fin n) :
    w ∈ localTargets a active v ↔ w ∈ a.succ[v.val] ∧ active[w.val] = true := by
  simp [localTargets]

theorem localTargets_nodup (a : Adjacency n) (active : Vector Bool n) (v : Fin n) :
    (localTargets a active v).Nodup := (a.nodup v).filter _

/-- Prepend one source to each target bucket. Updates use bounded array indices. -/
def scatterPred (v : Fin n) : List (Fin n) →
    Vector (List (Fin n)) n → Vector (List (Fin n)) n
  | [], buckets => buckets
  | w :: ws, buckets =>
    scatterPred v ws (buckets.set w.val (v :: buckets[w.val]) w.isLt)

theorem scatterPred_get (v : Fin n) (ws : List (Fin n))
    (buckets : Vector (List (Fin n)) n) (hn : ws.Nodup) (w : Fin n) :
    (scatterPred v ws buckets)[w.val] =
      if w ∈ ws then v :: buckets[w.val] else buckets[w.val] := by
  induction ws generalizing buckets with
  | nil => simp [scatterPred]
  | cons z zs ih =>
    have hz := (List.nodup_cons.mp hn).1
    have hzs := (List.nodup_cons.mp hn).2
    by_cases hw : w = z
    · subst w
      simp [scatterPred, ih _ hzs, hz]
    · have hval : z.val ≠ w.val := fun h => hw (Fin.ext h.symm)
      simp [scatterPred, ih _ hzs, hw, hval]

/-- Source rows are visited once. No predecessor bucket is constructed by
scanning the whole vertex set. Structural recursion also handles n = 0. -/
def predecessorRows (a : Adjacency n) (active : Vector Bool n) :
    List (Fin n) → Vector (List (Fin n)) n
  | [] => Vector.replicate n []
  | v :: vs =>
    let buckets := predecessorRows a active vs
    if active[v.val] = true then
      scatterPred v (localTargets a active v) buckets
    else buckets

/-- Exact bucket contents, not just membership. Source order is preserved. -/
theorem predecessorRows_get (a : Adjacency n) (active : Vector Bool n)
    (vs : List (Fin n)) (w : Fin n) :
    (predecessorRows a active vs)[w.val] =
      vs.filter (fun v => decide
        (active[v.val] = true ∧ w ∈ localTargets a active v)) := by
  induction vs with
  | nil => simp [predecessorRows]
  | cons v vs ih =>
    by_cases hv : active[v.val] = true
    · rw [predecessorRows, if_pos hv,
        scatterPred_get v _ _ (localTargets_nodup a active v) w]
      by_cases hw : w ∈ localTargets a active v
      · simp [ih, hv, hw, -mem_localTargets]
      · simp [ih, hv, hw, -mem_localTargets]
    · simp [predecessorRows, hv, ih]

/-- Degree is populated for ALL vertices, including sources outside K,
matching Data.Realizes. Predecessor buckets contain only internal edges. -/
def prepareAdjacency (a : Adjacency n) (active : Vector Bool n) : Data n where
  owner := a.owner
  pred := predecessorRows a active (List.finRange n)
  degree := Vector.ofFn fun v => (localTargets a active v).length

private theorem list_card_of_nodup (xs : List (Fin n)) (hn : xs.Nodup) :
    xs.toFinset.card = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hn
    have hm : x ∉ xs.toFinset := by simpa using hh.1
    simp [hm, ih hh.2]

/-- The adjacency builder really satisfies the contract of the verified
queue kernel. No totality assumption on the current mask is needed here. -/
theorem prepareAdjacency_realizes (a : Adjacency n) (active : Vector Bool n) :
    (prepareAdjacency a active).Realizes a.toArena (maskSet active) := by
  constructor
  · intro v; rfl
  · intro w
    rw [show (prepareAdjacency a active).pred =
      predecessorRows a active (List.finRange n) from rfl, predecessorRows_get]
    exact (List.nodup_finRange n).filter _
  · intro v w
    simp [prepareAdjacency, predecessorRows_get, Adjacency.toArena,
      and_left_comm, and_comm]
  · intro v
    change (Vector.ofFn (fun v => (localTargets a active v).length))[v.val] = _
    rw [Vector.getElem_ofFn]
    have he : (localTargets a active v).toFinset =
        a.toArena.succ v ∩ maskSet active := by
      ext w
      simp [Adjacency.toArena]
    rw [← he]
    exact (list_card_of_nodup _ (localTargets_nodup a active v)).symm

/-- Executable entry point from adjacency input. The reference arena and
its attractor appear only in the correctness theorem, not in this loop. -/
def attractorAdjacency (a : Adjacency n) (active : Vector Bool n)
    (i : Bool) (U : Finset (Fin n)) : Finset (Fin n) :=
  attractorPrepared (prepareAdjacency a active) i (U ∩ maskSet active)

theorem attractorAdjacency_correct (a : Adjacency n) (active : Vector Bool n)
    (i : Bool) (U : Finset (Fin n)) (hK : TotalOn a.toArena (maskSet active)) :
    attractorAdjacency a active i U = attractor a.toArena (maskSet active) i U := by
  have hnew := attractorPrepared_correct a.toArena (maskSet active)
    (U ∩ maskSet active) i (prepareAdjacency a active)
    (prepareAdjacency_realizes a active) hK Finset.inter_subset_right
  have hold := attractorPrepared_correct a.toArena (maskSet active)
    (U ∩ maskSet active) i (prepare a.toArena (maskSet active))
    (prepare_realizes a.toArena (maskSet active)) hK Finset.inter_subset_right
  exact hnew.trans (hold.symm.trans (attractorQueue_correct a.toArena (maskSet active) i U hK))

namespace AdjacencyRegression

def split : Adjacency 3 where
  owner := #v[false, false, false]
  succ := #v[[1, 2], [1], [1, 2]]
  nodup := by decide
  total := by decide

-- Source 2 is excluded from predecessors, but its local degree is STILL one.
example : (prepareAdjacency split #v[true, true, false]).pred[1] = [0, 1] := by decide
example : (prepareAdjacency split #v[true, true, false]).pred[2] = [] := by decide
example : (prepareAdjacency split #v[true, true, false]).degree = #v[1, 1, 1] := by decide
example : (prepareAdjacency split #v[true, true, true]).pred[1] = [0, 1, 2] := by decide
example : attractorAdjacency split #v[true, true, false] true {1, 2} = {0, 1} := by decide
example : attractorAdjacency split #v[true, true, true] true {1} = {1} := by decide
example : attractorAdjacency split #v[true, true, true] false {1} = Finset.univ := by decide
example : (prepareAdjacency split #v[false, false, false]).degree = #v[0, 0, 0] := by decide

def empty : Adjacency 0 where
  owner := #v[]
  succ := #v[]
  nodup v := Fin.elim0 v
  total v := Fin.elim0 v

example : attractorAdjacency empty #v[] true ∅ = ∅ := by decide

end AdjacencyRegression

#print axioms scatterPred_get
#print axioms predecessorRows_get
#print axioms prepareAdjacency_realizes
#print axioms attractorAdjacency_correct
end BuchiSolver.Worklist
