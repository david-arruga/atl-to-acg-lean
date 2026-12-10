import BuchiAttractorQueueCost

/-!
Amortized abstract work of the complete indexed attractor.

Every queue head is new by the existing semantic invariant. A ghost sum of
unprocessed predecessor-row lengths pays for edge scans; twice the FIFO rear
length pays for reversals. Neither ghost sum is computed by the algorithm.

Preparation, indexed target intersection, queue initialization and returning
the Boolean result vector are charged. Converting the result to a Finset,
constructing adjacency input/masks, the full Büchi elimination and backend
machine costs are NOT included. The old Finset entry points are unchanged.
-/
namespace BuchiSolver.Worklist.QueueCost

open scoped BigOperators
variable {n : Nat}

/-- Ghost total of bucket lengths, not an executable preprocessing step. -/
def bucketMass (b : Vector (List (Fin n)) n) : Nat :=
  ∑ w : Fin n, b[w.val].length

def pendingMass (d : Data n) (P : Finset (Fin n)) : Nat :=
  ∑ w ∈ (Finset.univ \ P), d.pred[w.val].length

theorem pendingMass_insert (d : Data n) (P : Finset (Fin n)) (w : Fin n)
    (hw : w ∉ P) :
    pendingMass d P = d.pred[w.val].length + pendingMass d (insert w P) := by
  have he : Finset.univ \ P = insert w (Finset.univ \ insert w P) := by
    ext v
    by_cases hv : v = w
    · subst v; simp [hw]
    · simp [hv]
  unfold pendingMass
  rw [he, Finset.sum_insert (by simp)]

/-- Each scatter cons adds one to total bucket length, even without nodup. -/
theorem bucketMass_set (b : Vector (List (Fin n)) n) (v w : Fin n) :
    bucketMass (b.set w.val (v :: b[w.val]) w.isLt) = bucketMass b + 1 := by
  have hsingle : (∑ z : Fin n, if z = w then (1 : Nat) else 0) = 1 := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro z _ hz
      simp [hz]
    · intro hw
      exact False.elim (hw (Finset.mem_univ w))
  unfold bucketMass
  calc
    (∑ z : Fin n, ((b.set w.val (v :: b[w.val]) w.isLt)[z.val]).length) =
        ∑ z : Fin n, (b[z.val].length + if z = w then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z = w
      · subst z; simp
      · have hval : w.val ≠ z.val := fun h => hz (Fin.ext h.symm)
        simp [hz, hval]
    _ = _ := by rw [Finset.sum_add_distrib, hsingle]

theorem scatterPred_mass (v : Fin n) (ws : List (Fin n))
    (b : Vector (List (Fin n)) n) :
    bucketMass (scatterPred v ws b) = bucketMass b + ws.length := by
  induction ws generalizing b with
  | nil => simp [scatterPred]
  | cons w ws ih =>
    rw [scatterPred, ih, bucketMass_set]
    simp [Nat.add_assoc, Nat.add_comm]

/-- No more bucket entries than input adjacency entries are constructed. -/
theorem predecessorRows_mass (a : Adjacency n) (active : Vector Bool n)
    (vs : List (Fin n)) :
    bucketMass (predecessorRows a active vs) ≤ AdjacencyCost.rowEntries a vs := by
  induction vs with
  | nil => simp [predecessorRows, bucketMass, AdjacencyCost.rowEntries]
  | cons v vs ih =>
    have hl := (AdjacencyCost.filterTimed_bounds active a.succ[v.val]).1
    rw [AdjacencyCost.filterTimed_value] at hl
    change (localTargets a active v).length ≤ a.succ[v.val].length at hl
    by_cases hv : active[v.val] = true
    · simp only [predecessorRows, if_pos hv, scatterPred_mass, AdjacencyCost.rowEntries]
      omega
    · simp only [predecessorRows, if_neg hv, AdjacencyCost.rowEntries]
      omega

theorem prepareAdjacency_mass (a : Adjacency n) (active : Vector Bool n) :
    bucketMass (prepareAdjacency a active).pred ≤ AdjacencyCost.edgeCount a :=
  predecessorRows_mass a active (List.finRange n)

/-- Bound valid for any fuel and every state satisfying the invariant.
Queue emptiness/correctness still follows from the separate run_spec theorem. -/
theorem runTimed_bound (G : FiniteArena n) (K U : Finset (Fin n)) (i : Bool)
    (d : Data n) (hd : d.Realizes G K) (hU : U ⊆ K) (fuel : Nat)
    (s : State n) (P : Finset (Fin n)) (h : Inv G K U i s P) :
    (runTimed d i fuel s).2 ≤
      5 + 20 * (n - P.card) + 30 * pendingMass d P + 2 * s.todo.rear.length := by
  induction fuel generalizing s P with
  | zero => simp only [runTimed]; omega
  | succ fuel ih =>
    cases hp : s.todo.pop with
    | none =>
      have hb := popTimed_bound s.todo
      simp only [runTimed, popTimed_value, hp]
      omega
    | some pair =>
      rcases pair with ⟨w, tail⟩
      have hq := Queue.pop_some s.todo tail w hp
      have hw := (tail_spec G K U P i s h w tail hq).2.1
      have hc := processed_card_lt P w hw
      have hins : (insert w P).card = P.card + 1 := by simp [hw]
      have hm := pendingMass_insert d P w hw
      have ha := advance_inv G K U P i d hd hU s h w tail hq
      have hb := ih (advance d i s w tail) (insert w P) ha
      have hpop := popTimed_potential s.todo tail w hp
      have hstep := advanceTimed_potential d i s w tail
      simp only [runTimed, popTimed_value, hp, advanceTimed_value]
      omega

theorem runMaskTimed_bound (G : FiniteArena n) (K : Finset (Fin n))
    (target : Vector Bool n) (i : Bool) (d : Data n) (hd : d.Realizes G K)
    (hK : TotalOn G K) (hU : maskSet target ⊆ K) :
    (runTimed d i n (initialMask d target)).2 ≤ 5 + 20 * n + 30 * bucketMass d.pred := by
  have hi : Inv G K (maskSet target) i (initialMask d target) ∅ := by
    rw [initialMask_eq]
    exact initial_inv G K (maskSet target) i d hd hK hU
  have hb := runTimed_bound G K (maskSet target) i d hd hU n
    (initialMask d target) ∅ hi
  simpa [pendingMass, bucketMass, initialMask] using hb

/-- The n-cell ofFn traversal: two indexed reads, and, and output write.
This recurrence is the abstract traversal budget, not backend timing. -/
def maskAndWork : Nat → Nat
  | 0 => 1
  | k + 1 => maskAndWork k + 4

theorem maskAndWork_eq (k : Nat) : maskAndWork k = 1 + 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [maskAndWork, ih, Nat.mul_add, Nat.add_assoc]

def maskAndTimed (x y : Vector Bool n) : Vector Bool n × Nat :=
  (maskAnd x y, maskAndWork n)

theorem maskAndTimed_value (x y : Vector Bool n) :
    (maskAndTimed x y).1 = maskAnd x y := rfl

theorem maskAndTimed_cost (x y : Vector Bool n) :
    (maskAndTimed x y).2 = 1 + 4 * n := maskAndWork_eq n

/-- Enumeration of n indices is charged n+1, followed by the instrumented
mask filter. Two extra units assemble FIFO/state; flags/degrees are borrowed. -/
def initialMaskTimed (d : Data n) (target : Vector Bool n) : State n × Nat :=
  let q := AdjacencyCost.filterTimed target (List.finRange n)
  (⟨target, d.degree, ⟨q.1, []⟩⟩, n + 1 + q.2 + 2)

theorem initialMaskTimed_value (d : Data n) (target : Vector Bool n) :
    (initialMaskTimed d target).1 = initialMask d target := by
  simp [initialMaskTimed, initialMask, maskVertices, AdjacencyCost.filterTimed_value]

theorem initialMaskTimed_bound (d : Data n) (target : Vector Bool n) :
    (initialMaskTimed d target).2 ≤ 4 + 4 * n := by
  have h := (AdjacencyCost.filterTimed_bounds target (List.finRange n)).2
  have hn : (List.finRange n).length = n := by simp
  rw [hn] at h
  simp only [initialMaskTimed]
  omega

/-- Work of the COMPLETE indexed operation, including preparation and output
projection (one unit). Returning the existing flags does not convert a Finset. -/
def attractorMaskTimed (a : Adjacency n) (active target : Vector Bool n)
    (i : Bool) : Vector Bool n × Nat :=
  let d := AdjacencyCost.prepareAdjacencyTimed a active
  let t := maskAndTimed target active
  let s := initialMaskTimed d.1 t.1
  let r := runTimed d.1 i n s.1
  (r.1.flags, d.2 + t.2 + s.2 + r.2 + 1)

theorem attractorMaskTimed_value (a : Adjacency n) (active target : Vector Bool n)
    (i : Bool) : (attractorMaskTimed a active target i).1 = attractorMask a active target i := by
  simp only [attractorMaskTimed, AdjacencyCost.prepareAdjacencyTimed_value,
    maskAndTimed_value, initialMaskTimed_value, runTimed_value, attractorMask]

/-- Complete linear ABSTRACT bound from already indexed adjacency and masks.
M counts original edges, not just induced-subarena edges. No backend claim. -/
theorem attractorMaskTimed_linear (a : Adjacency n) (active target : Vector Bool n)
    (i : Bool) (hK : TotalOn a.toArena (maskSet active)) :
    (attractorMaskTimed a active target i).2 ≤
      20 + 40 * n + 41 * AdjacencyCost.edgeCount a := by
  have hU : maskSet (maskAnd target active) ⊆ maskSet active := by
    rw [maskSet_maskAnd]
    exact Finset.inter_subset_right
  have hp := AdjacencyCost.prepareAdjacencyTimed_linear a active
  have hm := prepareAdjacency_mass a active
  have ht := maskAndTimed_cost target active
  have hs := initialMaskTimed_bound (prepareAdjacency a active) (maskAnd target active)
  have hr := runMaskTimed_bound a.toArena (maskSet active) (maskAnd target active) i
    (prepareAdjacency a active) (prepareAdjacency_realizes a active) hK hU
  simp only [attractorMaskTimed, AdjacencyCost.prepareAdjacencyTimed_value,
    maskAndTimed_value, initialMaskTimed_value]
  omega

/-- Value correctness and abstract work bound of the same instrumented call. -/
theorem attractorMaskTimed_spec (a : Adjacency n) (active target : Vector Bool n)
    (i : Bool) (hK : TotalOn a.toArena (maskSet active)) :
    maskSet (attractorMaskTimed a active target i).1 =
      attractor a.toArena (maskSet active) i (maskSet target) ∧
    (attractorMaskTimed a active target i).2 ≤
      20 + 40 * n + 41 * AdjacencyCost.edgeCount a := by
  constructor
  · rw [attractorMaskTimed_value]
    exact attractorMask_correct a active target i hK
  · exact attractorMaskTimed_linear a active target i hK

-- Concrete checks supplement, not replace, the universal theorems.
example : (attractorMaskTimed AdjacencyRegression.split #v[true, true, true]
    #v[false, true, false] false).1 = #v[true, true, true] := by decide
example : (attractorMaskTimed AdjacencyRegression.split #v[true, true, false]
    #v[false, true, true] true).1 = #v[true, true, false] := by
  rw [attractorMaskTimed_value]
  decide
example : (attractorMaskTimed AdjacencyRegression.split #v[true, true, true]
    #v[false, true, false] false).2 ≤ 345 := by decide
example : (attractorMaskTimed AdjacencyRegression.empty #v[] #v[] true).2 ≤ 20 := by decide
-- Force a FIFO reversal rather than only testing a front-list pop.
example : (popTimed (⟨[], [2, 1, 0]⟩ : Queue Nat)).1 =
    some (0, ⟨[1, 2], []⟩) := by rfl
example : (popTimed (⟨[], [2, 1, 0]⟩ : Queue Nat)).2 = 10 := by decide

#print axioms pendingMass_insert
#print axioms bucketMass_set
#print axioms scatterPred_mass
#print axioms predecessorRows_mass
#print axioms prepareAdjacency_mass
#print axioms runTimed_bound
#print axioms runMaskTimed_bound
#print axioms initialMaskTimed_value
#print axioms initialMaskTimed_bound
#print axioms attractorMaskTimed_value
#print axioms attractorMaskTimed_linear
#print axioms attractorMaskTimed_spec
end BuchiSolver.Worklist.QueueCost
