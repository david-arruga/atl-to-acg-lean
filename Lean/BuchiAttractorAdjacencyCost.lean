import BuchiAttractorAdjacency

/-!
An explicit ABSTRACT operation model for adjacency preparation.

Input adjacency rows, owner vector and subarena mask are already available.
A bounded vector read/write, a list constructor/case and natural arithmetic
are unit-priced here. Array copying/reference counting, allocation byte
costs, arbitrary-bit arithmetic, stack/GC and instrumentation overhead are
NOT priced as backend running time. No graph parsing, mask construction,
queue initialization, output Finset conversion or solver cost is included.

The timed functions follow the actual preparation traversals; erasing the
cost component is proved equal to prepareAdjacency. The bound is NOT a
constant attached to the function without following its loops.
-/
namespace BuchiSolver.Worklist.AdjacencyCost

variable {n : Nat}

/-- Filtering: base 1; list case + mask read = 2 per entry;
an additional list constructor is charged for a retained target. -/
def filterTimed (active : Vector Bool n) : List (Fin n) → List (Fin n) × Nat
  | [] => ([], 1)
  | w :: ws =>
    let tail := filterTimed active ws
    if active[w.val] = true then (w :: tail.1, tail.2 + 3)
    else (tail.1, tail.2 + 2)

theorem filterTimed_value (active : Vector Bool n) (ws : List (Fin n)) :
    (filterTimed active ws).1 = ws.filter (fun w => active[w.val]) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : active[w.val] = true <;> simp [filterTimed, hw, ih]

theorem filterTimed_bounds (active : Vector Bool n) (ws : List (Fin n)) :
    (filterTimed active ws).1.length ≤ ws.length ∧
      (filterTimed active ws).2 ≤ 1 + 3 * ws.length := by
  induction ws with
  | nil => simp [filterTimed]
  | cons w ws ih =>
    rcases ih with ⟨hlen, hcost⟩
    by_cases hw : active[w.val] = true
    · simp only [filterTimed, if_pos hw, List.length_cons]
      constructor <;> omega
    · simp only [filterTimed, if_neg hw, List.length_cons]
      constructor <;> omega

/-- Scatter: base 1; list case, bucket read, cons and bucket write = 4. -/
def scatterTimed (v : Fin n) : List (Fin n) → Vector (List (Fin n)) n →
    Vector (List (Fin n)) n × Nat
  | [], buckets => (buckets, 1)
  | w :: ws, buckets =>
    let tail := scatterTimed v ws (buckets.set w.val (v :: buckets[w.val]) w.isLt)
    (tail.1, tail.2 + 4)

theorem scatterTimed_value (v : Fin n) (ws : List (Fin n))
    (buckets : Vector (List (Fin n)) n) :
    (scatterTimed v ws buckets).1 = scatterPred v ws buckets := by
  induction ws generalizing buckets with
  | nil => rfl
  | cons w ws ih => simp [scatterTimed, scatterPred, ih]

theorem scatterTimed_cost (v : Fin n) (ws : List (Fin n))
    (buckets : Vector (List (Fin n)) n) :
    (scatterTimed v ws buckets).2 = 1 + 4 * ws.length := by
  induction ws generalizing buckets with
  | nil => rfl
  | cons w ws ih => simp [scatterTimed, ih, Nat.mul_add, Nat.add_assoc]

/-- Number of input adjacency entries in a sequence of source rows. -/
def rowEntries (a : Adjacency n) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => a.succ[v.val].length + rowEntries a vs

def edgeCount (a : Adjacency n) : Nat := rowEntries a (List.finRange n)

/-- Initial empty buckets: n+1. Per source: case+mask test = 2;
active source additionally reads its outgoing row, filters and scatters it. -/
def predecessorRowsTimed (a : Adjacency n) (active : Vector Bool n) :
    List (Fin n) → Vector (List (Fin n)) n × Nat
  | [] => (Vector.replicate n [], n + 1)
  | v :: vs =>
    let tail := predecessorRowsTimed a active vs
    if active[v.val] = true then
      let targets := filterTimed active a.succ[v.val]
      let buckets := scatterTimed v targets.1 tail.1
      (buckets.1, tail.2 + targets.2 + buckets.2 + 3)
    else (tail.1, tail.2 + 2)

theorem predecessorRowsTimed_value (a : Adjacency n) (active : Vector Bool n)
    (vs : List (Fin n)) :
    (predecessorRowsTimed a active vs).1 = predecessorRows a active vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : active[v.val] = true <;>
      simp [predecessorRowsTimed, predecessorRows, hv, ih, scatterTimed_value,
        filterTimed_value, localTargets]

theorem predecessorRowsTimed_bound (a : Adjacency n) (active : Vector Bool n)
    (vs : List (Fin n)) :
    (predecessorRowsTimed a active vs).2 ≤ n + 1 + 5 * vs.length + 7 * rowEntries a vs := by
  induction vs with
  | nil => simp [predecessorRowsTimed, rowEntries]
  | cons v vs ih =>
    have ht := filterTimed_bounds active a.succ[v.val]
    by_cases hv : active[v.val] = true
    · simp only [predecessorRowsTimed, if_pos hv, scatterTimed_cost,
        List.length_cons, rowEntries]
      omega
    · simp only [predecessorRowsTimed, if_neg hv, List.length_cons, rowEntries]
      omega

/-- Per degree row, include filtering, length traversal, successor-row read
and degree-cell write. The auxiliary pair vector is instrumentation only. -/
def degreeInfo (a : Adjacency n) (active : Vector Bool n) : Vector (Nat × Nat) n :=
  Vector.ofFn fun v =>
    let targets := filterTimed active a.succ[v.val]
    (targets.1.length, targets.2 + targets.1.length + 2)

theorem degreeInfo_value (a : Adjacency n) (active : Vector Bool n) :
    (degreeInfo a active).map Prod.fst =
      Vector.ofFn (fun v => (localTargets a active v).length) := by
  ext j hj
  simp [degreeInfo, filterTimed_value, localTargets]

def degreeWork (a : Adjacency n) (active : Vector Bool n) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => (degreeInfo a active)[v.val].2 + degreeWork a active vs

theorem degreeWork_bound (a : Adjacency n) (active : Vector Bool n)
    (vs : List (Fin n)) :
    degreeWork a active vs ≤ 3 * vs.length + 4 * rowEntries a vs := by
  induction vs with
  | nil => simp [degreeWork, rowEntries]
  | cons v vs ih =>
    have ht := filterTimed_bounds active a.succ[v.val]
    simp only [degreeWork, degreeInfo, Vector.getElem_ofFn, List.length_cons, rowEntries]
    omega

/-- Owners are borrowed, not reconstructed. The extra 1+n charges the outer
record and source-index enumeration. Cost-only bookkeeping is erased. -/
def prepareAdjacencyTimed (a : Adjacency n) (active : Vector Bool n) : Data n × Nat :=
  let preds := predecessorRowsTimed a active (List.finRange n)
  let degrees := degreeInfo a active
  (⟨a.owner, preds.1, degrees.map Prod.fst⟩,
    1 + n + preds.2 + degreeWork a active (List.finRange n))

theorem prepareAdjacencyTimed_value (a : Adjacency n) (active : Vector Bool n) :
    (prepareAdjacencyTimed a active).1 = prepareAdjacency a active := by
  simp only [prepareAdjacencyTimed, predecessorRowsTimed_value, degreeInfo_value,
    prepareAdjacency]

/-- Linear ABSTRACT preparation work for any mask, not just total subarenas.
M is the number of ORIGINAL adjacency entries, not merely induced edges. -/
theorem prepareAdjacencyTimed_linear (a : Adjacency n) (active : Vector Bool n) :
    (prepareAdjacencyTimed a active).2 ≤ 2 + 10 * n + 11 * edgeCount a := by
  have hp := predecessorRowsTimed_bound a active (List.finRange n)
  have hd := degreeWork_bound a active (List.finRange n)
  have hn : (List.finRange n).length = n := by simp
  rw [hn] at hp hd
  simp only [prepareAdjacencyTimed, edgeCount]
  omega

/-- Erasure of instrumentation retains the SAME verified table contract. -/
theorem prepareAdjacencyTimed_realizes (a : Adjacency n) (active : Vector Bool n) :
    (prepareAdjacencyTimed a active).1.Realizes a.toArena (maskSet active) := by
  rw [prepareAdjacencyTimed_value]
  exact prepareAdjacency_realizes a active

example : (prepareAdjacencyTimed AdjacencyRegression.split #v[true, true, false]).2 = 61 := by
  decide
example : (prepareAdjacencyTimed AdjacencyRegression.split #v[true, true, true]).2 = 87 := by
  decide
example : edgeCount AdjacencyRegression.split = 5 := by decide
example : (prepareAdjacencyTimed AdjacencyRegression.empty #v[]).2 = 2 := by decide

#print axioms filterTimed_value
#print axioms filterTimed_bounds
#print axioms scatterTimed_value
#print axioms scatterTimed_cost
#print axioms predecessorRowsTimed_value
#print axioms predecessorRowsTimed_bound
#print axioms degreeInfo_value
#print axioms degreeWork_bound
#print axioms prepareAdjacencyTimed_value
#print axioms prepareAdjacencyTimed_linear
#print axioms prepareAdjacencyTimed_realizes
end BuchiSolver.Worklist.AdjacencyCost
