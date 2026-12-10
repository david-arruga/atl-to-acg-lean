import BuchiSolverIndexed
import BuchiAttractorCost

/-!
Abstract operation cost of the COMPLETE indexed Büchi solver.

The counted program follows the production rounds, including preparation in
both FIFO calls, mask intersection/difference, emptiness scans, initialization,
loop control and returning the final mask. Erasure is proved equal to solveMask.

Input adjacency lists and the Büchi mask are already available. Indexed reads
and writes, Boolean/natural operations and list constructors/cases have unit
budgets as in the attractor model. Backend copying, bit complexity, allocation
bytes, parser/arena construction and executable strategy extraction are NOT
covered. Cost bookkeeping is instrumentation, not the measured execution.
-/
namespace BuchiSolver.Indexed.Cost

open Worklist
variable {n : Nat}

/-- Per output cell: two indexed reads, negation, conjunction, and write. -/
def maskDiffWork : Nat → Nat
  | 0 => 1
  | k + 1 => maskDiffWork k + 5

theorem maskDiffWork_eq (k : Nat) : maskDiffWork k = 1 + 5 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [maskDiffWork, ih, Nat.mul_add, Nat.add_assoc]

def maskDiffTimed (x y : Vector Bool n) : Vector Bool n × Nat :=
  (maskDiff x y, maskDiffWork n)

theorem maskDiffTimed_value (x y : Vector Bool n) :
    (maskDiffTimed x y).1 = maskDiff x y := rfl

theorem maskDiffTimed_cost (x y : Vector Bool n) :
    (maskDiffTimed x y).2 = 1 + 5 * n := maskDiffWork_eq n

/-- Price list case, indexed read and test; honor the actual short circuit. -/
def emptyScanTimed (x : Vector Bool n) : List (Fin n) → Bool × Nat
  | [] => (true, 1)
  | v :: vs =>
    if x[v.val] = true then (false, 3)
    else
      let r := emptyScanTimed x vs
      (r.1, r.2 + 3)

theorem emptyScanTimed_value (x : Vector Bool n) (vs : List (Fin n)) :
    (emptyScanTimed x vs).1 = emptyScan x vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : x[v.val] = true <;> simp [emptyScanTimed, emptyScan, hv, ih]

theorem emptyScanTimed_bound (x : Vector Bool n) (vs : List (Fin n)) :
    (emptyScanTimed x vs).2 ≤ 1 + 3 * vs.length := by
  induction vs with
  | nil => simp [emptyScanTimed]
  | cons v vs ih =>
    by_cases hv : x[v.val] = true
    · simp only [emptyScanTimed, if_pos hv, List.length_cons]
      omega
    · simp only [emptyScanTimed, if_neg hv, List.length_cons]
      omega

/-- Include the n+1 budget for enumerating all input indices. -/
def maskEmptyTimed (x : Vector Bool n) : Bool × Nat :=
  let r := emptyScanTimed x (List.finRange n)
  (r.1, n + 1 + r.2)

theorem maskEmptyTimed_value (x : Vector Bool n) :
    (maskEmptyTimed x).1 = maskEmpty x := emptyScanTimed_value x (List.finRange n)

theorem maskEmptyTimed_bound (x : Vector Bool n) :
    (maskEmptyTimed x).2 ≤ 2 + 4 * n := by
  have h := emptyScanTimed_bound x (List.finRange n)
  have hn : (List.finRange n).length = n := by simp
  rw [hn] at h
  simp only [maskEmptyTimed]
  omega

/-- Follow the TWO complete attractor calls and all intervening mask work.
The first target is intersected explicitly, exactly as in production. -/
def removalMaskTimed (a : Adjacency n) (buchi active : Vector Bool n) :
    Vector Bool n × Nat :=
  let t := QueueCost.maskAndTimed buchi active
  let good := QueueCost.attractorMaskTimed a active t.1 true
  let bad := maskDiffTimed active good.1
  let r := QueueCost.attractorMaskTimed a active bad.1 false
  (r.1, t.2 + good.2 + bad.2 + r.2 + 3)

theorem removalMaskTimed_value (a : Adjacency n) (buchi active : Vector Bool n) :
    (removalMaskTimed a buchi active).1 = removalMask a buchi active := by
  simp only [removalMaskTimed, removalMask, QueueCost.maskAndTimed_value,
    QueueCost.attractorMaskTimed_value, maskDiffTimed_value]

theorem removalMaskTimed_bound (a : Adjacency n) (buchi active : Vector Bool n)
    (hK : TotalOn a.toArena (maskSet active)) :
    (removalMaskTimed a buchi active).2 ≤ 50 + 90 * n + 82 * AdjacencyCost.edgeCount a := by
  have ht := QueueCost.maskAndTimed_cost buchi active
  have hg := QueueCost.attractorMaskTimed_linear a active (maskAnd buchi active) true hK
  have hd := maskDiffTimed_cost active (attractorMask a active (maskAnd buchi active) true)
  have hr := QueueCost.attractorMaskTimed_linear a active
    (maskDiff active (attractorMask a active (maskAnd buchi active) true)) false hK
  simp only [removalMaskTimed, QueueCost.maskAndTimed_value,
    QueueCost.attractorMaskTimed_value, maskDiffTimed_value]
  omega

/-- Instrumented execution mirrors the actual branch and recursive call. -/
def eliminateMaskTimed (a : Adjacency n) (buchi : Vector Bool n) :
    Nat → Vector Bool n → Vector Bool n × Nat
  | 0, active => (active, 1)
  | fuel + 1, active =>
    let r := removalMaskTimed a buchi active
    let e := maskEmptyTimed r.1
    if e.1 = true then (active, r.2 + e.2 + 2)
    else
      let next := maskDiffTimed active r.1
      let out := eliminateMaskTimed a buchi fuel next.1
      (out.1, r.2 + e.2 + next.2 + out.2 + 3)

theorem eliminateMaskTimed_value (a : Adjacency n) (buchi : Vector Bool n)
    (fuel : Nat) (active : Vector Bool n) :
    (eliminateMaskTimed a buchi fuel active).1 = eliminateMask a buchi fuel active := by
  induction fuel generalizing active with
  | zero => rfl
  | succ fuel ih =>
    simp only [eliminateMaskTimed, eliminateMask, removalMaskTimed_value,
      maskEmptyTimed_value, maskDiffTimed_value]
    split
    · rfl
    · exact ih _

/-- Cost for any budget in a total subarena. All recursive inputs remain total;
this is established by reducedMask_total, not assumed afresh at each round. -/
theorem eliminateMaskTimed_bound (a : Adjacency n) (buchi : Vector Bool n)
    (fuel : Nat) (active : Vector Bool n)
    (hK : TotalOn a.toArena (maskSet active)) :
    (eliminateMaskTimed a buchi fuel active).2 ≤
      1 + fuel * (60 + 100 * n + 82 * AdjacencyCost.edgeCount a) := by
  induction fuel generalizing active with
  | zero => simp [eliminateMaskTimed]
  | succ fuel ih =>
    have hr := removalMaskTimed_bound a buchi active hK
    have he := maskEmptyTimed_bound (removalMask a buchi active)
    have hmul : (fuel + 1) * (60 + 100 * n + 82 * AdjacencyCost.edgeCount a) =
        fuel * (60 + 100 * n + 82 * AdjacencyCost.edgeCount a) +
          (60 + 100 * n + 82 * AdjacencyCost.edgeCount a) := Nat.succ_mul _ _
    by_cases hem : maskEmpty (removalMask a buchi active) = true
    · simp only [eliminateMaskTimed, removalMaskTimed_value, maskEmptyTimed_value,
        if_pos hem]
      rw [hmul]
      omega
    · have hd := maskDiffTimed_cost active (removalMask a buchi active)
      have hb := ih (maskDiff active (removalMask a buchi active))
        (reducedMask_total a buchi active hK)
      simp only [eliminateMaskTimed, removalMaskTimed_value, maskEmptyTimed_value,
        if_neg hem, maskDiffTimed_value]
      rw [hmul]
      omega

/-- n+1 pays for the initial all-true vector; three units cover budget,
call/return and output projection. No output Finset is constructed. -/
def solveMaskTimed (a : Adjacency n) (buchi : Vector Bool n) : Vector Bool n × Nat :=
  let r := eliminateMaskTimed a buchi (n + 1) (Vector.replicate n true)
  (r.1, n + 4 + r.2)

theorem solveMaskTimed_value (a : Adjacency n) (buchi : Vector Bool n) :
    (solveMaskTimed a buchi).1 = solveMask a buchi := by
  simp only [solveMaskTimed, eliminateMaskTimed_value, solveMask]

/-- Complete bound, including the empty arena. n and m describe the ORIGINAL
adjacency input: induced edges are never substituted silently for m. -/
theorem solveMaskTimed_bound (a : Adjacency n) (buchi : Vector Bool n) :
    (solveMaskTimed a buchi).2 ≤
      n + 5 + (n + 1) * (60 + 100 * n + 82 * AdjacencyCost.edgeCount a) := by
  have hK : TotalOn a.toArena (maskSet (Vector.replicate n true)) := by
    rw [maskSet_full]
    exact totalOn_univ a.toArena
  have h := eliminateMaskTimed_bound a buchi (n + 1) (Vector.replicate n true) hK
  simp only [solveMaskTimed]
  omega

/-- Original totality implies at least one input edge per vertex. -/
theorem vertices_le_edges (a : Adjacency n) : n ≤ AdjacencyCost.edgeCount a := by
  have hrows (vs : List (Fin n)) : vs.length ≤ AdjacencyCost.rowEntries a vs := by
    induction vs with
    | nil => simp [AdjacencyCost.rowEntries]
    | cons v vs ih =>
      obtain ⟨w, hw⟩ := a.total v
      have hlen : 0 < a.succ[v.val].length := by
        cases he : a.succ[v.val] with
        | nil => simp [he] at hw
        | cons z zs => simp
      simp only [List.length_cons, AdjacencyCost.rowEntries]
      omega
  simpa [AdjacencyCost.edgeCount] using hrows (List.finRange n)

/-- An explicit O(n*m) witness for nonempty total input, under the same
ABSTRACT operation model. The general bound above handles n=0 separately. -/
theorem solveMaskTimed_nm (a : Adjacency n) (buchi : Vector Bool n) (hn : 0 < n) :
    (solveMaskTimed a buchi).2 ≤ 600 * (n * AdjacencyCost.edgeCount a) := by
  have h := solveMaskTimed_bound a buchi
  have hnm := vertices_le_edges a
  have hm : 1 ≤ AdjacencyCost.edgeCount a := by omega
  have hc : 60 + 100 * n + 82 * AdjacencyCost.edgeCount a ≤
      242 * AdjacencyCost.edgeCount a := by omega
  have hp := Nat.mul_le_mul (show n + 1 ≤ 2 * n by omega) hc
  have he : (2 * n) * (242 * AdjacencyCost.edgeCount a) =
      484 * (n * AdjacencyCost.edgeCount a) := by
    calc
      _ = (2 * 242) * (n * AdjacencyCost.edgeCount a) := by ac_rfl
      _ = _ := rfl
  rw [he] at hp
  have hprod : n ≤ n * AdjacencyCost.edgeCount a := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hm
  have hs : n + 5 ≤ 6 * (n * AdjacencyCost.edgeCount a) := by omega
  omega

/-- Semantic region equality and full cost concern the SAME instrumented run. -/
theorem solveMaskTimed_spec (a : Adjacency n) (buchi : Vector Bool n) :
    maskSet (solveMaskTimed a buchi).1 = retained a.toArena (maskSet buchi) ∧
    (solveMaskTimed a buchi).2 ≤
      n + 5 + (n + 1) * (60 + 100 * n + 82 * AdjacencyCost.edgeCount a) := by
  constructor
  · rw [solveMaskTimed_value]
    exact solveMask_correct a buchi
  · exact solveMaskTimed_bound a buchi

-- Concrete results, early exit, two layers, and both size regimes.
example : (solveMaskTimed Regression.layers #v[false, true, false]).1 =
    #v[false, false, false] := by
  rw [solveMaskTimed_value]
  decide
example : (solveMaskTimed AdjacencyRegression.split #v[false, true, false]).1 =
    #v[false, true, false] := by
  rw [solveMaskTimed_value]
  decide
example : (solveMaskTimed Regression.layers #v[true, true, true]).1 =
    #v[true, true, true] := by
  rw [solveMaskTimed_value]
  decide
-- This is a specialization of the general bound, not a direct timed evaluation.
example : (solveMaskTimed Regression.layers #v[false, true, false]).2 ≤ 3088 :=
  solveMaskTimed_bound Regression.layers #v[false, true, false]
example : (solveMaskTimed AdjacencyRegression.empty #v[]).2 ≤ 65 := by decide
example : (maskEmptyTimed (#v[true, false, false] : Vector Bool 3)).2 = 7 := by decide
example : (maskEmptyTimed (#v[false, false, false] : Vector Bool 3)).2 = 14 := by decide

#print axioms maskDiffTimed_value
#print axioms maskDiffTimed_cost
#print axioms emptyScanTimed_value
#print axioms emptyScanTimed_bound
#print axioms maskEmptyTimed_value
#print axioms maskEmptyTimed_bound
#print axioms removalMaskTimed_value
#print axioms removalMaskTimed_bound
#print axioms eliminateMaskTimed_value
#print axioms eliminateMaskTimed_bound
#print axioms solveMaskTimed_value
#print axioms solveMaskTimed_bound
#print axioms vertices_le_edges
#print axioms solveMaskTimed_nm
#print axioms solveMaskTimed_spec
end BuchiSolver.Indexed.Cost
