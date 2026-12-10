import BuchiSolverCorrectness
import BuchiAttractorIndexed

/-!
Indexed refinement of the finite reference Büchi elimination.

Production uses only the adjacency input, Boolean region vectors and the
verified FIFO attractor. Finsets and arena interpretations occur in proofs,
not in the executable loop. The reference solver is retained unchanged.

Each nonterminal round strictly reduces the active set. The n+1 round budget
includes the terminal check, even when n deletions are needed. Its sufficiency
is proved, not assumed. Strategies remain mathematical witnesses of the
reference theorem; this module does not extract executable policies.
-/
namespace BuchiSolver.Indexed

open Worklist
variable {n : Nat}

def maskDiff (x y : Vector Bool n) : Vector Bool n :=
  Vector.ofFn fun v => x[v.val] && !y[v.val]

@[simp] theorem maskSet_maskDiff (x y : Vector Bool n) :
    maskSet (maskDiff x y) = maskSet x \ maskSet y := by
  ext v
  simp [maskDiff]

/-- Stop scanning on the first selected vertex; reads are indexed. -/
def emptyScan (x : Vector Bool n) : List (Fin n) → Bool
  | [] => true
  | v :: vs => if x[v.val] = true then false else emptyScan x vs

theorem emptyScan_spec (x : Vector Bool n) (vs : List (Fin n)) :
    emptyScan x vs = true ↔ ∀ v ∈ vs, x[v.val] ≠ true := by
  induction vs with
  | nil => simp [emptyScan]
  | cons v vs ih =>
    by_cases hv : x[v.val] = true <;> simp [emptyScan, hv, ih]

def maskEmpty (x : Vector Bool n) : Bool := emptyScan x (List.finRange n)

theorem maskEmpty_spec (x : Vector Bool n) :
    maskEmpty x = true ↔ maskSet x = ∅ := by
  rw [maskEmpty, emptyScan_spec]
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact h v (by simp) ((mem_maskSet x v).mp hv)
  · intro h v _ hv
    have hm : v ∈ maskSet x := (mem_maskSet x v).mpr hv
    rw [h] at hm
    exact Finset.notMem_empty v hm

/-- One actual removal layer, with BOTH attractors in the CURRENT subarena. -/
def removalMask (a : Adjacency n) (buchi active : Vector Bool n) : Vector Bool n :=
  let good := attractorMask a active (maskAnd buchi active) true
  let bad := maskDiff active good
  attractorMask a active bad false

theorem removalMask_correct (a : Adjacency n) (buchi active : Vector Bool n)
    (hK : TotalOn a.toArena (maskSet active)) :
    maskSet (removalMask a buchi active) =
      removal a.toArena (maskSet buchi) (maskSet active) := by
  unfold removalMask
  rw [attractorMask_correct a active _ false hK, maskSet_maskDiff,
    attractorMask_correct a active _ true hK, maskSet_maskAnd]
  rfl

theorem reducedMask_total (a : Adjacency n) (buchi active : Vector Bool n)
    (hK : TotalOn a.toArena (maskSet active)) :
    TotalOn a.toArena (maskSet (maskDiff active (removalMask a buchi active))) := by
  rw [maskSet_maskDiff, removalMask_correct a buchi active hK]
  exact reduced_total a.toArena (maskSet buchi) (maskSet active) hK

theorem reducedMask_closed (a : Adjacency n) (buchi active : Vector Bool n)
    (hK : TotalOn a.toArena (maskSet active))
    (hC : RejectClosed a.toArena (maskSet active)) :
    RejectClosed a.toArena (maskSet (maskDiff active (removalMask a buchi active))) := by
  rw [maskSet_maskDiff, removalMask_correct a buchi active hK]
  exact reduced_rejectClosed a.toArena (maskSet buchi) (maskSet active) hC

/-- Structural recursion gives an executable function on ALL masks and budgets.
The correctness theorem identifies the sufficient budget on valid subarenas. -/
def eliminateMask (a : Adjacency n) (buchi : Vector Bool n) :
    Nat → Vector Bool n → Vector Bool n
  | 0, active => active
  | fuel + 1, active =>
    let r := removalMask a buchi active
    if maskEmpty r = true then active
    else eliminateMask a buchi fuel (maskDiff active r)

/-- Transport the value of the dependent reference API, not its proof fields. -/
theorem eliminate_value_congr (G : FiniteArena n) (B K L : Finset (Fin n))
    (hKL : K = L) (hK : TotalOn G K) (hC : RejectClosed G K)
    (hL : TotalOn G L) (hD : RejectClosed G L) :
    (eliminate G B K hK hC).val = (eliminate G B L hL hD).val := by
  subst L
  rfl

/-- Exact refinement AND an actual terminal removal check at the output.
The zero-budget case is impossible under the proved cardinality bound. -/
theorem eliminateMask_spec (a : Adjacency n) (buchi : Vector Bool n)
    (fuel : Nat) (active : Vector Bool n)
    (hK : TotalOn a.toArena (maskSet active))
    (hC : RejectClosed a.toArena (maskSet active))
    (hf : (maskSet active).card < fuel) :
    maskSet (eliminateMask a buchi fuel active) =
      (eliminate a.toArena (maskSet buchi) (maskSet active) hK hC).val ∧
    maskEmpty (removalMask a buchi (eliminateMask a buchi fuel active)) = true := by
  induction fuel generalizing active with
  | zero => omega
  | succ fuel ih =>
    have hr := removalMask_correct a buchi active hK
    by_cases hR : removal a.toArena (maskSet buchi) (maskSet active) = ∅
    · have he : maskEmpty (removalMask a buchi active) = true :=
        (maskEmpty_spec _).mpr (hr.trans hR)
      rw [eliminateMask, if_pos he]
      constructor
      · rw [eliminate, dif_pos hR]
      · exact he
    · have he : maskEmpty (removalMask a buchi active) ≠ true := by
        intro hh
        exact hR (hr.symm.trans ((maskEmpty_spec _).mp hh))
      have hnext : maskSet (maskDiff active (removalMask a buchi active)) =
          maskSet active \ removal a.toArena (maskSet buchi) (maskSet active) := by
        rw [maskSet_maskDiff, hr]
      have hsmall : (maskSet (maskDiff active (removalMask a buchi active))).card < fuel := by
        rw [hnext]
        have hc := reduction_decreases a.toArena (maskSet buchi) (maskSet active) hR
        omega
      have hi := ih (maskDiff active (removalMask a buchi active))
        (reducedMask_total a buchi active hK) (reducedMask_closed a buchi active hK hC) hsmall
      rw [eliminateMask, if_neg he]
      constructor
      · rw [eliminate, dif_neg hR]
        exact hi.1.trans (eliminate_value_congr a.toArena (maskSet buchi)
          (maskSet (maskDiff active (removalMask a buchi active)))
          (maskSet active \ removal a.toArena (maskSet buchi) (maskSet active)) hnext
          (reducedMask_total a buchi active hK) (reducedMask_closed a buchi active hK hC)
          (reduced_total a.toArena (maskSet buchi) (maskSet active) hK)
          (reduced_rejectClosed a.toArena (maskSet buchi) (maskSet active) hC))
      · exact hi.2

@[simp] theorem maskSet_full : maskSet (Vector.replicate n true) = Finset.univ := by
  ext v
  simp

/-- Full solver. Returning the winning mask requires no Finset conversion. -/
def solveMask (a : Adjacency n) (buchi : Vector Bool n) : Vector Bool n :=
  eliminateMask a buchi (n + 1) (Vector.replicate n true)

theorem solveMask_correct (a : Adjacency n) (buchi : Vector Bool n) :
    maskSet (solveMask a buchi) = retained a.toArena (maskSet buchi) := by
  have hK : TotalOn a.toArena (maskSet (Vector.replicate n true)) := by
    rw [maskSet_full]
    exact totalOn_univ a.toArena
  have hC : RejectClosed a.toArena (maskSet (Vector.replicate n true)) := by
    rw [maskSet_full]
    exact rejectClosed_univ a.toArena
  have hf : (maskSet (Vector.replicate n true)).card < n + 1 := by simp
  have h := (eliminateMask_spec a buchi (n + 1) (Vector.replicate n true) hK hC hf).1
  exact h.trans (eliminate_value_congr a.toArena (maskSet buchi)
    (maskSet (Vector.replicate n true)) Finset.univ maskSet_full hK hC
    (totalOn_univ a.toArena) (rejectClosed_univ a.toArena))

theorem solveMask_finishes (a : Adjacency n) (buchi : Vector Bool n) :
    maskEmpty (removalMask a buchi (solveMask a buchi)) = true := by
  have hK : TotalOn a.toArena (maskSet (Vector.replicate n true)) := by
    rw [maskSet_full]
    exact totalOn_univ a.toArena
  have hC : RejectClosed a.toArena (maskSet (Vector.replicate n true)) := by
    rw [maskSet_full]
    exact rejectClosed_univ a.toArena
  exact (eliminateMask_spec a buchi (n + 1) (Vector.replicate n true) hK hC (by simp)).2

/-- Both winning regions in the ORIGINAL arena, transported without reproving
strategic correctness or assuming positional determinacy. -/
theorem solveMask_regions (a : Adjacency n) (buchi : Vector Bool n) (v : Fin n) :
    ((solveMask a buchi)[v.val] = true ↔
      WinningRegionAcc (buchiGame a.toArena.toArena (fun w => w ∈ maskSet buchi)) v) ∧
    ((solveMask a buchi)[v.val] = false ↔
      WinningRegionRej (buchiGame a.toArena.toArena (fun w => w ∈ maskSet buchi)) v) := by
  have hc := solver_correct a.toArena (maskSet buchi) v
  have hm : v ∈ retained a.toArena (maskSet buchi) ↔ (solveMask a buchi)[v.val] = true := by
    rw [← solveMask_correct a buchi, mem_maskSet]
  constructor
  · exact hm.symm.trans hc.1
  · have hn : (solveMask a buchi)[v.val] = false ↔
        v ∉ retained a.toArena (maskSet buchi) := by
      rw [hm]
      cases (solveMask a buchi)[v.val] <;> simp
    exact hn.trans hc.2

namespace Regression

/-- Two successive losing layers: first {1,2}, then {0}. -/
def layers : Adjacency 3 where
  owner := #v[true, false, true]
  succ := #v[[0, 1], [0, 2], [2]]
  nodup := by decide
  total := by decide

example : removalMask layers #v[false, true, false] #v[true, true, true] =
    #v[false, true, true] := by decide
example : eliminateMask layers #v[false, true, false] 1 #v[true, true, true] =
    #v[true, false, false] := by decide
example : solveMask layers #v[false, true, false] = #v[false, false, false] := by decide
example : solveMask AdjacencyRegression.split #v[false, true, false] =
    #v[false, true, false] := by decide
example : solveMask layers #v[true, true, true] = #v[true, true, true] := by decide
example : solveMask layers #v[false, false, false] = #v[false, false, false] := by decide
example : eliminateMask layers #v[true, true, true] 1 #v[false, false, false] =
    #v[false, false, false] := by decide
example : solveMask AdjacencyRegression.empty #v[] = #v[] := by decide

end Regression

#print axioms maskSet_maskDiff
#print axioms emptyScan_spec
#print axioms maskEmpty_spec
#print axioms removalMask_correct
#print axioms reducedMask_total
#print axioms reducedMask_closed
#print axioms eliminate_value_congr
#print axioms eliminateMask_spec
#print axioms solveMask_correct
#print axioms solveMask_finishes
#print axioms solveMask_regions
end BuchiSolver.Indexed
