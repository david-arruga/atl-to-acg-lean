import BuchiAttractorAdjacency

/-!
Indexed input/output for the verified FIFO attractor.
Targets and the active subarena are Boolean vectors; the result is a Boolean
vector too. Finsets occur in the specification only, not in initialization,
the queue loop, or result extraction. The old Finset adapters are unchanged.
-/
namespace BuchiSolver.Worklist

variable {n : Nat}

def maskAnd (x y : Vector Bool n) : Vector Bool n :=
  Vector.ofFn fun v => x[v.val] && y[v.val]

@[simp] theorem maskSet_maskAnd (x y : Vector Bool n) :
    maskSet (maskAnd x y) = maskSet x ∩ maskSet y := by
  ext v
  simp [maskAnd]

/-- Enumerate indices by direct mask reads, never by Finset membership. -/
def maskVertices (target : Vector Bool n) : List (Fin n) :=
  (List.finRange n).filter fun v => target[v.val]

theorem maskVertices_eq (target : Vector Bool n) :
    maskVertices target = vertices (maskSet target) := by
  simp [maskVertices, vertices]

/-- Borrow the target and degree vectors; enumerate the initial FIFO once. -/
def initialMask (d : Data n) (target : Vector Bool n) : State n :=
  ⟨target, d.degree, ⟨maskVertices target, []⟩⟩

theorem initialMask_eq (d : Data n) (target : Vector Bool n) :
    initialMask d target = initial d (maskSet target) := by
  have hf : Vector.ofFn (fun v : Fin n => decide (v ∈ maskSet target)) = target := by
    ext j hj
    simp
  simp only [initialMask, initial, hf, maskVertices_eq]

/-- Complete executable attractor with indexed masks and indexed output.
No call to toArena, maskSet, or Finset membership is made by this function. -/
def attractorMask (a : Adjacency n) (active target : Vector Bool n)
    (i : Bool) : Vector Bool n :=
  let d := prepareAdjacency a active
  (run d i n (initialMask d (maskAnd target active))).flags

theorem attractorMask_correct (a : Adjacency n) (active target : Vector Bool n)
    (i : Bool) (hK : TotalOn a.toArena (maskSet active)) :
    maskSet (attractorMask a active target i) =
      attractor a.toArena (maskSet active) i (maskSet target) := by
  change marked (run (prepareAdjacency a active) i n
    (initialMask (prepareAdjacency a active) (maskAnd target active))) = _
  rw [initialMask_eq, maskSet_maskAnd]
  exact attractorAdjacency_correct a active i (maskSet target) hK

theorem attractorMask_drains (a : Adjacency n) (active target : Vector Bool n)
    (i : Bool) (hK : TotalOn a.toArena (maskSet active)) :
    (run (prepareAdjacency a active) i n
      (initialMask (prepareAdjacency a active) (maskAnd target active))).todo.view = [] := by
  rw [initialMask_eq, maskSet_maskAnd]
  exact (run_spec a.toArena (maskSet active) (maskSet target ∩ maskSet active) i
    (prepareAdjacency a active) (prepareAdjacency_realizes a active)
    Finset.inter_subset_right n _ ∅
    (initial_inv _ _ _ _ _ (prepareAdjacency_realizes a active) hK
      Finset.inter_subset_right) (by simp)).1

example : attractorMask AdjacencyRegression.split #v[true, true, false]
    #v[false, true, true] true = #v[true, true, false] := by decide
example : attractorMask AdjacencyRegression.split #v[true, true, true]
    #v[false, true, false] true = #v[false, true, false] := by decide
example : attractorMask AdjacencyRegression.split #v[true, true, true]
    #v[false, true, false] false = #v[true, true, true] := by decide
example : attractorMask AdjacencyRegression.split #v[false, false, false]
    #v[true, true, true] true = #v[false, false, false] := by decide
example : attractorMask AdjacencyRegression.split #v[true, true, true]
    #v[false, false, false] true = #v[false, false, false] := by decide
example : attractorMask AdjacencyRegression.empty #v[] #v[] true = #v[] := by decide

#print axioms maskVertices_eq
#print axioms initialMask_eq
#print axioms attractorMask_correct
#print axioms attractorMask_drains
end BuchiSolver.Worklist
