import ACGFiniteDirectRowCost

/-!
Generate structural rows from PREPARED LOCAL JOBS, then reindex their targets.

The vertex list and jobs are explicit materialized inputs. The generated rows
are NOT inputs: runJobsTimed constructs them and rowsThenIndexTimed passes the
actual result to indexRowsTimed. No second fictitious result is postulated.

This extends the previously verified prepared-ROW indexing boundary backwards
to prepared local support/atom/move data. It still excludes jobOf/rowJobs input
preparation, vertex enumeration, source lookup, owner/Buchi vectors, vector
packaging, and the solver. Prices remain an abstract callback/query model.
-/
namespace ACGFinitePreparedRowsCost

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteDirectSuccessors ACGFiniteDirectAdjacency ACGFiniteDirectSolver
open ACGFiniteDirectIndexCost ACGFiniteDirectRowCost ACGFiniteListCost
open BuchiSolver.Worklist

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

def runJobsTimed (c : Prices) (jobs : List (RowJob C p)) :
    List (List (Vertex C p)) × Nat :=
  traverseTimed (runJobTimed C p c) jobs

def jobsBudget (c : Prices) (jobs : List (RowJob C p)) : Nat :=
  1 + chargeSum (fun j => jobBudget C p c j + 3) jobs

theorem runJobsTimed_bound (c : Prices) (jobs : List (RowJob C p)) :
    (runJobsTimed C p c jobs).2 ≤ jobsBudget C p c jobs := by
  exact traverseTimed_bound _ _ jobs (fun j _ => runJobTimed_bound C p c j)

/-- Proof-level connection to the existing canonical source order.
Preparing these jobs is not included in runJobsTimed's counter. -/
def rowJobs (E : Listing C) (letter : S → P → Bool)
    (is : List (VertexIndex C p E letter)) : List (RowJob C p) :=
  is.map (fun i => jobOf C p E letter (vertexAt C p E letter i))

@[simp] theorem runJobs_rowJobs_value (c : Prices) (E : Listing C)
    (letter : S → P → Bool) (is : List (VertexIndex C p E letter)) :
    (runJobsTimed C p c (rowJobs C p E letter is)).1 =
      structuralRows C p E letter is := by
  simp only [runJobsTimed, traverseTimed_value, rowJobs, List.map_map,
    Function.comp_def, runJobTimed_jobOf, structuralRows]

/-- Both stages really execute and contribute their own counter. -/
def rowsThenIndexTimed (k : Nat) (c : Prices) (vertices : List (Vertex C p))
    (jobs : List (RowJob C p)) : List (List Nat) × Nat :=
  let r := runJobsTimed C p c jobs
  let i := ListIndex.indexRowsTimed k vertices r.1
  (i.1, r.2 + i.2 + 1)

/-- The composed function yields exactly the previous direct adjacency rows. -/
theorem rowsThenIndex_value (k : Nat) (c : Prices) (E : Listing C)
    (letter : S → P → Bool) (is : List (VertexIndex C p E letter)) :
    (rowsThenIndexTimed C p k c (vertexList C p E letter)
      (rowJobs C p E letter is)).1 =
        is.map (fun i => (directSuccRow C p E letter i).map Fin.val) := by
  change (ListIndex.indexRowsTimed k (vertexList C p E letter)
    (runJobsTimed C p c (rowJobs C p E letter is)).1).1 = _
  rw [runJobs_rowJobs_value]
  exact reindex_all_value C p k E letter is

/-- Every target index produced by the two-stage function is in bounds. -/
theorem rowsThenIndex_valid (k : Nat) (c : Prices) (E : Listing C)
    (letter : S → P → Bool) (is : List (VertexIndex C p E letter))
    (row : List Nat)
    (hr : row ∈ (rowsThenIndexTimed C p k c (vertexList C p E letter)
      (rowJobs C p E letter is)).1) (j : Nat) (hj : j ∈ row) :
    j < ArenaSize C p E letter := by
  rw [rowsThenIndex_value] at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
  exact v.isLt

/-- Structural generation + reindexing, with the SAME n,m as the verified
solver. jobsBudget retains the pre-deduplication move/atom volumes; they are
not replaced by the smaller number of distinct final edges. -/
theorem rowsThenIndex_all_bound (k : Nat) (c : Prices) (E : Listing C)
    (letter : S → P → Bool) :
    (rowsThenIndexTimed C p k c (vertexList C p E letter)
      (rowJobs C p E letter (List.finRange (ArenaSize C p E letter)))).2 ≤
        jobsBudget C p c
          (rowJobs C p E letter (List.finRange (ArenaSize C p E letter))) +
        (1 + 4 * ArenaSize C p E letter +
          AdjacencyCost.edgeCount (adjacency C p E letter) *
            (4 + (k + 3) * ArenaSize C p E letter)) + 1 := by
  have hr := runJobsTimed_bound C p c
    (rowJobs C p E letter (List.finRange (ArenaSize C p E letter)))
  have hi := reindex_all_bound C p k E letter
  change (runJobsTimed C p c
    (rowJobs C p E letter (List.finRange (ArenaSize C p E letter)))).2 +
      (ListIndex.indexRowsTimed k (vertexList C p E letter)
        (runJobsTimed C p c
          (rowJobs C p E letter (List.finRange (ArenaSize C p E letter)))).1).2 + 1 ≤ _
  rw [runJobs_rowJobs_value]
  omega

/-- Combined value and cost contract; it does not yet package the natural
indices as a solver Adjacency or add solver runtime. -/
theorem prepared_rows_certificate (k : Nat) (c : Prices) (E : Listing C)
    (letter : S → P → Bool) :
    (rowsThenIndexTimed C p k c (vertexList C p E letter)
      (rowJobs C p E letter (List.finRange (ArenaSize C p E letter)))).1 =
        (List.finRange (ArenaSize C p E letter)).map
          (fun i => (directSuccRow C p E letter i).map Fin.val) ∧
    (rowsThenIndexTimed C p k c (vertexList C p E letter)
      (rowJobs C p E letter (List.finRange (ArenaSize C p E letter)))).2 ≤
        jobsBudget C p c
          (rowJobs C p E letter (List.finRange (ArenaSize C p E letter))) +
        (1 + 4 * ArenaSize C p E letter +
          AdjacencyCost.edgeCount (adjacency C p E letter) *
            (4 + (k + 3) * ArenaSize C p E letter)) + 1 :=
  ⟨rowsThenIndex_value C p k c E letter _, rowsThenIndex_all_bound C p k c E letter⟩

example (c : Prices) : runJobsTimed C p c ([] : List (RowJob C p)) =
    (([] : List (List (Vertex C p))), 1) := by rfl
example (c : Prices) : runJobsTimed C p c ([.top, .bot] : List (RowJob C p)) =
    (([[Vertex.top], [Vertex.bot]] : List (List (Vertex C p))), 23) := by rfl

#print axioms runJobsTimed_bound
#print axioms runJobs_rowJobs_value
#print axioms rowsThenIndex_value
#print axioms rowsThenIndex_valid
#print axioms rowsThenIndex_all_bound
#print axioms prepared_rows_certificate

end ACGFinitePreparedRowsCost
