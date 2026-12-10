import ACGFiniteGlobalEnumerationCost

/-!
From a compiled Program and explicit Listing to canonical vertices and indexed
successor rows. No completed vertex list, source-index list, RowJob list or
successor row is an input. One generated atom cache is passed to every support
job. Sources are processed by a native list traversal: no hidden vertexAt lookup
or uncharged finRange is used in the executable pipeline.

Move queries retain the explicit abstract AccessPrices contract; construction
of the supplied Listing and its machine implementation is NOT certified here.
Owner/Buchi vectors, vector packaging and execution of the solver are the next
interface, not silently included in this result. The output is still lists.
-/
namespace ACGFiniteGlobalRowsCost

open ATLExecutable ACGFiniteMoves ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteListCost ACGFiniteDirectRowCost ACGFinitePreparedRowsCost
open ACGFiniteDirectAdjacency ACGFiniteDirectIndexCost ACGFiniteMoveVolume
open ACGFiniteGlobalEnumeration ACGFiniteGlobalEnumerationCost ACGFiniteProgramSupportCost
open BuchiSolver.Worklist

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Prepare every job constructor; atoms are a shared cache, not regenerated.
State supports are actually computed. Every strategic input-list query is charged. -/
def prepareJobTimed (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (E : Listing C) (letter : S → P → Bool)
    (atoms : List (ACGFiniteEnumeration.ExecAtom p)) : Vertex C p → RowJob C p × Nat
  | .state qs =>
      let h := programSupportTimed prep p qs.1 (letter qs.2)
      (.state qs.2 h.1, h.2 + 2)
  | .support sh => (.support sh.1 sh.2 atoms, 2)
  | .atom (s, .silent q) => (.silent s q, 2)
  | .atom (s, .box q A) =>
      (.box s q A (E.moves A s), a.moveQuery + a.flipQuery + 2)
  | .atom (s, .diamond q A) =>
      (.diamond s q A (E.moves (flipCoal A) s), a.moveQuery + a.flipQuery + 2)
  | .boxChoice v =>
      (.boxResponse v.1 v.2.1 v.2.2.1 v.2.2.2 (E.moves (flipCoal v.2.2.1) v.1),
        a.moveQuery + a.flipQuery + 2)
  | .diaChoice v =>
      (.diaResponse v.1 v.2.1 v.2.2.1 v.2.2.2 (E.moves v.2.2.1 v.1),
        a.moveQuery + a.flipQuery + 2)
  | .top => (.top, 2)
  | .bot => (.bot, 2)

@[simp] theorem prepareJobTimed_value (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool) (v : Vertex C p) :
    (prepareJobTimed C p prep a E letter (atomCodeList C p E) v).1 = jobOf C p E letter v := by
  cases v with
  | state qs => rcases qs with ⟨q, s⟩; simp [prepareJobTimed, jobOf]
  | support sh => rfl
  | atom sa => rcases sa with ⟨s, x⟩; cases x <;> rfl
  | boxChoice v => rfl
  | diaChoice v => rfl
  | top => rfl
  | bot => rfl

def localJobBudget (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (r : Nat) : Nat := programSupportBudget prep r + a.moveQuery + a.flipQuery + 2

theorem prepareJobTimed_bound (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool)
    (atoms : List (ACGFiniteEnumeration.ExecAtom p)) (v : Vertex C p) :
    (prepareJobTimed C p prep a E letter atoms v).2 ≤ localJobBudget prep a p.store.next := by
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      have h := programSupportTimed_bound prep p q (letter s)
      simp only [prepareJobTimed, localJobBudget]
      omega
  | atom sa =>
      rcases sa with ⟨s, x⟩
      cases x <;> simp [prepareJobTimed, localJobBudget] <;> omega
  | _ => simp [prepareJobTimed, localJobBudget] <;> omega

def prepareJobsTimed (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (E : Listing C) (letter : S → P → Bool)
    (atoms : List (ACGFiniteEnumeration.ExecAtom p)) (vs : List (Vertex C p)) :
    List (RowJob C p) × Nat :=
  traverseTimed (prepareJobTimed C p prep a E letter atoms) vs

@[simp] theorem prepareJobsTimed_value (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool) (vs : List (Vertex C p)) :
    (prepareJobsTimed C p prep a E letter (atomCodeList C p E) vs).1 =
      vs.map (jobOf C p E letter) := by
  simp only [prepareJobsTimed, traverseTimed_value, prepareJobTimed_value]

private theorem chargeSum_constant {X : Type} (k : Nat) (xs : List X) :
    chargeSum (fun _ => k) xs = k * xs.length := by
  induction xs with
  | nil => simp [chargeSum]
  | cons x xs ih => simp [chargeSum, ih, Nat.mul_add, Nat.add_comm]

def jobsPreparationBudget (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (r n : Nat) : Nat := 1 + (localJobBudget prep a r + 3) * n

theorem prepareJobsTimed_bound (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (E : Listing C) (letter : S → P → Bool)
    (atoms : List (ACGFiniteEnumeration.ExecAtom p)) (vs : List (Vertex C p)) :
    (prepareJobsTimed C p prep a E letter atoms vs).2 ≤
      jobsPreparationBudget prep a p.store.next vs.length := by
  have h := traverseTimed_bound (prepareJobTimed C p prep a E letter atoms)
    (fun _ => localJobBudget prep a p.store.next) vs
    (fun v _ => prepareJobTimed_bound C p prep a E letter atoms v)
  simpa only [prepareJobsTimed, chargeSum_constant, jobsPreparationBudget] using h

/-- Proof-only reindexing of the source order. The executable code simply walks
its vertex list; it does not build this finRange or repeatedly call vertexAt. -/
theorem canonical_jobs_eq_native (E : Listing C) (letter : S → P → Bool) :
    rowJobs C p E letter (List.finRange (ArenaSize C p E letter)) =
      (vertexList C p E letter).map (jobOf C p E letter) := by
  have henum : (List.finRange (ArenaSize C p E letter)).map
      (vertexAt C p E letter) = vertexList C p E letter := by
    unfold vertexAt
    exact List.map_get_finRange (vertexList C p E letter)
  calc
    _ = ((List.finRange (ArenaSize C p E letter)).map
        (vertexAt C p E letter)).map (jobOf C p E letter) := by
          simp only [rowJobs, List.map_map, Function.comp_def]
    _ = _ := congrArg (List.map (jobOf C p E letter)) henum

structure IndexedRows where
  vertices : List (Vertex C p)
  rows : List (List Nat)

/-- All four stages really execute; intermediate computed data are shared. -/
def prepareIndexedRowsTimed (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) : IndexedRows C p × Nat :=
  let vs := prepareVerticesTimed C p prep a E letter
  let jobs := prepareJobsTimed C p prep a E letter vs.1.atoms vs.1.vertices
  let rs := rowsThenIndexTimed C p k row vs.1.vertices jobs.1
  (⟨vs.1.vertices, rs.1⟩, vs.2 + jobs.2 + rs.2 + 2)

@[simp] theorem prepareIndexedRowsTimed_vertices (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    (prepareIndexedRowsTimed C p k prep a row E letter).1.vertices = vertexList C p E letter := by
  simp [prepareIndexedRowsTimed]

/-- Exact source and target order agrees with the already verified direct arena. -/
theorem prepareIndexedRowsTimed_rows (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) :
    (prepareIndexedRowsTimed C p k prep a row E letter).1.rows =
      (List.finRange (ArenaSize C p E letter)).map
        (fun i => (directSuccRow C p E letter i).map Fin.val) := by
  simp only [prepareIndexedRowsTimed, prepareVerticesTimed_atoms, prepareVerticesTimed_vertices,
    prepareJobsTimed_value, ← canonical_jobs_eq_native]
  exact rowsThenIndex_value C p k row E letter _

def globalRowsBudget (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) : Nat :=
  vertexBudget prep a p.store.next (moveVolume C E) E.coalitions.length E.states.length +
  jobsPreparationBudget prep a p.store.next (ArenaSize C p E letter) +
  jobsBudget C p row (rowJobs C p E letter (List.finRange (ArenaSize C p E letter))) +
  (1 + 4 * ArenaSize C p E letter + AdjacencyCost.edgeCount (adjacency C p E letter) *
    (4 + (k + 3) * ArenaSize C p E letter)) + 3

theorem prepareIndexedRowsTimed_bound (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) :
    (prepareIndexedRowsTimed C p k prep a row E letter).2 ≤
      globalRowsBudget C p k prep a row E letter := by
  have hv := prepareVerticesTimed_bound C p prep a E letter
  have hj := prepareJobsTimed_bound C p prep a E letter (atomCodeList C p E) (vertexList C p E letter)
  have hr := rowsThenIndex_all_bound C p k row E letter
  simp only [prepareIndexedRowsTimed, prepareVerticesTimed_atoms, prepareVerticesTimed_vertices,
    prepareJobsTimed_value, ← canonical_jobs_eq_native, globalRowsBudget]
  change _ ≤ jobsPreparationBudget prep a p.store.next (ArenaSize C p E letter) at hj
  omega

theorem prepareIndexedRowsTimed_valid (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) (xs : List Nat)
    (hx : xs ∈ (prepareIndexedRowsTimed C p k prep a row E letter).1.rows)
    (j : Nat) (hj : j ∈ xs) : j < ArenaSize C p E letter := by
  rw [prepareIndexedRowsTimed_rows] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
  exact v.isLt

/-- Result and cost for the SAME composed execution and inputs. -/
theorem global_rows_certificate (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) :
    (prepareIndexedRowsTimed C p k prep a row E letter).1.vertices = vertexList C p E letter ∧
    (prepareIndexedRowsTimed C p k prep a row E letter).1.rows =
      (List.finRange (ArenaSize C p E letter)).map
        (fun i => (directSuccRow C p E letter i).map Fin.val) ∧
    (prepareIndexedRowsTimed C p k prep a row E letter).2 ≤ globalRowsBudget C p k prep a row E letter :=
  ⟨prepareIndexedRowsTimed_vertices C p k prep a row E letter,
    prepareIndexedRowsTimed_rows C p k prep a row E letter,
    prepareIndexedRowsTimed_bound C p k prep a row E letter⟩

example (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (E : Listing C) (letter : S → P → Bool) (atoms : List (ACGFiniteEnumeration.ExecAtom p)) :
    (prepareJobsTimed C p prep a E letter atoms [.top, .bot]).2 = 11 := by rfl

example (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (E : Listing C) (letter : S → P →Bool) (atoms : List (ACGFiniteEnumeration.ExecAtom p))
    (s : S) (H : Finset (ACGFiniteEnumeration.ExecAtom p)) :
    prepareJobTimed C p prep a E letter atoms (.support (s, H)) = (.support s H atoms, 2) := by rfl

#print axioms prepareJobTimed_value
#print axioms prepareJobTimed_bound
#print axioms prepareJobsTimed_value
#print axioms prepareJobsTimed_bound
#print axioms canonical_jobs_eq_native
#print axioms prepareIndexedRowsTimed_vertices
#print axioms prepareIndexedRowsTimed_rows
#print axioms prepareIndexedRowsTimed_bound
#print axioms prepareIndexedRowsTimed_valid
#print axioms global_rows_certificate

end ACGFiniteGlobalRowsCost
