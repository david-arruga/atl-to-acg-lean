import ACGFiniteMetadataPacking

/-!
Complete solver-input construction from Program + Listing + Boolean letter.
The runtime dimension is measured on the GENERATED vertex list and returned
with the vectors. No runtime ArenaSize/reference enumeration is needed to obtain
that dimension. Canonical lists/adjacency appear only in specifications/proofs.

prepareArenaTimed returns an actual Adjacency and Buchi vector whose dimension
is the computed size. Bounds, row totality and no duplicates are derived from
the generated-row theorems, not checked by dropping malformed data. Packing
consumes the computed rows and adds its counter to global preparation.

The contract still excludes compiling Program, constructing/parsing Listing,
the initial-position search and running the solver. Query and Array.push prices
remain the explicit abstract-operation model, not physical runtime guarantees.
-/
namespace ACGFinitePackedArena

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteDirectAdjacency ACGFiniteDirectSolver ACGFiniteGlobalRowsCost
open ACGFiniteGlobalEnumeration ACGFiniteVectorPackingCost ACGFiniteMetadataPacking
open ACGFiniteDirectIndexCost.ListIndex BuchiSolver.Worklist

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

structure SolverInput (n : Nat) where
  arena : Adjacency n
  buchi : Vector Bool n

/-- Proof-only canonical reference for the natural target lists. -/
def canonicalRows (E : Listing C) (letter : S → P → Bool) : List (List Nat) :=
  (List.finRange (ArenaSize C p E letter)).map
    (fun i => (directSuccRow C p E letter i).map Fin.val)

@[simp] theorem canonicalRows_length (E : Listing C) (letter : S → P → Bool) :
    (canonicalRows C p E letter).length = ArenaSize C p E letter := by
  simp [canonicalRows]

theorem canonicalRows_valid (E : Listing C) (letter : S → P → Bool)
    (xs : List Nat) (hx : xs ∈ canonicalRows C p E letter) (j : Nat) (hj : j ∈ xs) :
    j < ArenaSize C p E letter := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
  exact v.isLt

theorem canonicalRows_nodup (E : Listing C) (letter : S → P → Bool)
    (xs : List Nat) (hx : xs ∈ canonicalRows C p E letter) : xs.Nodup := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  apply List.Nodup.map
  · intro a b h
    exact Fin.ext h
  · exact directSuccRow_nodup C p E letter i

theorem canonicalRows_nonempty (E : Listing C) (letter : S → P → Bool)
    (xs : List Nat) (hx : xs ∈ canonicalRows C p E letter) : xs ≠ [] := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj⟩ := directSuccRow_nonempty C p E letter i
  intro he
  have hm : j.val ∈ (directSuccRow C p E letter i).map Fin.val :=
    List.mem_map.mpr ⟨j, hj, rfl⟩
  rw [he] at hm
  exact List.not_mem_nil hm

/-- toList is used in proofs only. No array-to-list conversion runs in assemble. -/
private theorem succ_mem_toList {n : Nat} (v : PackedVectors n) (i : Fin n) :
    v.succ[i.val] ∈ v.succ.toList := by
  simpa using List.get_mem v.succ.toList ⟨i.val, by simp⟩

private theorem succ_nodup {n : Nat} (v : PackedVectors n) (rows : List (List Nat))
    (hval : v.succ.toList.map (List.map Fin.val) = rows)
    (hn : ∀ xs ∈ rows, xs.Nodup) (i : Fin n) : v.succ[i.val].Nodup := by
  have hm : (v.succ[i.val].map Fin.val) ∈ rows := by
    rw [← hval]
    exact List.mem_map.mpr ⟨_, succ_mem_toList v i, rfl⟩
  exact (hn _ hm).of_map

private theorem succ_total {n : Nat} (v : PackedVectors n) (rows : List (List Nat))
    (hval : v.succ.toList.map (List.map Fin.val) = rows)
    (ht : ∀ xs ∈ rows, xs ≠ []) (i : Fin n) : ∃ j, j ∈ v.succ[i.val] := by
  have hm : (v.succ[i.val].map Fin.val) ∈ rows := by
    rw [← hval]
    exact List.mem_map.mpr ⟨_, succ_mem_toList v i, rfl⟩
  have hne := ht _ hm
  cases hs : v.succ[i.val] with
  | nil => exact False.elim (hne (by simp [hs]))
  | cons j js => exact ⟨j, by simp [hs]⟩

/-- Only the supplied vectors are placed in the record; graph obligations are
proof fields and therefore do not cause a second graph construction. -/
def assemble {n : Nat} (v : PackedVectors n) (rows : List (List Nat))
    (hval : v.succ.toList.map (List.map Fin.val) = rows)
    (hn : ∀ xs ∈ rows, xs.Nodup) (ht : ∀ xs ∈ rows, xs ≠ []) : SolverInput n where
  arena := {
    owner := v.owner
    succ := v.succ
    nodup := succ_nodup v rows hval hn
    total := succ_total v rows hval ht }
  buchi := v.buchi

private theorem solverInput_eq {n : Nat} (a b : SolverInput n)
    (ho : a.arena.owner = b.arena.owner) (hs : a.arena.succ = b.arena.succ)
    (hb : a.buchi = b.buchi) : a = b := by
  cases a with
  | mk ga ba =>
    cases b with
    | mk gb bb =>
      cases ga
      cases gb
      cases ho
      cases hs
      cases hb
      rfl

private theorem vector_ofFn_list {X : Type} {n : Nat} (f : Fin n → X) :
    (Vector.ofFn f).toList = (List.finRange n).map f := by
  rw [Vector.toList_ofFn]
  apply List.ext_getElem <;> simp

private theorem vector_ofFn_on_list {X Y : Type} (xs : List X) (f : X → Y) :
    (Vector.ofFn (fun i : Fin xs.length => f (xs.get i))).toList = xs.map f := by
  rw [Vector.toList_ofFn]
  simpa only [List.map_ofFn, Function.comp_def, List.get_eq_getElem] using
    congrArg (List.map f) (List.ofFn_getElem (xs := xs))

theorem canonicalRows_mass (E : Listing C) (letter : S → P → Bool) :
    rowMass (canonicalRows C p E letter) = AdjacencyCost.edgeCount (adjacency C p E letter) := by
  have h : ∀ is : List (VertexIndex C p E letter),
      rowMass (is.map (fun i => (directSuccRow C p E letter i).map Fin.val)) =
      AdjacencyCost.rowEntries (directAdjacency C p E letter) is := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
        simpa only [List.map_cons, rowMass, List.length_map, AdjacencyCost.rowEntries,
          directAdjacency, directSuccessorVector, Vector.getElem_ofFn] using
          congrArg ((directSuccRow C p E letter i).length + ·) ih
  exact (h _).trans (direct_edgeCount_eq C p E letter)

/-- Dimension-parametric stage. The caller supplies a computed dimension and
its proof; no length traversal or canonical enumeration runs in this helper. -/
def packSizedTimed (E : Listing C) (letter : S → P → Bool)
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hv : vs = vertexList C p E letter) (hr : rows = canonicalRows C p E letter)
    {n : Nat} (hsize : vs.length = n) : SolverInput n × Nat :=
  let v := packVectorsTimed C p vs rows hsize
    (by simpa [hv, hr] using hsize)
    (by
      intro xs hx j hj
      have hn : n = ArenaSize C p E letter := by simpa [hv] using hsize.symm
      simpa [hn] using canonicalRows_valid C p E letter xs (hr ▸ hx) j hj)
  (assemble v.1 rows (packVectorsTimed_succ_values C p vs rows _ _ _)
    (by simpa [hr] using canonicalRows_nodup C p E letter)
    (by simpa [hr] using canonicalRows_nonempty C p E letter), v.2 + 1)

/-- Equality of the whole dependent input, including the supplied dimension. -/
theorem packSizedTimed_value (E : Listing C) (letter : S → P → Bool)
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hv : vs = vertexList C p E letter) (hr : rows = canonicalRows C p E letter)
    {n : Nat} (hsize : vs.length = n) :
    (⟨n, (packSizedTimed C p E letter vs rows hv hr hsize).1⟩ : Sigma SolverInput) =
      ⟨ArenaSize C p E letter, ⟨directAdjacency C p E letter, buchiVector C p E letter⟩⟩ := by
  subst vs
  subst rows
  subst n
  apply congrArg (fun x : SolverInput (ArenaSize C p E letter) =>
    (⟨ArenaSize C p E letter, x⟩ : Sigma SolverInput))
  apply solverInput_eq
  · apply Vector.toList_inj.mp
    change (packVectorsTimed C p (vertexList C p E letter) (canonicalRows C p E letter)
      rfl (canonicalRows_length C p E letter) (canonicalRows_valid C p E letter)).1.owner.toList =
        (ownerVector C p E letter).toList
    rw [packVectorsTimed_owner]
    exact (vector_ofFn_on_list (vertexList C p E letter) (ownerAcc C p)).symm
  · apply Vector.toList_inj.mp
    change (packVectorsTimed C p (vertexList C p E letter) (canonicalRows C p E letter)
      rfl (canonicalRows_length C p E letter) (canonicalRows_valid C p E letter)).1.succ.toList =
        (directSuccessorVector C p E letter).toList
    rw [packVectorsTimed_succ]
    calc
      _ = (List.finRange (ArenaSize C p E letter)).map (directSuccRow C p E letter) := by
        simpa only [List.map_map, Function.comp_def, canonicalRows] using
          finRowsTimed_roundtrip
            ((List.finRange (ArenaSize C p E letter)).map (directSuccRow C p E letter))
            (by simpa only [List.map_map, Function.comp_def, canonicalRows] using
              canonicalRows_valid C p E letter)
      _ = _ := (vector_ofFn_list (directSuccRow C p E letter)).symm
  · apply Vector.toList_inj.mp
    change (packVectorsTimed C p (vertexList C p E letter) (canonicalRows C p E letter)
      rfl (canonicalRows_length C p E letter) (canonicalRows_valid C p E letter)).1.buchi.toList =
        (buchiVector C p E letter).toList
    rw [packVectorsTimed_buchi]
    exact (vector_ofFn_on_list (vertexList C p E letter) (buchiBit C p)).symm

theorem packSizedTimed_bound (E : Listing C) (letter : S → P → Bool)
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hv : vs = vertexList C p E letter) (hr : rows = canonicalRows C p E letter)
    {n : Nat} (hsize : vs.length = n) :
    (packSizedTimed C p E letter vs rows hv hr hsize).2 ≤
      packingBudget p.store.next n (rowMass rows) + 1 := by
  have hp := packVectorsTimed_bound C p vs rows hsize
    (by simpa [hv, hr] using hsize)
    (by
      intro xs hx j hj
      have hn : n = ArenaSize C p E letter := by simpa [hv] using hsize.symm
      simpa [hn] using canonicalRows_valid C p E letter xs (hr ▸ hx) j hj)
  exact Nat.add_le_add_right hp 1

/-- The runtime dimension comes from the supplied list, with its traversal charged. -/
def packKnownTimed (E : Listing C) (letter : S → P → Bool)
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hv : vs = vertexList C p E letter) (hr : rows = canonicalRows C p E letter) :
    (Sigma SolverInput) × Nat :=
  let sz := lengthTimed vs
  let d := packSizedTimed C p E letter vs rows hv hr (n := sz.1) (by simp [sz])
  (⟨sz.1, d.1⟩, sz.2 + d.2 + 1)

theorem packKnownTimed_value (E : Listing C) (letter : S → P → Bool)
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hv : vs = vertexList C p E letter) (hr : rows = canonicalRows C p E letter) :
    (packKnownTimed C p E letter vs rows hv hr).1 =
      ⟨ArenaSize C p E letter, ⟨directAdjacency C p E letter, buchiVector C p E letter⟩⟩ :=
  packSizedTimed_value C p E letter vs rows hv hr (by simp)

theorem packKnownTimed_bound (E : Listing C) (letter : S → P → Bool)
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hv : vs = vertexList C p E letter) (hr : rows = canonicalRows C p E letter) :
    (packKnownTimed C p E letter vs rows hv hr).2 ≤
      16 + (32 + 4 * p.store.next) * ArenaSize C p E letter +
        3 * AdjacencyCost.edgeCount (adjacency C p E letter) := by
  have hp := packSizedTimed_bound C p E letter vs rows hv hr
    (n := (lengthTimed vs).1) (by simp)
  simp only [packKnownTimed, lengthTimed_cost]
  simp only [lengthTimed_value, hv, hr, canonicalRows_mass, packingBudget] at hp ⊢
  nlinarith

/-- Actual end product: dependent solver input plus charged construction work. -/
def prepareArenaTimed (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) : (Sigma SolverInput) × Nat :=
  let g := prepareIndexedRowsTimed C p k prep a row E letter
  let d := packKnownTimed C p E letter g.1.vertices g.1.rows
    (prepareIndexedRowsTimed_vertices C p k prep a row E letter)
    (prepareIndexedRowsTimed_rows C p k prep a row E letter)
  (d.1, g.2 + d.2 + 1)

@[simp] theorem prepareArenaTimed_value (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) :
    (prepareArenaTimed C p k prep a row E letter).1 =
      ⟨ArenaSize C p E letter, ⟨directAdjacency C p E letter, buchiVector C p E letter⟩⟩ := by
  simp [prepareArenaTimed, packKnownTimed_value]

def arenaBudget (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) : Nat :=
  globalRowsBudget C p k prep a row E letter +
    17 + (32 + 4 * p.store.next) * ArenaSize C p E letter +
      3 * AdjacencyCost.edgeCount (adjacency C p E letter)

theorem prepareArenaTimed_bound (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) :
    (prepareArenaTimed C p k prep a row E letter).2 ≤ arenaBudget C p k prep a row E letter := by
  have hg := prepareIndexedRowsTimed_bound C p k prep a row E letter
  have hd := packKnownTimed_bound C p E letter
    (prepareIndexedRowsTimed C p k prep a row E letter).1.vertices
    (prepareIndexedRowsTimed C p k prep a row E letter).1.rows
    (prepareIndexedRowsTimed_vertices C p k prep a row E letter)
    (prepareIndexedRowsTimed_rows C p k prep a row E letter)
  simp only [prepareArenaTimed, arenaBudget]
  omega

/-- The same constructed input and the same run's counter are certified. -/
theorem packed_arena_certificate (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) :
    (prepareArenaTimed C p k prep a row E letter).1 =
      ⟨ArenaSize C p E letter, ⟨directAdjacency C p E letter, buchiVector C p E letter⟩⟩ ∧
    (prepareArenaTimed C p k prep a row E letter).2 ≤ arenaBudget C p k prep a row E letter :=
  ⟨prepareArenaTimed_value C p k prep a row E letter,
    prepareArenaTimed_bound C p k prep a row E letter⟩

#print axioms canonicalRows_length
#print axioms canonicalRows_valid
#print axioms canonicalRows_nodup
#print axioms canonicalRows_nonempty
#print axioms canonicalRows_mass
#print axioms packSizedTimed_value
#print axioms packSizedTimed_bound
#print axioms packKnownTimed_value
#print axioms packKnownTimed_bound
#print axioms prepareArenaTimed_value
#print axioms prepareArenaTimed_bound
#print axioms packed_arena_certificate

end ACGFinitePackedArena
