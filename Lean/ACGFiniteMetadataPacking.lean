import ACGFiniteVectorPackingCost

/-!
Owner/Buchi computation and packing of three actual vectors. The Buchi test
on a state includes the instrumented store-node lookup; it is not priced as a
constant oracle. Other bounded constructor tests have an abstract charge 2.
The list-to-array builders and all Nat-to-Fin traversals are charged.

The dimension and index bounds are proofs, not unverified input assertions.
The vectors consume the supplied lists. No call to the reference adjacency,
vertex enumeration, or Vector.ofFn is made by these executable functions.
-/
namespace ACGFiniteMetadataPacking

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteListCost
open ACGFiniteProgramSupportCost ACGFiniteVectorPackingCost
open ACGFiniteDirectIndexCost.ListIndex

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [DecidableEq S]

def buchiBitTimed : Vertex C p → Bool × Nat
  | .state qs =>
      let t := programNodeTimed p qs.1
      (acceptingBit t.1, t.2 + 2)
  | .top => (true, 2)
  | _ => (false, 2)

@[simp] theorem buchiBitTimed_value (v : Vertex C p) :
    (buchiBitTimed C p v).1 = buchiBit C p v := by
  cases v <;> simp [buchiBitTimed, buchiBit, programAccepting]

theorem buchiBitTimed_bound (v : Vertex C p) :
    (buchiBitTimed C p v).2 ≤ 8 + 4 * p.store.next := by
  cases v with
  | state qs =>
      have h := programNodeTimed_bound p qs.1
      simp only [buchiBitTimed]
      omega
  | _ => simp only [buchiBitTimed]; omega

def buchiListTimed (vs : List (Vertex C p)) : List Bool × Nat :=
  traverseTimed (buchiBitTimed C p) vs

@[simp] theorem buchiListTimed_value (vs : List (Vertex C p)) :
    (buchiListTimed C p vs).1 = vs.map (buchiBit C p) := by
  simp [buchiListTimed, traverseTimed_value]

theorem buchiListTimed_bound (vs : List (Vertex C p)) :
    (buchiListTimed C p vs).2 ≤ 1 + (11 + 4 * p.store.next) * vs.length := by
  induction vs with
  | nil => simp [buchiListTimed, traverseTimed]
  | cons v vs ih =>
      have hv := buchiBitTimed_bound C p v
      change (buchiBitTimed C p v).2 + (buchiListTimed C p vs).2 + 3 ≤ _
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

structure PackedVectors (n : Nat) where
  owner : Vector Bool n
  buchi : Vector Bool n
  succ : Vector (List (Fin n)) n

/-- n is an externally computed dimension. hvs/hrs and index validity are
proof-only; the body does not recompute vertexList, List.length or finRange. -/
def packVectorsTimed {n : Nat} (vs : List (Vertex C p)) (rows : List (List Nat))
    (hvs : vs.length = n) (hrs : rows.length = n)
    (hvalid : ∀ xs ∈ rows, ∀ j ∈ xs, j < n) : PackedVectors n × Nat :=
  let own := mapTimed 2 (ownerAcc C p) vs
  let b := buchiListTimed C p vs
  let rs := finRowsTimed n rows hvalid
  let ov := vectorTimed own.1 (by simpa [own] using hvs)
  let bv := vectorTimed b.1 (by simpa [b] using hvs)
  let sv := vectorTimed rs.1 (by rw [finRowsTimed_length]; exact hrs)
  (⟨ov.1, bv.1, sv.1⟩, own.2 + b.2 + rs.2 + ov.2 + bv.2 + sv.2 + 4)

@[simp] theorem packVectorsTimed_owner {n : Nat}
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hvs : vs.length = n) (hrs : rows.length = n)
    (hvalid : ∀ xs ∈ rows, ∀ j ∈ xs, j < n) :
    (packVectorsTimed C p vs rows hvs hrs hvalid).1.owner.toList = vs.map (ownerAcc C p) := by
  simp [packVectorsTimed]

@[simp] theorem packVectorsTimed_buchi {n : Nat}
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hvs : vs.length = n) (hrs : rows.length = n)
    (hvalid : ∀ xs ∈ rows, ∀ j ∈ xs, j < n) :
    (packVectorsTimed C p vs rows hvs hrs hvalid).1.buchi.toList = vs.map (buchiBit C p) := by
  simp [packVectorsTimed]

@[simp] theorem packVectorsTimed_succ {n : Nat}
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hvs : vs.length = n) (hrs : rows.length = n)
    (hvalid : ∀ xs ∈ rows, ∀ j ∈ xs, j < n) :
    (packVectorsTimed C p vs rows hvs hrs hvalid).1.succ.toList =
      (finRowsTimed n rows hvalid).1 := by
  simp [packVectorsTimed]

@[simp] theorem packVectorsTimed_succ_values {n : Nat}
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hvs : vs.length = n) (hrs : rows.length = n)
    (hvalid : ∀ xs ∈ rows, ∀ j ∈ xs, j < n) :
    (packVectorsTimed C p vs rows hvs hrs hvalid).1.succ.toList.map (List.map Fin.val) = rows := by
  rw [packVectorsTimed_succ, finRowsTimed_value]

/-- All metadata and representation conversion costs, excluding preparation
of the vertex/row input lists. rowMass counts each converted target once. -/
def packingBudget (r n m : Nat) : Nat := 13 + (29 + 4 * r) * n + 3 * m

theorem packVectorsTimed_bound {n : Nat}
    (vs : List (Vertex C p)) (rows : List (List Nat))
    (hvs : vs.length = n) (hrs : rows.length = n)
    (hvalid : ∀ xs ∈ rows, ∀ j ∈ xs, j < n) :
    (packVectorsTimed C p vs rows hvs hrs hvalid).2 ≤
      packingBudget p.store.next n (rowMass rows) := by
  have hb := buchiListTimed_bound C p vs
  simp only [packVectorsTimed, mapTimed_cost, vectorTimed_cost,
    mapTimed_value, buchiListTimed_value, List.length_map,
    finRowsTimed_cost, finRowsTimed_length, hvs, hrs, packingBudget] at *
  nlinarith

/-- Packing the untyped projections of any valid Fin rows recovers the exact
rows, not just their sets. -/
theorem packVectorsTimed_succ_roundtrip {n : Nat}
    (vs : List (Vertex C p)) (rows : List (List (Fin n)))
    (hvs : vs.length = n) (hrs : (rows.map (List.map Fin.val)).length = n)
    (hv : ∀ xs ∈ rows.map (List.map Fin.val), ∀ j ∈ xs, j < n) :
    (packVectorsTimed C p vs (rows.map (List.map Fin.val)) hvs hrs hv).1.succ.toList = rows := by
  rw [packVectorsTimed_succ, finRowsTimed_roundtrip]

#print axioms buchiBitTimed_value
#print axioms buchiBitTimed_bound
#print axioms buchiListTimed_value
#print axioms buchiListTimed_bound
#print axioms packVectorsTimed_owner
#print axioms packVectorsTimed_buchi
#print axioms packVectorsTimed_succ
#print axioms packVectorsTimed_succ_values
#print axioms packVectorsTimed_bound
#print axioms packVectorsTimed_succ_roundtrip

end ACGFiniteMetadataPacking
