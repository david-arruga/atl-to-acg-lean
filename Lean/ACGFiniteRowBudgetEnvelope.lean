import ACGFiniteInputDecision

/-!
Proof-only elimination of the generated-row sum from the total cost budget.
No executable function, semantic hypothesis or previous bound is changed.
The envelope deliberately retains pre-deduplication input widths; a scan of
the full atom universe cannot be charged only for its surviving atoms.
-/
namespace ACGFiniteRowBudgetEnvelope

open ATLExecutable ACGFiniteArena ACGFiniteEnumeration ACGFiniteAdjacency
open ACGFiniteEnumerationSize ACGFiniteMoveVolume ACGFiniteListCost
open ACGFiniteDirectRowCost ACGFinitePreparedRowsCost ACGFiniteGlobalRowsCost
open ACGFiniteGlobalCostPrimitives

/-- Sum of safe bounds for the raw-row cases. d bounds each local input list. -/
def rawEnvelope (c : ACGFiniteDirectRowCost.Prices) (d : Nat) : Nat :=
  (5 + 7 * d) + (7 + (c.supportTest + 11) * d) +
    (mapDedupBudget c.stateEq c.outcome d + 6 + 7 * d) + 2

def rowEnvelope (c : ACGFiniteDirectRowCost.Prices) (d : Nat) : Nat :=
  rawEnvelope c d + dedupBudget c.vertexEq (d + 1) + 1

/-- Closed polynomial form, including both levels of deduplication. -/
theorem rowEnvelope_polynomial (c : ACGFiniteDirectRowCost.Prices) (d : Nat) :
    rowEnvelope c d = 29 + (c.supportTest + c.outcome + 36) * d +
      (c.stateEq + 3) * d * d + (c.vertexEq + 3) * (d + 1) * (d + 1) := by
  unfold rowEnvelope rawEnvelope mapDedupBudget dedupBudget
  ring

theorem mapDedupBudget_mono (keq kout : Nat) {n m : Nat} (h : n ≤ m) :
    mapDedupBudget keq kout n ≤ mapDedupBudget keq kout m := by
  exact Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left (kout + 3) h) 2)
    (dedupBudget_mono keq h)

theorem rowEnvelope_mono (c : ACGFiniteDirectRowCost.Prices) {n m : Nat} (h : n ≤ m) :
    rowEnvelope c n ≤ rowEnvelope c m := by
  have h7 := Nat.mul_le_mul_left 7 h
  have ht := Nat.mul_le_mul_left (c.supportTest + 11) h
  have hd := mapDedupBudget_mono c.stateEq c.outcome h
  have hv := dedupBudget_mono c.vertexEq (Nat.add_le_add_right h 1)
  unfold rowEnvelope rawEnvelope
  omega

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

theorem rawBudget_le_envelope (c : ACGFiniteDirectRowCost.Prices)
    (j : RowJob C p) (d : Nat) (h : rawSize C p j ≤ d + 1) :
    ACGFiniteDirectRowCost.rawBudget C p c j ≤ rawEnvelope c d := by
  cases j with
  | state s hs =>
      have hn : hs.length ≤ d := by simpa only [rawSize, Nat.add_le_add_iff_right] using h
      have hx := Nat.mul_le_mul_left 7 hn
      simp only [ACGFiniteDirectRowCost.rawBudget, rawEnvelope]
      omega
  | support s H atoms =>
      have hn : atoms.length ≤ d := by simpa only [rawSize, Nat.add_le_add_iff_right] using h
      have hx := Nat.mul_le_mul_left (c.supportTest + 11) hn
      simp only [ACGFiniteDirectRowCost.rawBudget, rawEnvelope]
      omega
  | box s q A ms =>
      have hn : ms.length ≤ d := by simpa only [rawSize, Nat.add_le_add_iff_right] using h
      have hx := Nat.mul_le_mul_left 7 hn
      simp only [ACGFiniteDirectRowCost.rawBudget, rawEnvelope]
      omega
  | diamond s q A ms =>
      have hn : ms.length ≤ d := by simpa only [rawSize, Nat.add_le_add_iff_right] using h
      have hx := Nat.mul_le_mul_left 7 hn
      simp only [ACGFiniteDirectRowCost.rawBudget, rawEnvelope]
      omega
  | boxResponse s q A mu ms =>
      have hn : ms.length ≤ d := by simpa only [rawSize, Nat.add_le_add_iff_right] using h
      have hx := Nat.mul_le_mul_left 7 hn
      have hd := mapDedupBudget_mono c.stateEq c.outcome hn
      simp only [ACGFiniteDirectRowCost.rawBudget, rawEnvelope]
      omega
  | diaResponse s q A nu ms =>
      have hn : ms.length ≤ d := by simpa only [rawSize, Nat.add_le_add_iff_right] using h
      have hx := Nat.mul_le_mul_left 7 hn
      have hd := mapDedupBudget_mono c.stateEq c.outcome hn
      simp only [ACGFiniteDirectRowCost.rawBudget, rawEnvelope]
      omega
  | silent s q => simp only [ACGFiniteDirectRowCost.rawBudget, rawEnvelope]; omega
  | top => simp only [ACGFiniteDirectRowCost.rawBudget, rawEnvelope]; omega
  | bot => simp only [ACGFiniteDirectRowCost.rawBudget, rawEnvelope]; omega

theorem jobBudget_le_envelope (c : ACGFiniteDirectRowCost.Prices)
    (j : RowJob C p) (d : Nat) (h : rawSize C p j ≤ d + 1) :
    jobBudget C p c j ≤ rowEnvelope c d :=
  Nat.add_le_add_right
    (Nat.add_le_add (rawBudget_le_envelope C p c j d h) (dedupBudget_mono c.vertexEq h)) 1

/-- r stored pairs, c coalition masks and M joint-move volume. -/
def localWidth (r c M : Nat) : Nat := 2 + (2 * r) * (1 + 2 * c) + M

theorem canonical_rawSize_bound (E : Listing C) (letter : S → P → Bool)
    (v : Vertex C p) :
    rawSize C p (jobOf C p E letter v) ≤
      localWidth p.store.next E.coalitions.length (moveVolume C E) + 1 := by
  have ha : (atomCodeList C p E).length =
      (2 * p.store.next) * (1 + 2 * E.coalitions.length) := by
    rw [atomCodeList_length C p E, programStateList_length]
  cases v with
  | state qs =>
      rcases qs with ⟨q, s⟩
      have h := programSupportList_length_le_two (p := p) q (letter s)
      simp only [jobOf, rawSize, localWidth]
      omega
  | support sh =>
      rcases sh with ⟨s, H⟩
      simp only [jobOf, rawSize, localWidth, ha]
      omega
  | atom sa =>
      rcases sa with ⟨s, x⟩
      cases x with
      | silent q => simp [jobOf, rawSize, localWidth]
      | box q A =>
          have h := listing_moves_le_volume C E A s
          simp only [jobOf, rawSize, localWidth]
          omega
      | diamond q A =>
          have h := listing_moves_le_volume C E (flipCoal A) s
          simp only [jobOf, rawSize, localWidth]
          omega
  | boxChoice x =>
      rcases x with ⟨s, q, A, mu⟩
      have h := listing_moves_le_volume C E (flipCoal A) s
      simp only [jobOf, rawSize, localWidth]
      omega
  | diaChoice x =>
      rcases x with ⟨s, q, A, nu⟩
      have h := listing_moves_le_volume C E A s
      simp only [jobOf, rawSize, localWidth]
      omega
  | top => simp [jobOf, rawSize, localWidth]
  | bot => simp [jobOf, rawSize, localWidth]

theorem canonical_jobBudget_bound (c : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) (v : Vertex C p) :
    jobBudget C p c (jobOf C p E letter v) ≤
      rowEnvelope c (localWidth p.store.next E.coalitions.length (moveVolume C E)) :=
  jobBudget_le_envelope C p c _ _ (canonical_rawSize_bound C p E letter v)

/-- Removes the semantic dependence of the budget on generated rows. -/
theorem canonical_jobsBudget_bound (c : ACGFiniteDirectRowCost.Prices)
    (E : Listing C) (letter : S → P → Bool) :
    jobsBudget C p c (rowJobs C p E letter (List.finRange (ArenaSize C p E letter))) ≤
      1 + (rowEnvelope c (localWidth p.store.next E.coalitions.length (moveVolume C E)) + 3) *
        ArenaSize C p E letter := by
  rw [canonical_jobs_eq_native]
  have h : ∀ vs : List (Vertex C p),
      chargeSum (fun j => jobBudget C p c j + 3) (vs.map (jobOf C p E letter)) ≤
        (rowEnvelope c (localWidth p.store.next E.coalitions.length (moveVolume C E)) + 3) *
          vs.length := by
    intro vs
    induction vs with
    | nil => simp [chargeSum]
    | cons v vs ih =>
        have hv := canonical_jobBudget_bound C p c E letter v
        simp only [List.map_cons, chargeSum, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
  exact Nat.add_le_add_left (h (vertexList C p E letter)) 1

#print axioms rowEnvelope_polynomial
#print axioms mapDedupBudget_mono
#print axioms rowEnvelope_mono
#print axioms rawBudget_le_envelope
#print axioms jobBudget_le_envelope
#print axioms canonical_rawSize_bound
#print axioms canonical_jobBudget_bound
#print axioms canonical_jobsBudget_bound

end ACGFiniteRowBudgetEnvelope
