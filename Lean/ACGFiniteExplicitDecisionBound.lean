import ACGFiniteRowBudgetEnvelope
import ACGFiniteInputSolverCost
import Mathlib.Tactic.GCongr

/-!
Closed, input-parameter polynomial for the SAME decideInputTimed execution.
This is a proof-only upper bound on its already verified abstract counter;
no executable definition, semantic assumption or previous theorem is changed.

N = coded formula node count; M = total joint-move volume of the supplied CGS;
c = supplied coalition-list length; s = state-list length. All other arguments
are the explicit abstract query/record prices of the existing implementation.
The final polynomial has no generated rows, supports, vertices or edge sets as
arguments. This conservative envelope is not a tight lower bound, a backend
runtime certificate, or the complexity of the thesis's reduced representation.
-/
namespace ACGFiniteExplicitDecisionBound

open ATLExecutable ACGFiniteEnumeration ACGFiniteAdjacency ACGFiniteEnumerationSize
open ACGFiniteMoveVolume ACGFiniteVertexSize ACGFiniteEdgeFamilies
open ACGFiniteSolverPipelineCost ACGFiniteInputSolverCost
open ACGFiniteListCost ACGFiniteGlobalEnumeration ACGFiniteGlobalEnumerationCost
open ACGFiniteGlobalRowsCost ACGFinitePreparedRowsCost ACGFinitePackedArena
open ACGFiniteProgramDecision ACGFiniteInputDecision ACGFiniteRowBudgetEnvelope
open ACGFiniteProgramSupportCost BuchiSolver.Worklist

/-- Exact polynomial rewriting of the existing vertexBudget, NOT an additional
hypothesis about its value. L counts entries before global deduplication. -/
def vertexPolynomial (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (r M c s : Nat) : Nat :=
  let q := 2 * r
  let atoms := q * (1 + 2 * c)
  let L := (3 * q + atoms + 2 * M * c * q) * s + 2
  45 + 16 * r + (10 + 19 * c) * q +
    (25 + (programSupportBudget prep r + 43) * q + 7 * atoms +
      2 * (6 + a.moveQuery + a.flipQuery + 13 * M) * c * q) * s +
    7 * L + (a.vertexEq + 3) * L * L

theorem vertexBudget_eq_polynomial (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (r M c s : Nat) :
    vertexBudget prep a r M c s = vertexPolynomial prep a r M c s := by
  simp only [vertexBudget, atomsFromStatesBudget, ACGFiniteGlobalEnumerationCost.rawBudget,
    supportFamilyBudget, supportStateBudget, choiceFamilyBudget, choiceStateBudget,
    choiceProgramBudget, choiceLeafBudget, rawSizeUpper, dedupBudget, vertexPolynomial]
  ring

theorem vertexPolynomial_mono_r (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (M c s : Nat) {r R : Nat} (h : r ≤ R) :
    vertexPolynomial prep a r M c s ≤ vertexPolynomial prep a R M c s := by
  dsimp [vertexPolynomial, programSupportBudget]
  gcongr

theorem localWidth_mono_r (c M : Nat) {r R : Nat} (h : r ≤ R) :
    localWidth r c M ≤ localWidth R c M := by
  unfold localWidth
  gcongr

/-- Scalar envelope for runProgramTimed. n,m may then be replaced by their
input-size bounds without referring to the generated adjacency itself. -/
def programPolynomial (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (r M c s n m : Nat) : Nat :=
  vertexPolynomial prep a r M c s + 30 +
    (programSupportBudget prep r + a.moveQuery + a.flipQuery +
      rowEnvelope row (localWidth r c M) + 47 + 4 * r + k) * n +
    7 * m + (k + 603) * (n * m)

theorem programPolynomial_mono (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (M c s : Nat) {r R n n' m m' : Nat}
    (hr : r ≤ R) (hn : n ≤ n') (hm : m ≤ m') :
    programPolynomial k prep a row r M c s n m ≤
      programPolynomial k prep a row R M c s n' m' := by
  have hv := vertexPolynomial_mono_r prep a M c s hr
  have hw := rowEnvelope_mono row (localWidth_mono_r c M hr)
  have hb : programSupportBudget prep r ≤ programSupportBudget prep R := by
    unfold programSupportBudget
    omega
  have hc : programSupportBudget prep r + a.moveQuery + a.flipQuery +
      rowEnvelope row (localWidth r c M) + 47 + 4 * r + k ≤
    programSupportBudget prep R + a.moveQuery + a.flipQuery +
      rowEnvelope row (localWidth R c M) + 47 + 4 * R + k := by omega
  have ht := Nat.mul_le_mul hc hn
  have he := Nat.mul_le_mul_left 7 hm
  have hs := Nat.mul_le_mul_left (k + 603) (Nat.mul_le_mul hn hm)
  unfold programPolynomial
  omega

/-- Only formula/CGS scalar parameters and prices occur here.
r is replaced by 2N, signed program states by 4N, and H = 4N*c*M. -/
def inputPolynomial (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices)
    (N M c s : Nat) : Nat :=
  let H := (4 * N) * c * M
  5 * N + programPolynomial k prep a row (2 * N) M c s (8 * H + 2) (19 * H + 2) + 1

/-- Readable factored expression of the closed polynomial. -/
theorem inputPolynomial_expanded (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices) (N M c s : Nat) :
    inputPolynomial k prep a row N M c s =
      let r := 2 * N
      let H := (4 * N) * c * M
      let n := 8 * H + 2
      let m := 19 * H + 2
      5 * N + 31 + vertexPolynomial prep a r M c s +
        (programSupportBudget prep r + a.moveQuery + a.flipQuery +
          rowEnvelope row (localWidth r c M) + 47 + 4 * r + k) * n +
        7 * m + (k + 603) * (n * m) := by
  simp only [inputPolynomial, programPolynomial]
  ring

variable {P Agt S : Type}
variable (C : CGS P Agt S) (p : Program P (CoalitionCode Agt))
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- The only newly bounded data-dependent summand is the already accounted-for
jobsBudget. Everything else is algebraic normalization of the previous bound. -/
theorem programDecisionBudget_le_polynomial (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    programDecisionBudget C p k prep a row E letter ≤
      programPolynomial k prep a row p.store.next (moveVolume C E)
        E.coalitions.length E.states.length (ArenaSize C p E letter)
        (AdjacencyCost.edgeCount (adjacency C p E letter)) := by
  have hj := canonical_jobsBudget_bound C p row E letter
  simp only [programDecisionBudget, pointedBudget, arenaBudget, globalRowsBudget,
    jobsPreparationBudget, localJobBudget, programPolynomial, vertexBudget_eq_polynomial]
  nlinarith only [hj]

theorem compiled_arena_bounds (f : Input P (CoalitionCode Agt))
    (E : Listing C) (letter : S → P → Bool) :
    (compileInput f).store.next ≤ 2 * inputNodeCount f ∧
    ArenaSize C (compileInput f) E letter ≤
      8 * ((4 * inputNodeCount f) * E.coalitions.length * moveVolume C E) + 2 ∧
    AdjacencyCost.edgeCount (adjacency C (compileInput f) E letter) ≤
      19 * ((4 * inputNodeCount f) * E.coalitions.length * moveVolume C E) + 2 := by
  have hr := compileInput_linear_states f
  have hH := arenaVolume_compileInput_le C f E
  have hn : ArenaSize C (compileInput f) E letter ≤
      8 * arenaVolume C (compileInput f) E + 2 := by
    simpa [arenaVolume] using vertexList_length_le_eight C (compileInput f) E letter
  have hm : AdjacencyCost.edgeCount (adjacency C (compileInput f) E letter) ≤
      19 * arenaVolume C (compileInput f) E + 2 := by
    simpa [arenaVolume] using edgeCount_le_nineteen C (compileInput f) E letter
  simp only [inputArenaVolumeUpper, coalitionCount] at hH
  exact ⟨by omega, hn.trans (by omega), hm.trans (by omega)⟩

/-- The composed budget itself is bounded, not just a separately counted run. -/
theorem inputDecisionBudget_le_polynomial (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    inputDecisionBudget C f k prep a row E letter ≤
      inputPolynomial k prep a row (inputNodeCount f) (moveVolume C E)
        E.coalitions.length E.states.length := by
  obtain ⟨hr, hn, hm⟩ := compiled_arena_bounds C f E letter
  have hp := (programDecisionBudget_le_polynomial C (compileInput f) k prep a row E letter).trans
    (programPolynomial_mono k prep a row (moveVolume C E) E.coalitions.length E.states.length hr hn hm)
  exact Nat.add_le_add_right (Nat.add_le_add_left hp (5 * inputNodeCount f)) 1

theorem decideInputTimed_polynomial_bound (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    (decideInputTimed C f k prep a row E letter).2 ≤
      inputPolynomial k prep a row (inputNodeCount f) (moveVolume C E)
        E.coalitions.length E.states.length :=
  (decideInputTimed_bound C f k prep a row E letter).trans
    (inputDecisionBudget_le_polynomial C f k prep a row E letter)

theorem listing_states_card (E : Listing C) : E.states.length = Fintype.card S := by
  have hset : E.states.toFinset = (Finset.univ : Finset S) := by
    ext s
    simp [E.states_complete]
  calc
    E.states.length = E.states.toFinset.card := (List.toFinset_card_of_nodup E.states_nodup).symm
    _ = Fintype.card S := by rw [hset, Finset.card_univ]

/-- Agent/state counts are exposed; no fixed-agent assumption is introduced. -/
theorem input_polynomial_certificate (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    ((decideInputTimed C f k prep a row E letter).1 = true ↔
      models C C.s0 (inputMeaning decodeCoal f)) ∧
    (decideInputTimed C f k prep a row E letter).2 ≤
      inputPolynomial k prep a row (inputNodeCount f) (moveVolume C E)
        (2 ^ Fintype.card Agt) (Fintype.card S) := by
  constructor
  · exact decideInputTimed_iff_models C f k prep a row E letter hletter
  · simpa only [listing_coalitions_length C E, listing_states_card C E] using
      decideInputTimed_polynomial_bound C f k prep a row E letter

/-- Logical representability of abstract ATL, not an executable Prop encoder. -/
theorem atl_polynomial_certificate (f : ATLForm P Agt) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    ((decideInputTimed C (encodeInput encodeCoal f) k prep a row E letter).1 = true ↔
      models C C.s0 f) ∧
    (decideInputTimed C (encodeInput encodeCoal f) k prep a row E letter).2 ≤
      inputPolynomial k prep a row (ATLCompilation.inputSize f) (moveVolume C E)
        (2 ^ Fintype.card Agt) (Fintype.card S) := by
  simpa only [encodeInput_size, encodeInput_meaning decodeCoal encodeCoal encodeCoal_correct] using
    input_polynomial_certificate C (encodeInput encodeCoal f) k prep a row E letter hletter

#print axioms vertexBudget_eq_polynomial
#print axioms vertexPolynomial_mono_r
#print axioms localWidth_mono_r
#print axioms programPolynomial_mono
#print axioms inputPolynomial_expanded
#print axioms programDecisionBudget_le_polynomial
#print axioms compiled_arena_bounds
#print axioms inputDecisionBudget_le_polynomial
#print axioms decideInputTimed_polynomial_bound
#print axioms listing_states_card
#print axioms input_polynomial_certificate
#print axioms atl_polynomial_certificate

end ACGFiniteExplicitDecisionBound
