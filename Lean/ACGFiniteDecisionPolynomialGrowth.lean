import ACGFiniteExplicitDecisionBound

/-!
Exact polynomial coefficients in the formula size and a conservative cubic
upper envelope for the already instrumented decision procedure. Nothing here
claims a cubic lower bound or that a faster implementation is impossible.
With a fixed CGS/listing and fixed prices the coefficient is independent of the
formula. With variable agents the explicit coalition argument is still 2^|Agt|.
This is a source-operation counter theorem, not a physical-runtime theorem.
-/
namespace ACGFiniteDecisionPolynomialGrowth

open ATLExecutable ACGFiniteEnumeration ACGFiniteMoveVolume
open ACGFiniteEnumerationSize ACGFiniteInputDecision
open ACGFiniteGlobalEnumeration ACGFiniteExplicitDecisionBound
open ACGFiniteRowBudgetEnvelope ACGFiniteProgramSupportCost

structure FormulaCoefficients where
  constant : Nat
  linear : Nat
  quadratic : Nat
  cubic : Nat

/-- All coefficients are natural numbers and depend only on the CGS-size
parameters and prices. The factored definitions avoid a long monomial listing. -/
def formulaCoefficients (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices) (M c s : Nat) : FormulaCoefficients :=
  let alpha := 4 * (1 + 2 * c)
  let d0 := M + 2
  let ell := (12 + alpha + 8 * M * c) * s
  let b0 := 104 + prep.flip + 5 * prep.letter + 5 * prep.resolve + 2 * prep.union + 8 * prep.subset
  let t := row.supportTest + row.outcome + 36
  let e := row.stateEq + 3
  let z := row.vertexEq + 3
  let v := a.vertexEq + 3
  let w0 := 29 + t * d0 + e * d0 * d0 + z * (d0 + 1) * (d0 + 1)
  let w1 := t * alpha + 2 * e * d0 * alpha + 2 * z * (d0 + 1) * alpha
  let w2 := (e + z) * alpha * alpha
  let v0 := 59 + 25 * s + 4 * v
  let v1 := 32 + 4 * (10 + 19 * c) +
    (4 * (b0 + 43) + 7 * alpha + 8 * (6 + a.moveQuery + a.flipQuery + 13 * M) * c) * s +
    7 * ell + 4 * v * ell
  let v2 := 32 * s + v * ell * ell
  let C0 := b0 + a.moveQuery + a.flipQuery + w0 + 47 + k
  let C1 := 16 + w1
  let C2 := w2
  let n1 := 32 * c * M
  let m1 := 76 * c * M
  let h := k + 603
  ⟨45 + v0 + 2 * C0 + 4 * h,
    5 + v1 + n1 * C0 + 2 * C1 + 7 * m1 + 2 * h * (n1 + m1),
    v2 + n1 * C1 + 2 * C2 + h * n1 * m1,
    n1 * C2⟩

/-- Kernel-checked algebraic identity, not a sampled polynomial fit. -/
theorem inputPolynomial_coefficients (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices) (N M c s : Nat) :
    inputPolynomial k prep a row N M c s =
      let b := formulaCoefficients k prep a row M c s
      b.constant + b.linear * N + b.quadratic * (N * N) + b.cubic * (N * N * N) := by
  simp only [inputPolynomial, programPolynomial, vertexPolynomial, programSupportBudget,
    rowEnvelope_polynomial, localWidth, formulaCoefficients]
  ring

/-- A uniform constant independent of N for fixed M,c,s and prices.
The condition N>=1 follows from every actual Input; no semantic assumption. -/
theorem inputPolynomial_cubic_bound (k : Nat) (prep : ACGFiniteProgramSupportCost.Prices)
    (a : AccessPrices) (row : ACGFiniteDirectRowCost.Prices) (N M c s : Nat)
    (hN : 1 ≤ N) :
    inputPolynomial k prep a row N M c s ≤
      inputPolynomial k prep a row 1 M c s * N ^ 3 := by
  let b := formulaCoefficients k prep a row M c s
  have h2 : N ≤ N * N := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N hN
  have h3 : N * N ≤ N * N * N := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N * N) hN
  have t0 := Nat.mul_le_mul_left b.constant (hN.trans (h2.trans h3))
  have t1 := Nat.mul_le_mul_left b.linear (h2.trans h3)
  have t2 := Nat.mul_le_mul_left b.quadratic h3
  rw [inputPolynomial_coefficients, inputPolynomial_coefficients]
  change b.constant + b.linear * N + b.quadratic * (N * N) + b.cubic * (N * N * N) ≤ _
  nlinarith only [t0, t1, t2]

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- The conservative formula-size envelope applies to the SAME full execution.
Its coefficient displays the agent count instead of silently treating it as fixed. -/
theorem decideInputTimed_cubic_formula_bound (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    (decideInputTimed C f k prep a row E letter).2 ≤
      inputPolynomial k prep a row 1 (moveVolume C E)
        (2 ^ Fintype.card Agt) (Fintype.card S) * (inputNodeCount f) ^ 3 := by
  have h := (decideInputTimed_polynomial_bound C f k prep a row E letter).trans
    (inputPolynomial_cubic_bound k prep a row (inputNodeCount f)
      (moveVolume C E) E.coalitions.length E.states.length (inputNodeCount_pos f))
  simpa only [listing_coalitions_length C E, listing_states_card C E] using h

/-- Semantic decision and cubic-in-formula upper envelope, for a fixed finite
CGS/listing and prices. The coefficient is NOT uniform in those parameters. -/
theorem fixed_cgs_cubic_certificate (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    ((decideInputTimed C f k prep a row E letter).1 = true ↔
      models C C.s0 (inputMeaning decodeCoal f)) ∧
    (decideInputTimed C f k prep a row E letter).2 ≤
      inputPolynomial k prep a row 1 (moveVolume C E)
        (2 ^ Fintype.card Agt) (Fintype.card S) * (inputNodeCount f) ^ 3 :=
  ⟨decideInputTimed_iff_models C f k prep a row E letter hletter,
    decideInputTimed_cubic_formula_bound C f k prep a row E letter⟩

-- Checks of pure bound expressions. These do NOT run a new solver or benchmark.
example : inputPolynomial 1 ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1⟩ ⟨1, 1, 1, 1⟩
    1 1 2 1 = 6515918 := by decide
example : rowEnvelope ⟨1, 1, 1, 1⟩ 0 = 33 := by decide

#print axioms inputPolynomial_coefficients
#print axioms inputPolynomial_cubic_bound
#print axioms decideInputTimed_cubic_formula_bound
#print axioms fixed_cgs_cubic_certificate

end ACGFiniteDecisionPolynomialGrowth
