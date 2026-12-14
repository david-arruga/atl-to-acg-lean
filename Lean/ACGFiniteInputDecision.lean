import ACGFiniteProgramDecision

/-!
# From coded ATL syntax to a Boolean decision

The compiler normalizes the formula and builds a single symbolic program. The arena uses
that program directly and instantiates transitions during construction. The input supplies
finite listings and Boolean labels; the counter excludes parsing and listing generation.
-/
namespace ACGFiniteInputDecision

open ATLExecutable ACGFiniteEnumeration ACGFiniteGlobalEnumeration
open ACGFiniteProgramDecision ACGFinitePipeline

/-- Normalize the input and allocate the program. The build theorem supplies its
well-formedness proof. -/
def compileInputProgramTimed {P CC : Type} (f : Input P CC) : Program P CC × Nat :=
  let n := normalizeTimed f false
  let b := buildTimed n.1 (emptyStore P CC)
  let p : Program P CC := {
    store := b.1.store
    root := b.1.root
    root_bound := b.1.root_bound
    wellFormed := by
      dsimp [b]
      rw [buildTimed_value]
      exact build_empty_wellFormed n.1 }
  (p, n.2 + b.2 + 1)

@[simp] theorem compileInputProgramTimed_value {P CC : Type} (f : Input P CC) :
    (compileInputProgramTimed f).1 = compileInput f := by
  simp only [compileInputProgramTimed, normalizeTimed_value, buildTimed_value,
    compileInput, compileProgram]

/-- Front-end record-operation bound. This stage retains a Program; it is not
the separate materialized-table compiler, whose emission cost remains distinct. -/
theorem compileInputProgramTimed_bound {P CC : Type} (f : Input P CC) :
    (compileInputProgramTimed f).2 ≤ 4 * inputNodeCount f + 1 := by
  have hs := normalizeInput_size f false
  have ht := temporalCount_le_size (normalizeInput f false)
  simp only [compileInputProgramTimed, normalizeTimed_cost, normalizeTimed_value,
    buildTimed_cost]
  omega

theorem compileInputProgramTimed_linear {P CC : Type} (f : Input P CC) :
    (compileInputProgramTimed f).2 ≤ 5 * inputNodeCount f := by
  have h := compileInputProgramTimed_bound f
  have hp := inputNodeCount_pos f
  omega

variable {P Agt S : Type}
variable (C : CGS P Agt S)
variable [Fintype Agt] [DecidableEq Agt] [Fintype S] [DecidableEq S]

/-- Compile the formula, construct its acceptance game and return the initial decision bit
and total counter. -/
def decideInputTimed (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    Bool × Nat :=
  let p := compileInputProgramTimed f
  let d := runProgramTimed C p.1 k prep a row E letter
  (d.1, p.2 + d.2 + 1)

@[simp] theorem decideInputTimed_value (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    (decideInputTimed C f k prep a row E letter).1 =
      (runProgramTimed C (compileInput f) k prep a row E letter).1 := by
  simp only [decideInputTimed, compileInputProgramTimed_value]

/-- Specification-side budget; compileInput occurs here to describe the sizes
of the canonical result, not as an uncharged second compilation in the body. -/
def inputDecisionBudget (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) : Nat :=
  5 * inputNodeCount f + programDecisionBudget C (compileInput f) k prep a row E letter + 1

theorem decideInputTimed_bound (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool) :
    (decideInputTimed C f k prep a row E letter).2 ≤
      inputDecisionBudget C f k prep a row E letter := by
  have hc := compileInputProgramTimed_linear f
  have hd := runProgramTimed_bound C (compileInput f) k prep a row E letter
  simp only [decideInputTimed, compileInputProgramTimed_value, inputDecisionBudget]
  omega

/-- The Boolean decision agrees with satisfaction of the formula obtained by decoding the
coalition masks. -/
theorem decideInputTimed_iff_models (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    (decideInputTimed C f k prep a row E letter).1 = true ↔
      models C C.s0 (inputMeaning decodeCoal f) := by
  rw [decideInputTimed_value,
    runProgramTimed_iff_accepts C (compileInput f) k prep a row E letter hletter]
  exact boolean_input_accepts_iff f C

/-- Correctness and the composed counter bound for one call to `decideInputTimed`. -/
theorem input_decision_certificate (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    ((decideInputTimed C f k prep a row E letter).1 = true ↔
      models C C.s0 (inputMeaning decodeCoal f)) ∧
    (decideInputTimed C f k prep a row E letter).2 ≤
      inputDecisionBudget C f k prep a row E letter :=
  ⟨decideInputTimed_iff_models C f k prep a row E letter hletter,
    decideInputTimed_bound C f k prep a row E letter⟩

/-- Logical specialization to ATL formulas. Execution uses Boolean coalition codes rather
than deciding arbitrary membership predicates. -/
theorem atl_decision_certificate (f : ATLForm P Agt) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    ((decideInputTimed C (encodeInput encodeCoal f) k prep a row E letter).1 = true ↔
      models C C.s0 f) ∧
    (decideInputTimed C (encodeInput encodeCoal f) k prep a row E letter).2 ≤
      5 * ATLCompilation.inputSize f + programDecisionBudget C (encodedProgram f) k prep a row E letter + 1 := by
  simpa only [inputDecisionBudget, encodeInput_size,
    encodeInput_meaning decodeCoal encodeCoal encodeCoal_correct, encodedProgram] using
    input_decision_certificate C (encodeInput encodeCoal f) k prep a row E letter hletter

example : (compileInputProgramTimed (.prop 0 : Input Nat Unit)).2 = 4 := by decide
example : (compileInputProgramTimed (.neg (.prop 0) : Input Nat Unit)).2 = 5 := by decide

#print axioms compileInputProgramTimed_value
#print axioms compileInputProgramTimed_bound
#print axioms compileInputProgramTimed_linear
#print axioms decideInputTimed_value
#print axioms decideInputTimed_bound
#print axioms decideInputTimed_iff_models
#print axioms input_decision_certificate
#print axioms atl_decision_certificate

end ACGFiniteInputDecision
