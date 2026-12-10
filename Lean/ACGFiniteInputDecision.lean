import ACGFiniteProgramDecision

/-!
Concrete coded ATL Input -> Program -> generated arena -> initial lookup -> YES/NO.

compileInputProgramTimed reuses the verified normalizeTimed and buildTimed and
retains their actual Program. It does NOT call the table-producing compileTimed
and then recompile. The old symbolic-table compiler remains unchanged. The
current arena route emits/evaluates local transitions during its own preparation;
those costs have already been included there. No unused symbolic table is built.

The entry point is executable on coded Input and the explicit finite Listing.
The final theorem on predicate-valued ATL is only a logical specialization via
encodeCoal; no executable test for arbitrary Prop is claimed. Listing generation,
parsing, physical runtime and concrete callback implementations remain outside
the cost contract. The bound is composed but not yet simplified to input sizes.
-/
namespace ACGFiniteInputDecision

open ATLExecutable ACGFiniteEnumeration ACGFiniteGlobalEnumeration
open ACGFiniteProgramDecision ACGFinitePipeline

/-- Normalize and allocate the actual Program once. Well-formedness is erased
proof data supplied by the existing build correctness theorem. -/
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

/-- One actual complete execution from coded syntax. The Program returned by
the timed compiler is the Program consumed by the arena/decision pipeline. -/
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

/-- The executable-facing semantic theorem. Input coalitions are Boolean codes;
the meaning is the existing ATL formula obtained by decoding those codes. -/
theorem decideInputTimed_iff_models (f : Input P (CoalitionCode Agt)) (k : Nat)
    (prep : ACGFiniteProgramSupportCost.Prices) (a : AccessPrices)
    (row : ACGFiniteDirectRowCost.Prices) (E : Listing C) (letter : S → P → Bool)
    (hletter : ∀ s x, letter s x = true ↔ C.labeling s x) :
    (decideInputTimed C f k prep a row E letter).1 = true ↔
      models C C.s0 (inputMeaning decodeCoal f) := by
  rw [decideInputTimed_value,
    runProgramTimed_iff_accepts C (compileInput f) k prep a row E letter hletter]
  exact boolean_input_accepts_iff f C

/-- Correct decision and full COMPOSED counter bound for the same call.
No already-built graph, initial position or winning region is supplied as input. -/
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

/-- Abstract ATL specialization of the SAME executable pipeline. The encoder
is a mathematical representability bridge, not an executable Prop parser. -/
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
