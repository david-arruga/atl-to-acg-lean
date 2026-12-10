import ATLExecutable
import ACGMinimalSupports

/-!
Executable transition instantiation and exact minimal supports for the finite
ACG arena. References are resolved BEFORE supports are compared, so aliases of
the same destination do not masquerade as distinct obligations. Coalition codes
remain explicit; injectivity of their semantic decoding is proved for the
compiler's Boolean membership codes, not imposed as an unproved input condition.

This module does not yet enumerate strategic moves or construct the whole arena.
Local support reduction is distinguished from transport of winning strategies.
-/
namespace ACGExecutableTransition

open ATLExecutable ACGMinimalSupports

variable {P C R Q Agt : Type}

/-- Computable strategic atoms: the target is already a resolved state. -/
inductive Atom (C Q : Type)
  | silent : Q → Atom C Q
  | box : Q → C → Atom C Q
  | diamond : Q → C → Atom C Q
  deriving DecidableEq, Repr

def Atom.decode (coal : C → Agt → Prop) : Atom C Q → StrategicAtom Q Agt
  | .silent q => .silent q
  | .box q A => .box q (coal A)
  | .diamond q A => .diamond q (coal A)

theorem Atom.decode_injective (coal : C → Agt → Prop)
    (hc : Function.Injective coal) : Function.Injective (Atom.decode (Q := Q) coal) := by
  intro x y h
  cases x <;> cases y <;> simp_all [Atom.decode, hc.eq_iff]

/-- Negative literals invert the letter bit; constants retain their truth bit. -/
def literalValue (negative value : Bool) : Bool := if negative then !value else value

theorem literalValue_correct (negative value : Bool) :
    literalValue negative value = true ↔ ATLCompilation.signedTruth negative (value = true) := by
  cases negative <;> cases value <;> simp [literalValue, ATLCompilation.signedTruth]

/-- Evaluate only propositional tests. Strategic and silent atoms retain the
compiler's coalition code and resolved destination; no extra complement occurs. -/
def evaluate (resolve : R → Q) (letter : P → Bool) :
    Schema P C R → PosBool (Atom C Q)
  | .truth b => if b then .top else .bot
  | .test b p => if literalValue b (letter p) then .top else .bot
  | .silent r => .var (.silent (resolve r))
  | .box r A => .var (.box (resolve r) A)
  | .diamond r A => .var (.diamond (resolve r) A)
  | .conj f g => .and (evaluate resolve letter f) (evaluate resolve letter g)
  | .disj f g => .or (evaluate resolve letter f) (evaluate resolve letter g)

/-- Equality to the EXISTING semantic evaluator, not a newly invented semantics. -/
theorem evaluate_correct (coal : C → Agt → Prop) (resolve : R → Q)
    (letter : P → Bool) (d : Schema P C R) :
    mapPosBool (Atom.decode coal) (evaluate resolve letter d) =
      evalWith coal resolve (fun p => letter p = true) d := by
  induction d with
  | truth b => cases b <;> rfl
  | test b p =>
    cases b <;> cases hp : letter p <;>
      simp [evaluate, evalWith, literalValue, ATLCompilation.signedTruth, hp, mapPosBool]
  | silent r => rfl
  | box r A => rfl
  | diamond r A => rfl
  | conj f g ihf ihg => simp only [evaluate, mapPosBool, evalWith, ihf, ihg]
  | disj f g ihf ihg => simp only [evaluate, mapPosBool, evalWith, ihf, ihg]

def supports [DecidableEq C] [DecidableEq Q] (resolve : R → Q)
    (letter : P → Bool) (d : Schema P C R) : Finset (Finset (Atom C Q)) :=
  minimalSupports (evaluate resolve letter d)

theorem supports_exact [DecidableEq C] [DecidableEq Q] (resolve : R → Q)
    (letter : P → Bool) (d : Schema P C R) (H : Finset (Atom C Q)) :
    H ∈ supports resolve letter d ↔
      H ⊆ atoms (evaluate resolve letter d) ∧ IsMinimalSupport (evaluate resolve letter d) H :=
  minimalSupports_exact _ _

/-- Every satisfying semantic model contains the interpretation of an enumerated
support, and every such support suffices. This local statement permits arbitrary
code aliases and arbitrary (possibly infinite) semantic valuations. -/
theorem supports_coverage [DecidableEq C] [DecidableEq Q]
    (coal : C → Agt → Prop) (resolve : R → Q) (letter : P → Bool)
    (d : Schema P C R) (L : StrategicAtom Q Agt → Prop) :
    evalPosBool L (evalWith coal resolve (fun p => letter p = true) d) ↔
      ∃ H ∈ supports resolve letter d, ∀ a ∈ H, L (Atom.decode coal a) := by
  rw [← evaluate_correct coal resolve letter d, eval_map, eval_iff_minimalSupport]
  rfl

/-- Exact semantic minimality needs faithful coalition codes. This theorem is
proof-only: equality on Prop-valued strategic atoms is not an execution oracle. -/
theorem supports_decoded_exact [DecidableEq C] [DecidableEq Q]
    [DecidableEq (StrategicAtom Q Agt)] (coal : C → Agt → Prop)
    (hc : Function.Injective coal) (resolve : R → Q) (letter : P → Bool)
    (d : Schema P C R) (K : Finset (StrategicAtom Q Agt)) :
    IsMinimalSupport (evalWith coal resolve (fun p => letter p = true) d) K ↔
      ∃ H ∈ supports resolve letter d, H.image (Atom.decode coal) = K := by
  constructor
  · intro hK
    obtain ⟨H, hH, hHK⟩ :=
      (supports_coverage coal resolve letter d (fun a => a ∈ K)).mp hK.1
    have hsub : H.image (Atom.decode coal) ⊆ K := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact hHK x hx
    have hs := minimalSupport_image (Atom.decode coal) (Atom.decode_injective coal hc)
      (evaluate resolve letter d) H ((mem_minimalSupports_iff _ _).mp hH)
    rw [evaluate_correct coal resolve letter d] at hs
    exact ⟨H, hH, Finset.Subset.antisymm hsub (hK.2 _ hsub hs.1)⟩
  · rintro ⟨H, hH, rfl⟩
    have hs := minimalSupport_image (Atom.decode coal) (Atom.decode_injective coal hc)
      (evaluate resolve letter d) H ((mem_minimalSupports_iff _ _).mp hH)
    rw [evaluate_correct coal resolve letter d] at hs
    exact hs

/-- The actual Boolean coalition interface has faithful decoding. -/
theorem decodeCoal_injective : Function.Injective (@decodeCoal Agt) := by
  intro A B h
  funext a
  have ha := congrFun h a
  change (A a = true) = (B a = true) at ha
  cases hA : A a <;> cases hB : B a <;> simp_all

/-- No external injectivity hypothesis for the compiler's native coalition codes.
The target resolver may identify references: resolution already happened first. -/
theorem boolean_supports_decoded_exact [Fintype Agt] [DecidableEq Q]
    [DecidableEq (StrategicAtom Q Agt)] (resolve : R → Q) (letter : P → Bool)
    (d : Schema P (CoalitionCode Agt) R) (K : Finset (StrategicAtom Q Agt)) :
    IsMinimalSupport (evalWith decodeCoal resolve (fun p => letter p = true) d) K ↔
      ∃ H ∈ supports resolve letter d, H.image (Atom.decode decodeCoal) = K :=
  supports_decoded_exact decodeCoal decodeCoal_injective resolve letter d K

/-- The small local shape is specific to emit; arbitrary Boolean formulas can
have many minimal supports. These are cardinality bounds, not runtime claims. -/
theorem emit_shape_bounds (resolve : R → Q) (letter : P → Bool)
    (flip : C → C) (neg : R → R) (self : R) (d : Node P C R) :
    candidateBound (evaluate resolve letter (emit flip neg self d)) ≤ 2 ∧
      supportBound (evaluate resolve letter (emit flip neg self d)) ≤ 2 := by
  cases d with
  | truth b => cases b <;> simp [emit, evaluate, candidateBound, supportBound]
  | lit b p =>
    cases b <;> cases hp : letter p <;>
      simp [emit, evaluate, literalValue, hp, candidateBound, supportBound]
  | conj f g => simp [emit, evaluate, candidateBound, supportBound]
  | disj f g => simp [emit, evaluate, candidateBound, supportBound]
  | next b A f => cases b <;> simp [emit, evaluate, candidateBound, supportBound]
  | globally b A f => cases b <;> simp [emit, evaluate, candidateBound, supportBound]
  | «until» b A f g => cases b <;> simp [emit, evaluate, candidateBound, supportBound]

theorem emit_supports_bounds [DecidableEq C] [DecidableEq Q]
    (resolve : R → Q) (letter : P → Bool) (flip : C → C) (neg : R → R)
    (self : R) (d : Node P C R) :
    (supports resolve letter (emit flip neg self d)).card ≤ 2 ∧
      ∀ H ∈ supports resolve letter (emit flip neg self d), H.card ≤ 2 := by
  have hb := emit_shape_bounds resolve letter flip neg self d
  exact ⟨(minimalSupports_card_le _).trans hb.1,
    fun H hH => (minimalSupports_support_card_le _ H hH).trans hb.2⟩

/-- Direct entry point for the EXISTING occurrence-based compiled program. -/
def programSupports [DecidableEq C] (flip : C → C) (p : Program P C)
    (q : ProgramState p) (letter : P → Bool) : Finset (Finset (Atom C (ProgramState p))) :=
  supports (resolveRef p) letter (programSchema flip p q)

theorem programSupports_coverage [DecidableEq C] (coal : C → Agt → Prop)
    (flip : C → C) (p : Program P C) (q : ProgramState p) (letter : P → Bool)
    (L : StrategicAtom (ProgramState p) Agt → Prop) :
    evalPosBool L ((programACG coal flip p).delta q (fun a => letter a = true)) ↔
      ∃ H ∈ programSupports flip p q letter, ∀ a ∈ H, L (Atom.decode coal a) :=
  supports_coverage coal (resolveRef p) letter (programSchema flip p q) L

theorem programSupports_bounds [DecidableEq C] (flip : C → C)
    (p : Program P C) (q : ProgramState p) (letter : P → Bool) :
    (programSupports flip p q letter).card ≤ 2 ∧
      ∀ H ∈ programSupports flip p q letter, H.card ≤ 2 :=
  emit_supports_bounds (resolveRef p) letter flip negRef (stateRef q) (programNode p q)

namespace Regression

def letter (_ : Nat) : Bool := false

example : supports (id : Nat → Nat) letter (.test false 0 : Schema Nat Bool Nat) = ∅ := by decide
example : supports (id : Nat → Nat) letter (.test true 0 : Schema Nat Bool Nat) = {∅} := by decide
example : supports (id : Nat → Nat) (fun _ : Nat => true)
    (.test true 0 : Schema Nat Bool Nat) = ∅ := by decide
example : supports (id : Nat → Nat) letter (.truth true : Schema Nat Bool Nat) = {∅} := by decide
example : supports (id : Nat → Nat) letter
    (.disj (.silent 2) (.silent 3) : Schema Nat Bool Nat) = {{.silent 2}, {.silent 3}} := by decide
example : supports (fun _ : Nat => 0) letter
    (.conj (.silent 2) (.silent 3) : Schema Nat Bool Nat) = {{.silent 0}} := by decide
example : supports (id : Nat → Nat) letter
    (emit Bool.not (fun r => r + 1) 8 (Node.globally true true 2 : Node Nat Bool Nat)) =
    {{.silent 3}, {.diamond 8 false}} := by decide
example : supports (id : Nat → Nat) letter
    (emit Bool.not (fun r => r + 1) 8 (Node.until false true 2 4 : Node Nat Bool Nat)) =
    {{.silent 4}, {.silent 2, .box 8 true}} := by decide
example : supports (id : Nat → Nat) letter
    (emit Bool.not (fun r => r + 1) 8 (Node.until true true 2 4 : Node Nat Bool Nat)) =
    {{.silent 5, .silent 3}, {.silent 5, .diamond 8 false}} := by decide

def literalProgram : Program Nat Bool := compileInput (.prop 0)

example : programSupports Bool.not literalProgram (initialState literalProgram)
    (fun _ => true) = {∅} := by decide
example : programSupports Bool.not literalProgram (initialState literalProgram)
    (fun _ => false) = ∅ := by decide

end Regression

#print axioms Atom.decode_injective
#print axioms literalValue_correct
#print axioms evaluate_correct
#print axioms supports_exact
#print axioms supports_coverage
#print axioms supports_decoded_exact
#print axioms decodeCoal_injective
#print axioms boolean_supports_decoded_exact
#print axioms emit_shape_bounds
#print axioms emit_supports_bounds
#print axioms programSupports_coverage
#print axioms programSupports_bounds
end ACGExecutableTransition