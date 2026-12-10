import ACG

/-! Foundations for the revised ATL compiler. This module deliberately does not
import Centraltheorem2: its legacy axioms cannot justify the new results. -/
namespace ATLCompilation

/-- true means an outer negation; strategic operands remain normalized positively. -/
inductive Form (P Agt : Type)
  | truth : Bool → Form P Agt
  | lit : Bool → P → Form P Agt
  | conj : Form P Agt → Form P Agt → Form P Agt
  | disj : Form P Agt → Form P Agt → Form P Agt
  | next : Bool → (Agt → Prop) → Form P Agt → Form P Agt
  | globally : Bool → (Agt → Prop) → Form P Agt → Form P Agt
  | until : Bool → (Agt → Prop) → Form P Agt → Form P Agt → Form P Agt

def signedTruth (negative : Bool) (p : Prop) : Prop :=
  if negative then ¬ p else p

def Holds {P Agt S : Type} (C : CGS P Agt S) (s : S) : Form P Agt → Prop
  | .truth b => b = true
  | .lit b p => signedTruth b (C.labeling s p)
  | .conj f g => Holds C s f ∧ Holds C s g
  | .disj f g => Holds C s f ∨ Holds C s g
  | .next b A f => signedTruth b
      (∃ mu : CoalitionMove C A s, ∀ t, moveOutcome C A s mu t → Holds C t f)
  | .globally b A f => signedTruth b
      (∃ F : Strategy C A, ∀ path, out_paths C A s F path → ∀ i, Holds C (path i) f)
  | .until b A f g => signedTruth b
      (∃ F : Strategy C A, ∀ path, out_paths C A s F path →
        ∃ i, Holds C (path i) g ∧ ∀ j, j < i → Holds C (path j) f)

/-- Polarity recursion eliminates Boolean negations, never exchanges coalitions. -/
def normalize {P Agt : Type} : ATLForm P Agt → Bool → Form P Agt
  | .top, b => .truth (!b)
  | .bot, b => .truth b
  | .prop p, b => .lit b p
  | .neg f, b => normalize f (!b)
  | .or f g, b => if b then .conj (normalize f true) (normalize g true)
      else .disj (normalize f false) (normalize g false)
  | .ax A f, b => .next b A (normalize f false)
  | .ag A f, b => .globally b A (normalize f false)
  | .au A f g, b => .until b A (normalize f false) (normalize g false)

theorem normalize_correct {P Agt S : Type} (C : CGS P Agt S)
    (f : ATLForm P Agt) (b : Bool) (s : S) :
    Holds C s (normalize f b) ↔ signedTruth b (models C s f) := by
  classical
  induction f generalizing b s with
  | top => cases b <;> simp [normalize, Holds, signedTruth, models]
  | bot => cases b <;> simp [normalize, Holds, signedTruth, models]
  | prop p => cases b <;> simp [normalize, Holds, signedTruth, models]
  | neg f ih => cases b <;> simp [normalize, models, ih, signedTruth]
  | or f g ihf ihg => cases b <;> simp [normalize, Holds, ihf, ihg, models, signedTruth]
  | ax A f ih => cases b <;> simp [normalize, Holds, ih, models, signedTruth]
  | ag A f ih => cases b <;> simp [normalize, Holds, ih, models, signedTruth]
  | au A f g ihf ihg => cases b <;> simp [normalize, Holds, ihf, ihg, models, signedTruth]

def negate {P Agt : Type} : Form P Agt → Form P Agt
  | .truth b => .truth (!b)
  | .lit b p => .lit (!b) p
  | .conj f g => .disj (negate f) (negate g)
  | .disj f g => .conj (negate f) (negate g)
  | .next b A f => .next (!b) A f
  | .globally b A f => .globally (!b) A f
  | .until b A f g => .until (!b) A f g

theorem negate_involutive {P Agt : Type} (f : Form P Agt) :
    negate (negate f) = f := by
  induction f <;> simp_all [negate]

theorem negate_correct {P Agt S : Type} (C : CGS P Agt S)
    (f : Form P Agt) (s : S) : Holds C s (negate f) ↔ ¬ Holds C s f := by
  classical
  induction f generalizing s with
  | truth b => cases b <;> simp [negate, Holds]
  | lit b p => cases b <;> simp [negate, Holds, signedTruth]
  | conj f g ihf ihg =>
      simp only [negate, Holds, ihf, ihg]
      constructor
      · rintro (hf | hg) ⟨hf', hg'⟩
        · exact hf hf'
        · exact hg hg'
      · intro h
        by_cases hf : Holds C s f
        · exact Or.inr (fun hg => h ⟨hf, hg⟩)
        · exact Or.inl hf
  | disj f g ihf ihg => simp [negate, Holds, ihf, ihg]
  | next b A f ih => cases b <;> simp [negate, Holds, signedTruth]
  | globally b A f ih => cases b <;> simp [negate, Holds, signedTruth]
  | «until» b A f g ihf ihg => cases b <;> simp [negate, Holds, signedTruth]

def inputSize {P Agt : Type} : ATLForm P Agt → Nat
  | .top | .bot | .prop _ => 1
  | .neg f | .ax _ f | .ag _ f => 1 + inputSize f
  | .or f g | .au _ f g => 1 + inputSize f + inputSize g

def nodeCount {P Agt : Type} : Form P Agt → Nat
  | .truth _ | .lit _ _ => 1
  | .next _ _ f | .globally _ _ f => 1 + nodeCount f
  | .conj f g | .disj f g | .until _ _ f g => 1 + nodeCount f + nodeCount g

theorem normalize_size_le {P Agt : Type} (f : ATLForm P Agt) (b : Bool) :
    nodeCount (normalize f b) ≤ inputSize f := by
  induction f generalizing b with
  | top => cases b <;> simp [normalize, nodeCount, inputSize]
  | bot => cases b <;> simp [normalize, nodeCount, inputSize]
  | prop p => cases b <;> simp [normalize, nodeCount, inputSize]
  | neg f ih =>
      simp only [normalize, inputSize]
      have h := ih (!b)
      omega
  | or f g ihf ihg =>
      cases b <;> simp only [normalize, Bool.false_eq_true, ↓reduceIte, nodeCount, inputSize]
      all_goals have hf := ihf true; have hf' := ihf false
      all_goals have hg := ihg true; have hg' := ihg false
      all_goals omega
  | ax A f ih => simpa [normalize, nodeCount, inputSize] using Nat.add_le_add_left (ih false) 1
  | ag A f ih => simpa [normalize, nodeCount, inputSize] using Nat.add_le_add_left (ih false) 1
  | au A f g ihf ihg =>
      simp only [normalize, nodeCount, inputSize]
      have hf := ihf false
      have hg := ihg false
      omega

/-- Explicit finite candidate list, retaining duplicates and historical continuations.
Closure/minimality and transition-target membership are separate proof obligations. -/
def closureCandidates {P Agt : Type} : Form P Agt → List (Form P Agt)
  | f@(.truth _) | f@(.lit _ _) => [f, negate f]
  | f@(.conj g h) | f@(.disj g h) => f :: negate f :: (closureCandidates g ++ closureCandidates h)
  | f@(.next _ _ g) => f :: negate f :: closureCandidates g
  | f@(.globally _ A g) => f :: negate f ::
      .next false A (.globally false A g) :: .next true A (.globally false A g) :: closureCandidates g
  | f@(.until _ A g h) => f :: negate f ::
      .next false A (.until false A g h) :: .next true A (.until false A g h) ::
      (closureCandidates g ++ closureCandidates h)

theorem self_mem_candidates {P Agt : Type} (f : Form P Agt) :
    f ∈ closureCandidates f := by
  cases f <;> simp [closureCandidates]

theorem candidates_length_le {P Agt : Type} (f : Form P Agt) :
    (closureCandidates f).length ≤ 4 * nodeCount f := by
  induction f <;> simp_all only [closureCandidates, List.length_cons,
    List.length_nil, List.length_append, nodeCount] <;> omega

theorem input_candidates_bound {P Agt : Type} (f : ATLForm P Agt) :
    (closureCandidates (normalize f false)).length ≤ 4 * inputSize f :=
  (candidates_length_le _).trans (Nat.mul_le_mul_left 4 (normalize_size_le f false))

/-- Finite occurrence indices; equality of coalitions is not needed for enumeration. -/
abbrev CandidateIndex {P Agt : Type} (f : Form P Agt) := Fin (closureCandidates f).length

def candidateLabel {P Agt : Type} (f : Form P Agt) (i : CandidateIndex f) : Form P Agt :=
  (closureCandidates f)[i.val]

open Classical in
/-- Transition specification on normalized formulas, not yet a compiler on finite indices. -/
noncomputable def deltaSpec {P Agt : Type} :
    Form P Agt → (P → Prop) → PosBool (StrategicAtom (Form P Agt) Agt)
  | .truth true, _ => .top
  | .truth false, _ => .bot
  | .lit b p, sigma => if signedTruth b (sigma p) then .top else .bot
  | .conj f g, _ => .and (.var (.silent f)) (.var (.silent g))
  | .disj f g, _ => .or (.var (.silent f)) (.var (.silent g))
  | .next false A f, _ => .var (.box f A)
  | .next true A f, _ => .var (.diamond (negate f) (complement A))
  | f@(.globally false A g), _ => .and (.var (.silent g)) (.var (.box f A))
  | f@(.globally true A g), _ =>
      .or (.var (.silent (negate g))) (.var (.diamond f (complement A)))
  | f@(.until false A g h), _ =>
      .or (.var (.silent h)) (.and (.var (.silent g)) (.var (.box f A)))
  | f@(.until true A g h), _ => .and (.var (.silent (negate h)))
      (.or (.var (.silent (negate g))) (.var (.diamond f (complement A))))

def buchiSpec {P Agt : Type} : Form P Agt → Prop
  | .globally false _ _ | .until true _ _ _ => True
  | _ => False

/-- A proposed finite compiler output. Existence is not assumed. -/
structure Output (P Agt : Type) where
  stateCount : Nat
  automaton : ACG (P → Prop) Agt (Fin stateCount)

/-- Semantic obligation, quantified over every starting state via run acceptance. -/
def Correct {P Agt : Type} (f : ATLForm P Agt) (out : Output P Agt) : Prop :=
  ∀ (S : Type) (C : CGS P Agt S), C.InThesisScope → ∀ s : S,
    AcceptsCGSByRunFrom C out.automaton out.automaton.q0 s ↔ models C s f

/-- State-count obligation only: this does not assert running time. -/
def LinearStates {P Agt : Type} (compile : ATLForm P Agt → Output P Agt) : Prop :=
  ∃ k : Nat, ∀ f, (compile f).stateCount ≤ k * inputSize f

/-- Concrete regression for the old Boolean dual-without-renaming problem. -/
theorem normalize_neg_or_bot {P Agt : Type} :
    normalize (ATLForm.neg (ATLForm.or (.bot : ATLForm P Agt) .bot)) false =
      .conj (.truth true) (.truth true) := rfl

#print axioms normalize_correct
#print axioms negate_correct
#print axioms negate_involutive
#print axioms normalize_size_le
#print axioms input_candidates_bound

-- Finite closure and indexed compilation.

theorem negate_mem_candidates {P Agt : Type} (f : Form P Agt) :
    negate f ∈ closureCandidates f := by
  cases f <;> simp [closureCandidates]

theorem candidates_negate_iff {P Agt : Type} (f q : Form P Agt) :
    q ∈ closureCandidates (negate f) ↔ q ∈ closureCandidates f := by
  induction f generalizing q <;>
    simp_all [closureCandidates, negate, negate_involutive,
      or_comm, or_left_comm, or_assoc]

theorem candidates_globally_polarity {P Agt : Type} (b : Bool)
    (A : Agt → Prop) (f q : Form P Agt) :
    q ∈ closureCandidates (.globally false A f) ↔
      q ∈ closureCandidates (.globally b A f) := by
  cases b <;> simp [closureCandidates, negate, or_comm, or_left_comm, or_assoc]

theorem candidates_until_polarity {P Agt : Type} (b : Bool)
    (A : Agt → Prop) (f g q : Form P Agt) :
    q ∈ closureCandidates (.until false A f g) ↔
      q ∈ closureCandidates (.until b A f g) := by
  cases b <;> simp [closureCandidates, negate, or_comm, or_left_comm, or_assoc]

/-- Every candidate's entire candidate list stays inside the original list. -/
theorem candidates_trans {P Agt : Type} (f q r : Form P Agt)
    (hq : q ∈ closureCandidates f) (hr : r ∈ closureCandidates q) :
    r ∈ closureCandidates f := by
  induction f generalizing q r with
  | truth b =>
      simp [closureCandidates] at hq
      rcases hq with rfl | rfl
      · exact hr
      · exact (candidates_negate_iff _ _).mp hr
  | lit b p =>
      simp [closureCandidates] at hq
      rcases hq with rfl | rfl
      · exact hr
      · exact (candidates_negate_iff _ _).mp hr
  | conj f g ihf ihg =>
      simp only [closureCandidates, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | rfl | hq | hq
      · exact hr
      · exact (candidates_negate_iff _ _).mp hr
      · have h := ihf q r hq hr
        simp [closureCandidates, h]
      · have h := ihg q r hq hr
        simp [closureCandidates, h]
  | disj f g ihf ihg =>
      simp only [closureCandidates, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | rfl | hq | hq
      · exact hr
      · exact (candidates_negate_iff _ _).mp hr
      · have h := ihf q r hq hr
        simp [closureCandidates, h]
      · have h := ihg q r hq hr
        simp [closureCandidates, h]
  | next b A f ih =>
      simp only [closureCandidates, List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact hr
      · exact (candidates_negate_iff _ _).mp hr
      · have h := ih q r hq hr
        simp [closureCandidates, h]
  | globally b A f ih =>
      simp only [closureCandidates, List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | hq
      · exact hr
      · exact (candidates_negate_iff _ _).mp hr
      · simp only [closureCandidates, List.mem_cons, negate, Bool.not_false] at hr
        rcases hr with rfl | rfl | hr
        · simp [closureCandidates]
        · simp [closureCandidates]
        · apply (candidates_globally_polarity b A f r).mp
          simpa [closureCandidates, negate] using hr
      · simp only [closureCandidates, List.mem_cons, negate, Bool.not_true] at hr
        rcases hr with rfl | rfl | hr
        · simp [closureCandidates]
        · simp [closureCandidates]
        · apply (candidates_globally_polarity b A f r).mp
          simpa [closureCandidates, negate] using hr
      · have h := ih q r hq hr
        simp [closureCandidates, h]
  | «until» b A f g ihf ihg =>
      simp only [closureCandidates, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | rfl | rfl | rfl | hq | hq
      · exact hr
      · exact (candidates_negate_iff _ _).mp hr
      · simp only [closureCandidates, List.mem_cons, negate, Bool.not_false] at hr
        rcases hr with rfl | rfl | hr
        · simp [closureCandidates]
        · simp [closureCandidates]
        · apply (candidates_until_polarity b A f g r).mp
          simpa [closureCandidates, negate] using hr
      · simp only [closureCandidates, List.mem_cons, negate, Bool.not_true] at hr
        rcases hr with rfl | rfl | hr
        · simp [closureCandidates]
        · simp [closureCandidates]
        · apply (candidates_until_polarity b A f g r).mp
          simpa [closureCandidates, negate] using hr
      · have h := ihf q r hq hr
        simp [closureCandidates, h]
      · have h := ihg q r hq hr
        simp [closureCandidates, h]

def atomTarget {Q Agt : Type} : StrategicAtom Q Agt → Q
  | .silent q | .box q _ | .diamond q _ => q

/-- Both Boolean branches are checked, including branches not chosen by a run. -/
def AllTargets {Q Agt : Type} (K : Q → Prop) :
    PosBool (StrategicAtom Q Agt) → Prop
  | .top | .bot => True
  | .var a => K (atomTarget a)
  | .and f g | .or f g => AllTargets K f ∧ AllTargets K g

theorem allTargets_mono {Q Agt : Type} {K L : Q → Prop}
    (h : ∀ q, K q → L q) (d : PosBool (StrategicAtom Q Agt)) :
    AllTargets K d → AllTargets L d := by
  induction d with
  | top => exact id
  | bot => exact id
  | var a => exact h (atomTarget a)
  | and f g ihf ihg => exact fun hx => ⟨ihf hx.1, ihg hx.2⟩
  | or f g ihf ihg => exact fun hx => ⟨ihf hx.1, ihg hx.2⟩

theorem delta_targets_local {P Agt : Type} (f : Form P Agt) (sigma : P → Prop) :
    AllTargets (fun q => q ∈ closureCandidates f) (deltaSpec f sigma) := by
  classical
  cases f with
  | truth b => cases b <;> trivial
  | lit b p =>
      simp only [deltaSpec]
      split <;> trivial
  | conj f g =>
      simp [deltaSpec, AllTargets, atomTarget, closureCandidates, self_mem_candidates]
  | disj f g =>
      simp [deltaSpec, AllTargets, atomTarget, closureCandidates, self_mem_candidates]
  | next b A f =>
      cases b <;> simp [deltaSpec, AllTargets, atomTarget, closureCandidates,
        self_mem_candidates, negate_mem_candidates]
  | globally b A f =>
      cases b <;> simp [deltaSpec, AllTargets, atomTarget, closureCandidates,
        self_mem_candidates, negate_mem_candidates]
  | «until» b A f g =>
      cases b <;> simp [deltaSpec, AllTargets, atomTarget, closureCandidates,
        self_mem_candidates, negate_mem_candidates]

theorem delta_targets_closed {P Agt : Type} (f q : Form P Agt)
    (hq : q ∈ closureCandidates f) (sigma : P → Prop) :
    AllTargets (fun r => r ∈ closureCandidates f) (deltaSpec q sigma) :=
  allTargets_mono (fun r hr => candidates_trans f q r hq hr) _
    (delta_targets_local q sigma)

/-- A list member has an occurrence index, without requiring decidable equality. -/
theorem member_index {X : Type} (xs : List X) (q : X) (hq : q ∈ xs) :
    ∃ i : Fin xs.length, xs[i.val] = q := by
  induction xs with
  | nil => simp at hq
  | cons x xs ih =>
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨⟨0, by simp⟩, rfl⟩
      · obtain ⟨i, hi⟩ := ih hq
        exact ⟨⟨i.val + 1, by simpa using Nat.succ_lt_succ i.isLt⟩, hi⟩

noncomputable def memberIndex {P Agt : Type} (f q : Form P Agt)
    (hq : q ∈ closureCandidates f) : CandidateIndex f :=
  Classical.choose (member_index (closureCandidates f) q hq)

theorem memberIndex_label {P Agt : Type} (f q : Form P Agt)
    (hq : q ∈ closureCandidates f) : candidateLabel f (memberIndex f q hq) = q :=
  Classical.choose_spec (member_index (closureCandidates f) q hq)

open Classical in
/-- Total extension for mapPosBool; the fallback is proved unused on transition atoms. -/
noncomputable def stateIndex {P Agt : Type} (f q : Form P Agt) : CandidateIndex f :=
  if h : q ∈ closureCandidates f then memberIndex f q h
  else memberIndex f f (self_mem_candidates f)

theorem stateIndex_label {P Agt : Type} (f q : Form P Agt)
    (hq : q ∈ closureCandidates f) : candidateLabel f (stateIndex f q) = q := by
  classical
  simp only [stateIndex, dif_pos hq]
  exact memberIndex_label f q hq

def mapAtom {Q R Agt : Type} (m : Q → R) : StrategicAtom Q Agt → StrategicAtom R Agt
  | .silent q => .silent (m q)
  | .box q A => .box (m q) A
  | .diamond q A => .diamond (m q) A

theorem transition_roundtrip {P Agt : Type} (f : Form P Agt)
    (d : PosBool (StrategicAtom (Form P Agt) Agt))
    (hd : AllTargets (fun q => q ∈ closureCandidates f) d) :
    mapPosBool (mapAtom (candidateLabel f))
      (mapPosBool (mapAtom (stateIndex f)) d) = d := by
  induction d with
  | top => rfl
  | bot => rfl
  | var a =>
      cases a <;>
        simp_all [AllTargets, atomTarget, mapPosBool, mapAtom, stateIndex_label]
  | and g h ihg ihh =>
      exact congrArg₂ PosBool.and (ihg hd.1) (ihh hd.2)
  | or g h ihg ihh =>
      exact congrArg₂ PosBool.or (ihg hd.1) (ihh hd.2)

noncomputable def finiteAutomaton {P Agt : Type} (f : Form P Agt) :
    ACG (P → Prop) Agt (CandidateIndex f) where
  q0 := memberIndex f f (self_mem_candidates f)
  delta i sigma := mapPosBool (mapAtom (stateIndex f)) (deltaSpec (candidateLabel f i) sigma)
  B i := buchiSpec (candidateLabel f i)

theorem finite_initial_label {P Agt : Type} (f : Form P Agt) :
    candidateLabel f (finiteAutomaton f).q0 = f :=
  memberIndex_label f f (self_mem_candidates f)

theorem candidateLabel_mem {P Agt : Type} (f : Form P Agt) (i : CandidateIndex f) :
    candidateLabel f i ∈ closureCandidates f := by
  exact List.getElem_mem i.isLt

theorem finite_delta_labels {P Agt : Type} (f : Form P Agt)
    (i : CandidateIndex f) (sigma : P → Prop) :
    mapPosBool (mapAtom (candidateLabel f)) ((finiteAutomaton f).delta i sigma) =
      deltaSpec (candidateLabel f i) sigma :=
  transition_roundtrip f _ (delta_targets_closed f _ (candidateLabel_mem f i) sigma)

theorem finite_buchi_label {P Agt : Type} (f : Form P Agt) (i : CandidateIndex f) :
    (finiteAutomaton f).B i ↔ buchiSpec (candidateLabel f i) := Iff.rfl

/-- Mathematical finite compiler. Classical indexing is not an efficient algorithm. -/
noncomputable def compile {P Agt : Type} (f : ATLForm P Agt) : Output P Agt where
  stateCount := (closureCandidates (normalize f false)).length
  automaton := finiteAutomaton (normalize f false)

theorem compile_linear_states {P Agt : Type} :
    LinearStates (@compile P Agt) :=
  ⟨4, fun f => input_candidates_bound f⟩

#print axioms candidates_trans
#print axioms delta_targets_closed
#print axioms finite_initial_label
#print axioms finite_delta_labels
#print axioms compile_linear_states

-- First correctness layer: complete base cases and local Boolean/next semantics.

/-- Eliminating the selected positive model is justified by monotonicity. -/
theorem covered_model_iff {Q Agt : Type}
    (d : PosBool (StrategicAtom Q Agt)) (coverage : StrategicAtom Q Agt → Prop) :
    (∃ H : StrategicAtom Q Agt → Prop,
      evalPosBool H d ∧ ∀ a, H a → coverage a) ↔ evalPosBool coverage d := by
  constructor
  · rintro ⟨H, hH, hcover⟩
    exact evalPosBool_mono hcover d hH
  · intro h
    exact ⟨coverage, h, fun _ ha => ha⟩

/-- A local condition on semantic successor obligations, not run acceptance. -/
def LocalStep {P Agt S : Type} (C : CGS P Agt S) (s : S) (f : Form P Agt) : Prop :=
  evalPosBool (acgAtomCoverage C (fun x => Holds C x.2 x.1) s)
    (deltaSpec f (C.labeling s))

theorem local_truth {P Agt S : Type} (C : CGS P Agt S) (s : S) (b : Bool) :
    LocalStep C s (.truth b) ↔ Holds C s (.truth b) := by
  cases b <;> simp [LocalStep, deltaSpec, evalPosBool, Holds]

theorem local_lit {P Agt S : Type} (C : CGS P Agt S) (s : S) (b : Bool) (p : P) :
    LocalStep C s (.lit b p) ↔ Holds C s (.lit b p) := by
  classical
  simp only [LocalStep, deltaSpec, Holds]
  split <;> simp_all [evalPosBool]

theorem local_conj {P Agt S : Type} (C : CGS P Agt S) (s : S) (f g : Form P Agt) :
    LocalStep C s (.conj f g) ↔ Holds C s (.conj f g) := Iff.rfl

theorem local_disj {P Agt S : Type} (C : CGS P Agt S) (s : S) (f g : Form P Agt) :
    LocalStep C s (.disj f g) ↔ Holds C s (.disj f g) := Iff.rfl

theorem complement_twice {Agt : Type} (A : Agt → Prop) :
    complement (complement A) = A := by
  classical
  funext a
  exact propext not_not

theorem local_next_positive {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f : Form P Agt) :
    LocalStep C s (.next false A f) ↔ Holds C s (.next false A f) := by
  exact acg_box_coverage_iff C (fun x => Holds C x.2 x.1) s f A

theorem local_next_negative {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f : Form P Agt) :
    LocalStep C s (.next true A f) ↔ Holds C s (.next true A f) := by
  classical
  change acgAtomCoverage C (fun x => Holds C x.2 x.1) s
      (.diamond (negate f) (complement A)) ↔
    ¬ (∃ mu : CoalitionMove C A s, ∀ t, moveOutcome C A s mu t → Holds C t f)
  rw [acg_diamond_coverage_iff_counterMove, complement_twice]
  simp only [negate_correct]
  have h := not_congr (goranko_van_drimmelen C A s (fun t => Holds C t f))
  simpa only [not_not] using h.symm

theorem local_next {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (b : Bool) (A : Agt → Prop) (f : Form P Agt) :
    LocalStep C s (.next b A f) ↔ Holds C s (.next b A f) := by
  cases b
  · exact local_next_positive C s A f
  · exact local_next_negative C s A f

/-- Relabelling commutes with coverage and preserves the order of strategic moves. -/
theorem coverage_map {P Agt S Q R : Type} (C : CGS P Agt S)
    (L : R × S → Prop) (s : S) (m : Q → R) (a : StrategicAtom Q Agt) :
    acgAtomCoverage C L s (mapAtom m a) ↔
      acgAtomCoverage C (fun x => L (m x.1, x.2)) s a := by
  cases a <;> rfl

theorem eval_coverage_map {P Agt S Q R : Type} (C : CGS P Agt S)
    (L : R × S → Prop) (s : S) (m : Q → R)
    (d : PosBool (StrategicAtom Q Agt)) :
    evalPosBool (acgAtomCoverage C L s) (mapPosBool (mapAtom m) d) ↔
      evalPosBool (acgAtomCoverage C (fun x => L (m x.1, x.2)) s) d := by
  induction d with
  | top => rfl
  | bot => rfl
  | var a => exact coverage_map C L s m a
  | and f g ihf ihg => exact and_congr ihf ihg
  | or f g ihf ihg => exact or_congr ihf ihg

/-- The local semantic statement also holds on the actual finite-index transition. -/
theorem finite_local_step {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S) :
    (∃ H : StrategicAtom (CandidateIndex root) Agt → Prop,
      evalPosBool H ((finiteAutomaton root).delta i (C.labeling s)) ∧
      ∀ a, H a → acgAtomCoverage C
        (fun x => Holds C x.2 (candidateLabel root x.1)) s a) ↔
    LocalStep C s (candidateLabel root i) := by
  rw [covered_model_iff]
  have h := eval_coverage_map C (fun x => Holds C x.2 x.1) s
    (candidateLabel root) ((finiteAutomaton root).delta i (C.labeling s))
  rw [finite_delta_labels] at h
  exact h.symm

def Base {P Agt : Type} : Form P Agt → Prop
  | .truth _ | .lit _ _ => True
  | _ => False

theorem finite_truth_acceptance {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S) (b : Bool)
    (hi : candidateLabel root i = .truth b) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔ b = true := by
  cases b with
  | false =>
      have hd : (finiteAutomaton root).delta i (C.labeling s) = .bot := by
        simp [finiteAutomaton, hi, deltaSpec, mapPosBool]
      constructor
      · intro h
        exact False.elim (acg_rejects_bot_by_run C (finiteAutomaton root) i s hd h)
      · intro h
        cases h
  | true =>
      have hd : (finiteAutomaton root).delta i (C.labeling s) = .top := by
        simp [finiteAutomaton, hi, deltaSpec, mapPosBool]
      exact ⟨fun _ => rfl, fun _ => acg_accepts_top_by_run C (finiteAutomaton root) i s hd⟩

theorem finite_lit_acceptance {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S) (b : Bool) (p : P)
    (hi : candidateLabel root i = .lit b p) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔ signedTruth b (C.labeling s p) := by
  classical
  by_cases hp : signedTruth b (C.labeling s p)
  · have hd : (finiteAutomaton root).delta i (C.labeling s) = .top := by
      simp [finiteAutomaton, hi, deltaSpec, hp, mapPosBool]
    exact ⟨fun _ => hp, fun _ => acg_accepts_top_by_run C (finiteAutomaton root) i s hd⟩
  · have hd : (finiteAutomaton root).delta i (C.labeling s) = .bot := by
      simp [finiteAutomaton, hi, deltaSpec, hp, mapPosBool]
    exact ⟨fun h => False.elim (acg_rejects_bot_by_run C (finiteAutomaton root) i s hd h),
      fun h => False.elim (hp h)⟩

/-- Full run acceptance for base states at ANY occurrence in the compiled automaton. -/
theorem finite_base_acceptance {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (hb : Base (candidateLabel root i)) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      Holds C s (candidateLabel root i) := by
  cases hi : candidateLabel root i with
  | truth b => simpa only [hi, Holds] using finite_truth_acceptance C root i s b hi
  | lit b p => simpa only [hi, Holds] using finite_lit_acceptance C root i s b p hi
  | conj f g => simp [Base, hi] at hb
  | disj f g => simp [Base, hi] at hb
  | next b A f => simp [Base, hi] at hb
  | globally b A f => simp [Base, hi] at hb
  | «until» b A f g => simp [Base, hi] at hb

theorem compile_correct_of_base {P Agt : Type} (f : ATLForm P Agt)
    (hb : Base (normalize f false)) : Correct f (compile f) := by
  intro S C _ s
  change AcceptsCGSByRunFrom C (finiteAutomaton (normalize f false))
      (finiteAutomaton (normalize f false)).q0 s ↔ models C s f
  have h := finite_base_acceptance C (normalize f false)
    (finiteAutomaton (normalize f false)).q0 s (by simpa only [finite_initial_label] using hb)
  rw [finite_initial_label] at h
  exact h.trans (by simpa only [signedTruth, Bool.false_eq_true, ↓reduceIte] using
    normalize_correct C f false s)

theorem compile_top_correct {P Agt : Type} :
    Correct (.top : ATLForm P Agt) (compile .top) :=
  compile_correct_of_base .top True.intro

theorem compile_bot_correct {P Agt : Type} :
    Correct (.bot : ATLForm P Agt) (compile .bot) :=
  compile_correct_of_base .bot True.intro

theorem compile_prop_correct {P Agt : Type} (p : P) :
    Correct (.prop p : ATLForm P Agt) (compile (.prop p)) :=
  compile_correct_of_base (.prop p) True.intro

theorem compile_neg_prop_correct {P Agt : Type} (p : P) :
    Correct (.neg (.prop p) : ATLForm P Agt) (compile (.neg (.prop p))) :=
  compile_correct_of_base (.neg (.prop p)) True.intro

#print axioms covered_model_iff
#print axioms local_next_positive
#print axioms local_next_negative
#print axioms finite_local_step
#print axioms finite_base_acceptance
#print axioms compile_correct_of_base
#print axioms compile_top_correct
#print axioms compile_bot_correct
#print axioms compile_prop_correct
#print axioms compile_neg_prop_correct


-- Global Boolean and next acceptance on the indexed automaton.

theorem finite_conj_acceptance {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S) (f g : Form P Agt)
    (hi : candidateLabel root i = .conj f g) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root f) s ∧
      AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root g) s := by
  apply ACGRunOps.accepts_and_iff
  simp [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom]

theorem finite_disj_acceptance {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S) (f g : Form P Agt)
    (hi : candidateLabel root i = .disj f g) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root f) s ∨
      AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root g) s := by
  apply ACGRunOps.accepts_or_iff
  simp [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom]

theorem coverage_congr_target {P Agt S Q : Type} (C : CGS P Agt S)
    (K L : Q × S → Prop) (s : S) (a : StrategicAtom Q Agt)
    (h : ∀ t, K (atomTarget a, t) ↔ L (atomTarget a, t)) :
    acgAtomCoverage C K s a ↔ acgAtomCoverage C L s a := by
  cases a with
  | silent q => exact h s
  | box q A =>
      simp only [atomTarget] at h
      simp only [acgAtomCoverage, h]
  | diamond q A =>
      simp only [atomTarget] at h
      simp only [acgAtomCoverage, h]

/-- Only actual transition targets require an induction hypothesis. -/
theorem eval_coverage_congr_targets {P Agt S Q : Type} (C : CGS P Agt S)
    (K L : Q × S → Prop) (s : S) (d : PosBool (StrategicAtom Q Agt))
    (h : AllTargets (fun q => ∀ t, K (q, t) ↔ L (q, t)) d) :
    evalPosBool (acgAtomCoverage C K s) d ↔ evalPosBool (acgAtomCoverage C L s) d := by
  induction d with
  | top => rfl
  | bot => rfl
  | var a => exact coverage_congr_target C K L s a h
  | and f g ihf ihg => exact and_congr (ihf h.1) (ihg h.2)
  | or f g ihf ihg => exact or_congr (ihf h.1) (ihg h.2)

theorem finite_next_root_iff {P Agt S : Type} [Finite Agt] (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (b : Bool) (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .next b A f) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      evalPosBool
        (acgAtomCoverage C (fun x => AcceptsCGSByRunFrom C (finiteAutomaton root) x.1 x.2) s)
        ((finiteAutomaton root).delta i (C.labeling s)) := by
  cases b with
  | false =>
      have hd : (finiteAutomaton root).delta i (C.labeling s) =
          .var (.box (stateIndex root f) A) := by
        simp [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom]
      rw [hd]
      exact ACGRunOps.accepts_box_iff C (finiteAutomaton root) i (stateIndex root f) s A hd
  | true =>
      have hd : (finiteAutomaton root).delta i (C.labeling s) =
          .var (.diamond (stateIndex root (negate f)) (complement A)) := by
        simp [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom]
      rw [hd]
      exact ACGRunOps.accepts_diamond_iff C (finiteAutomaton root) i
        (stateIndex root (negate f)) s (complement A) hd

/-- The global next induction step: target correctness is an explicit hypothesis. -/
theorem finite_next_correct_step {P Agt S : Type} [Finite Agt] (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (b : Bool) (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .next b A f)
    (ih : AllTargets (fun j => ∀ t,
      AcceptsCGSByRunFrom C (finiteAutomaton root) j t ↔ Holds C t (candidateLabel root j))
      ((finiteAutomaton root).delta i (C.labeling s))) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔ Holds C s (.next b A f) := by
  have hlocal := finite_local_step C root i s
  rw [covered_model_iff] at hlocal
  calc
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
        evalPosBool
          (acgAtomCoverage C (fun x => AcceptsCGSByRunFrom C (finiteAutomaton root) x.1 x.2) s)
          ((finiteAutomaton root).delta i (C.labeling s)) :=
      finite_next_root_iff C root i s b A f hi
    _ ↔ evalPosBool
          (acgAtomCoverage C (fun x => Holds C x.2 (candidateLabel root x.1)) s)
          ((finiteAutomaton root).delta i (C.labeling s)) :=
      eval_coverage_congr_targets C _ _ s _ ih
    _ ↔ LocalStep C s (candidateLabel root i) := hlocal
    _ ↔ Holds C s (.next b A f) := by rw [hi]; exact local_next C s b A f

#print axioms finite_conj_acceptance
#print axioms finite_disj_acceptance
#print axioms finite_next_root_iff
#print axioms finite_next_correct_step


theorem allTargets_map {Q R Agt : Type} (K : R → Prop) (m : Q → R)
    (d : PosBool (StrategicAtom Q Agt)) :
    AllTargets K (mapPosBool (mapAtom m) d) ↔ AllTargets (fun q => K (m q)) d := by
  induction d with
  | top => rfl
  | bot => rfl
  | var a => cases a <;> rfl
  | and f g ihf ihg => exact and_congr ihf ihg
  | or f g ihf ihg => exact and_congr ihf ihg

theorem base_negate {P Agt : Type} (f : Form P Agt) (h : Base f) : Base (negate f) := by
  cases f <;> simp_all [Base, negate]

/-- Unconditional next correctness when its operand is a constant or literal. -/
theorem finite_next_base_correct {P Agt S : Type} [Finite Agt] (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (b : Bool) (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .next b A f) (hb : Base f) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔ Holds C s (.next b A f) := by
  apply finite_next_correct_step C root i s b A f hi
  have ht : AllTargets Base (deltaSpec (.next b A f) (C.labeling s)) := by
    cases b
    · exact hb
    · exact base_negate f hb
  have hm := allTargets_map Base (candidateLabel root)
    ((finiteAutomaton root).delta i (C.labeling s))
  rw [finite_delta_labels, hi] at hm
  exact allTargets_mono (fun j hj t => finite_base_acceptance C root j t hj) _ (hm.mp ht)

theorem compile_correct_of_next_base {P Agt : Type} (input : ATLForm P Agt)
    (b : Bool) (A : Agt → Prop) (f : Form P Agt)
    (hn : normalize input false = .next b A f) (hb : Base f) :
    Correct input (compile input) := by
  intro S C hscope s
  letI : Finite Agt := hscope.2.1
  change AcceptsCGSByRunFrom C (finiteAutomaton (normalize input false))
    (finiteAutomaton (normalize input false)).q0 s ↔ models C s input
  have hi := (finite_initial_label (normalize input false)).trans hn
  have h := finite_next_base_correct C (normalize input false)
    (finiteAutomaton (normalize input false)).q0 s b A f hi hb
  apply h.trans
  rw [← hn]
  simpa only [signedTruth, Bool.false_eq_true, ↓reduceIte] using
    normalize_correct C input false s

theorem compile_ax_prop_correct {P Agt : Type} (A : Agt → Prop) (p : P) :
    Correct (.ax A (.prop p) : ATLForm P Agt) (compile (.ax A (.prop p))) :=
  compile_correct_of_next_base (.ax A (.prop p)) false A (.lit false p) rfl True.intro

theorem compile_neg_ax_prop_correct {P Agt : Type} (A : Agt → Prop) (p : P) :
    Correct (.neg (.ax A (.prop p)) : ATLForm P Agt) (compile (.neg (.ax A (.prop p)))) :=
  compile_correct_of_next_base (.neg (.ax A (.prop p))) true A (.lit false p) rfl True.intro

#print axioms finite_next_base_correct
#print axioms compile_ax_prop_correct
#print axioms compile_neg_ax_prop_correct

-- Complete correctness for the Boolean/next fragment.

/-- Normalized formulas without globally or until, with arbitrary nesting. -/
def NextFragment {P Agt : Type} : Form P Agt → Prop
  | .truth _ | .lit _ _ => True
  | .conj f g | .disj f g => NextFragment f ∧ NextFragment g
  | .next _ _ f => NextFragment f
  | .globally _ _ _ | .until _ _ _ _ => False

theorem negate_nodeCount {P Agt : Type} (f : Form P Agt) :
    nodeCount (negate f) = nodeCount f := by
  induction f <;> simp_all [negate, nodeCount]

theorem nextFragment_negate {P Agt : Type} (f : Form P Agt) :
    NextFragment (negate f) ↔ NextFragment f := by
  induction f <;> simp_all [negate, NextFragment]

/-- Strict decrease includes targets created by normalized negation. -/
theorem nextFragment_targets_decrease {P Agt : Type} (f : Form P Agt)
    (sigma : P → Prop) (hf : NextFragment f) :
    AllTargets (fun g => NextFragment g ∧ nodeCount g < nodeCount f)
      (deltaSpec f sigma) := by
  classical
  cases f with
  | truth b => cases b <;> trivial
  | lit b p => simp only [deltaSpec]; split <;> trivial
  | conj f g =>
      change NextFragment f ∧ NextFragment g at hf
      change (NextFragment f ∧ nodeCount f < 1 + nodeCount f + nodeCount g) ∧
        (NextFragment g ∧ nodeCount g < 1 + nodeCount f + nodeCount g)
      exact ⟨⟨hf.1, by omega⟩, ⟨hf.2, by omega⟩⟩
  | disj f g =>
      change NextFragment f ∧ NextFragment g at hf
      change (NextFragment f ∧ nodeCount f < 1 + nodeCount f + nodeCount g) ∧
        (NextFragment g ∧ nodeCount g < 1 + nodeCount f + nodeCount g)
      exact ⟨⟨hf.1, by omega⟩, ⟨hf.2, by omega⟩⟩
  | next b A f =>
      cases b
      · exact ⟨hf, by simp [atomTarget, nodeCount]⟩
      · exact ⟨(nextFragment_negate f).mpr hf, by simp [atomTarget, negate_nodeCount, nodeCount]⟩
  | globally b A f => exact False.elim hf
  | «until» b A f g => exact False.elim hf

theorem finite_nextFragment_root_iff {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (hf : NextFragment (candidateLabel root i)) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      evalPosBool
        (acgAtomCoverage C (fun x => AcceptsCGSByRunFrom C (finiteAutomaton root) x.1 x.2) s)
        ((finiteAutomaton root).delta i (C.labeling s)) := by
  classical
  cases hi : candidateLabel root i with
  | truth b =>
      have h := finite_truth_acceptance C root i s b hi
      cases b <;> simpa [finiteAutomaton, hi, deltaSpec, mapPosBool, evalPosBool] using h
  | lit b p =>
      have h := finite_lit_acceptance C root i s b p hi
      by_cases hp : signedTruth b (C.labeling s p) <;>
        simpa [finiteAutomaton, hi, deltaSpec, hp, mapPosBool, evalPosBool] using h
  | conj f g =>
      simpa [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom,
        evalPosBool, acgAtomCoverage] using finite_conj_acceptance C root i s f g hi
  | disj f g =>
      simpa [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom,
        evalPosBool, acgAtomCoverage] using finite_disj_acceptance C root i s f g hi
  | next b A f => exact finite_next_root_iff C root i s b A f hi
  | globally b A f => simp [hi, NextFragment] at hf
  | «until» b A f g => simp [hi, NextFragment] at hf

theorem nextFragment_local_iff {P Agt S : Type}
    (C : CGS P Agt S) (s : S) (f : Form P Agt) (hf : NextFragment f) :
    LocalStep C s f ↔ Holds C s f := by
  cases f with
  | truth b => exact local_truth C s b
  | lit b p => exact local_lit C s b p
  | conj f g => exact local_conj C s f g
  | disj f g => exact local_disj C s f g
  | next b A f => exact local_next C s b A f
  | globally b A f => exact False.elim hf
  | «until» b A f g => exact False.elim hf

/-- Correctness at any indexed fragment state, even inside a larger automaton.
No target-correctness hypotheses remain: strong induction discharges them. -/
theorem finite_nextFragment_correct {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (hf : NextFragment (candidateLabel root i)) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      Holds C s (candidateLabel root i) := by
  have aux : ∀ n : Nat, ∀ (j : CandidateIndex root) (t : S),
      nodeCount (candidateLabel root j) = n →
      NextFragment (candidateLabel root j) →
      (AcceptsCGSByRunFrom C (finiteAutomaton root) j t ↔
        Holds C t (candidateLabel root j)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j t hn hj
      have hd := nextFragment_targets_decrease (candidateLabel root j) (C.labeling t) hj
      have hm := allTargets_map
        (fun g => NextFragment g ∧ nodeCount g < nodeCount (candidateLabel root j))
        (candidateLabel root) ((finiteAutomaton root).delta j (C.labeling t))
      rw [finite_delta_labels] at hm
      have ht := hm.mp hd
      have htargets : AllTargets (fun k => ∀ u,
          AcceptsCGSByRunFrom C (finiteAutomaton root) k u ↔
            Holds C u (candidateLabel root k))
          ((finiteAutomaton root).delta j (C.labeling t)) :=
        allTargets_mono (fun k hk u =>
          ih (nodeCount (candidateLabel root k)) (by simpa only [hn] using hk.2)
            k u rfl hk.1) _ ht
      have hlocal := finite_local_step C root j t
      rw [covered_model_iff] at hlocal
      exact (finite_nextFragment_root_iff C root j t hj).trans
        ((eval_coverage_congr_targets C _ _ t _ htargets).trans
          (hlocal.trans (nextFragment_local_iff C t (candidateLabel root j) hj)))
  exact aux (nodeCount (candidateLabel root i)) i s rfl hf

/-- Source syntax supported by the complete theorem below. Negation is unrestricted. -/
def NextOnly {P Agt : Type} : ATLForm P Agt → Prop
  | .top | .bot | .prop _ => True
  | .neg f | .ax _ f => NextOnly f
  | .or f g => NextOnly f ∧ NextOnly g
  | .ag _ _ | .au _ _ _ => False

theorem normalize_nextOnly {P Agt : Type} (f : ATLForm P Agt) (b : Bool)
    (hf : NextOnly f) : NextFragment (normalize f b) := by
  induction f generalizing b with
  | top => cases b <;> trivial
  | bot => cases b <;> trivial
  | prop p => trivial
  | neg f ih => exact ih (!b) hf
  | or f g ihf ihg =>
      cases b <;> exact ⟨ihf _ hf.1, ihg _ hf.2⟩
  | ax A f ih => exact ih false hf
  | ag A f ih => exact False.elim hf
  | au A f g ihf ihg => exact False.elim hf

/-- Soundness AND completeness for arbitrary Boolean/next nesting. -/
theorem compile_nextOnly_correct {P Agt : Type} (f : ATLForm P Agt)
    (hf : NextOnly f) : Correct f (compile f) := by
  intro S C hscope s
  letI : Finite Agt := hscope.2.1
  change AcceptsCGSByRunFrom C (finiteAutomaton (normalize f false))
    (finiteAutomaton (normalize f false)).q0 s ↔ models C s f
  have h := finite_nextFragment_correct C (normalize f false)
    (finiteAutomaton (normalize f false)).q0 s
    (by rw [finite_initial_label]; exact normalize_nextOnly f false hf)
  rw [finite_initial_label] at h
  exact h.trans (by simpa only [signedTruth, Bool.false_eq_true, ↓reduceIte] using
    normalize_correct C f false s)

#print axioms negate_nodeCount
#print axioms nextFragment_targets_decrease
#print axioms finite_nextFragment_correct
#print axioms normalize_nextOnly
#print axioms compile_nextOnly_correct


-- Temporal foundations: strategy continuations and necessary progress.

/-- Strong until on one path; the witness may depend on that path. -/
def PathUntil {S : Type} (p q : S → Prop) (path : Path S) : Prop :=
  ∃ n, q (path n) ∧ ∀ j, j < n → p (path j)

theorem pathUntil_prepend_iff {S : Type} (p q : S → Prop)
    (s : S) (path : Path S) :
    PathUntil p q (prependPath s path) ↔
      q s ∨ (p s ∧ PathUntil p q path) := by
  constructor
  · rintro ⟨n, hq, hp⟩
    cases n with
    | zero => exact Or.inl hq
    | succ n =>
      exact Or.inr ⟨hp 0 (Nat.zero_lt_succ n), n, hq,
        fun j hj => hp (j + 1) (Nat.succ_lt_succ hj)⟩
  · rintro (hq | ⟨hp, n, hq, hbefore⟩)
    · exact ⟨0, hq, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    · refine ⟨n + 1, hq, ?_⟩
      intro j hj
      cases j with
      | zero => exact hp
      | succ j => exact hbefore j (Nat.lt_of_succ_lt_succ hj)

/-- The SAME strategy, with its initial state retained in memory, wins the suffix. -/
theorem globally_strategy_after {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (F : Strategy C A) (s t : S) (p : S → Prop)
    (hF : ∀ path, out_paths C A s F path → ∀ n, p (path n))
    (ht : moveOutcome C A s (F [s] (by simp)) t) :
    ∀ path, out_paths C A t (strategyAfter C A F s) path → ∀ n, p (path n) := by
  intro path hout n
  have hp : out_paths C A s F (prependPath s path) :=
    (out_paths_prepend_iff C A F s path).mpr
      ⟨by simpa only [hout.1] using ht, by simpa only [hout.1] using hout⟩
  exact hF (prependPath s path) hp (n + 1)

/-- Until persists in the suffix whenever its goal is not already true initially. -/
theorem until_strategy_after {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (F : Strategy C A) (s t : S) (p q : S → Prop)
    (hF : ∀ path, out_paths C A s F path → PathUntil p q path)
    (hnot : ¬ q s) (ht : moveOutcome C A s (F [s] (by simp)) t) :
    ∀ path, out_paths C A t (strategyAfter C A F s) path → PathUntil p q path := by
  intro path hout
  have hp : out_paths C A s F (prependPath s path) :=
    (out_paths_prepend_iff C A F s path).mpr
      ⟨by simpa only [hout.1] using ht, by simpa only [hout.1] using hout⟩
  rcases (pathUntil_prepend_iff p q s path).mp (hF _ hp) with hq | htail
  · exact False.elim (hnot hq)
  · exact htail.2

/-- Necessary semantic unfolding, derived without ag_unfold. -/
theorem globally_positive_step {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f : Form P Agt)
    (h : Holds C s (.globally false A f)) :
    Holds C s f ∧ Holds C s (.next false A (.globally false A f)) := by
  change ∃ F : Strategy C A, ∀ path, out_paths C A s F path →
    ∀ n, Holds C (path n) f at h
  obtain ⟨F, hF⟩ := h
  obtain ⟨path, hout⟩ := out_paths_nonempty C A s F
  refine ⟨?_, F [s] (by simp), ?_⟩
  · simpa only [hout.1] using hF path hout 0
  · intro t ht
    exact ⟨strategyAfter C A F s,
      globally_strategy_after C A F s t (fun u => Holds C u f) hF ht⟩

/-- Necessary strong-until unfolding, derived without au_unfold. -/
theorem until_positive_step {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f g : Form P Agt)
    (h : Holds C s (.until false A f g)) :
    Holds C s g ∨
      (Holds C s f ∧ Holds C s (.next false A (.until false A f g))) := by
  classical
  by_cases hg : Holds C s g
  · exact Or.inl hg
  change ∃ F : Strategy C A, ∀ path, out_paths C A s F path →
    PathUntil (fun u => Holds C u f) (fun u => Holds C u g) path at h
  obtain ⟨F, hF⟩ := h
  obtain ⟨path, hout⟩ := out_paths_nonempty C A s F
  have hf : Holds C s f := by
    obtain ⟨n, hn, hbefore⟩ := hF path hout
    cases n with
    | zero => exact False.elim (hg (by simpa only [hout.1] using hn))
    | succ n => simpa only [hout.1] using hbefore 0 (Nat.zero_lt_succ n)
  refine Or.inr ⟨hf, F [s] (by simp), ?_⟩
  intro t ht
  exact ⟨strategyAfter C A F s,
    until_strategy_after C A F s t
      (fun u => Holds C u f) (fun u => Holds C u g) hF hg ht⟩

/-- These two implications justify necessary local transition obligations only. -/
theorem globally_positive_to_local {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f : Form P Agt)
    (h : Holds C s (.globally false A f)) :
    LocalStep C s (.globally false A f) := by
  obtain ⟨hf, hn⟩ := globally_positive_step C s A f h
  exact ⟨hf, (local_next_positive C s A (.globally false A f)).mpr hn⟩

theorem until_positive_to_local {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f g : Form P Agt)
    (h : Holds C s (.until false A f g)) :
    LocalStep C s (.until false A f g) := by
  rcases until_positive_step C s A f g h with hg | ⟨hf, hn⟩
  · exact Or.inl hg
  · exact Or.inr ⟨hf, (local_next_positive C s A (.until false A f g)).mpr hn⟩

/-- A branch must leave any nonaccepting FORMULA, not merely its occurrence index.
Thus duplicate indices cannot hide indefinite postponement of an obligation. -/
theorem accepting_branch_leaves_rejecting_formula {P Agt S : Type}
    (root f : Form P Agt) (hf : ¬ buchiSpec f)
    (r : ACGRun (CandidateIndex root) S)
    (hr : acceptingACGRun (finiteAutomaton root) r)
    (branch : Nat → List Nat) (hb : RunBranch r branch) (n : Nat) :
    ∃ m, n ≤ m ∧ candidateLabel root (r.label (branch m)).1 ≠ f := by
  obtain ⟨m, hm, hB⟩ := hr branch hb n
  refine ⟨m, hm, ?_⟩
  intro heq
  change buchiSpec (candidateLabel root (r.label (branch m)).1) at hB
  rw [heq] at hB
  exact hf hB

theorem accepting_branch_until_progress {P Agt S : Type}
    (root : Form P Agt) (A : Agt → Prop) (f g : Form P Agt)
    (r : ACGRun (CandidateIndex root) S)
    (hr : acceptingACGRun (finiteAutomaton root) r)
    (branch : Nat → List Nat) (hb : RunBranch r branch) (n : Nat) :
    ∃ m, n ≤ m ∧ candidateLabel root (r.label (branch m)).1 ≠ .until false A f g :=
  accepting_branch_leaves_rejecting_formula root (.until false A f g)
    (by simp [buchiSpec]) r hr branch hb n

theorem accepting_branch_neg_globally_progress {P Agt S : Type}
    (root : Form P Agt) (A : Agt → Prop) (f : Form P Agt)
    (r : ACGRun (CandidateIndex root) S)
    (hr : acceptingACGRun (finiteAutomaton root) r)
    (branch : Nat → List Nat) (hb : RunBranch r branch) (n : Nat) :
    ∃ m, n ≤ m ∧ candidateLabel root (r.label (branch m)).1 ≠ .globally true A f :=
  accepting_branch_leaves_rejecting_formula root (.globally true A f)
    (by simp [buchiSpec]) r hr branch hb n

#print axioms pathUntil_prepend_iff
#print axioms globally_strategy_after
#print axioms until_strategy_after
#print axioms globally_positive_step
#print axioms until_positive_step
#print axioms globally_positive_to_local
#print axioms until_positive_to_local
#print axioms accepting_branch_until_progress
#print axioms accepting_branch_neg_globally_progress


-- Composition of a first move with history-dependent successor strategies.

/-- After the first move, remember the observed successor and commit to its strategy.
Other singleton histories receive a default legal move. -/
noncomputable def spliceStrategy {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (s : S) (mu : CoalitionMove C A s)
    (K : S → Strategy C A) : Strategy C A := by
  classical
  intro h hne
  cases h with
  | nil => exact False.elim (hne rfl)
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases ha : a = s
      · subst a
        exact mu
      · exact defaultCoalitionMove C A a
    | cons t hs => exact K t (t :: hs) (by simp)

theorem spliceStrategy_initial {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (s : S) (mu : CoalitionMove C A s)
    (K : S → Strategy C A) :
    spliceStrategy C A s mu K [s] (by simp) = mu := by
  simp [spliceStrategy]

theorem spliceStrategy_after_allows {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (s : S) (mu : CoalitionMove C A s)
    (K : S → Strategy C A) (t : S) (hs : List S) (u : S) :
    strategyAllows C A (strategyAfter C A (spliceStrategy C A s mu K) s)
      (t :: hs) (by simp) u ↔
    strategyAllows C A (K t) (t :: hs) (by simp) u := by
  rfl

theorem pathHistory_cons {S : Type} (path : Path S) (n : Nat) :
    ∃ hs, pathHistory path n = path 0 :: hs := by
  induction n with
  | zero => exact ⟨[], pathHistory_zero path⟩
  | succ n ih =>
    obtain ⟨hs, hh⟩ := ih
    exact ⟨hs ++ [path (n + 1)], by rw [pathHistory_succ, hh]; rfl⟩

/-- Every outcome follows the committed successor strategy for its whole suffix. -/
theorem out_paths_splice_tail {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (s : S) (mu : CoalitionMove C A s)
    (K : S → Strategy C A) (path : Path S)
    (hout : out_paths C A s (spliceStrategy C A s mu K) path) :
    moveOutcome C A s mu (path 1) ∧
      out_paths C A (path 1) (K (path 1)) (tailPath path) := by
  have hfirst := out_paths_first C A (spliceStrategy C A s mu K) s path hout
  rw [spliceStrategy_initial] at hfirst
  have htail := out_paths_tail C A (spliceStrategy C A s mu K) s path hout
  refine ⟨hfirst, rfl, ?_⟩
  intro n
  obtain ⟨hs, hh⟩ := pathHistory_cons (tailPath path) n
  have h := (strategyAllows_congr C A
    (strategyAfter C A (spliceStrategy C A s mu K) s)
    (history_not_empty _ _) (by simp) hh ((tailPath path) (n + 1))).mp (htail.2 n)
  have h' := (spliceStrategy_after_allows C A s mu K (path 1) hs
    ((tailPath path) (n + 1))).mp h
  exact (strategyAllows_congr C A (K (path 1))
    (history_not_empty _ _) (by simp) hh ((tailPath path) (n + 1))).mpr h'

theorem globally_positive_of_step {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f : Form P Agt)
    (h : Holds C s f ∧ Holds C s (.next false A (.globally false A f))) :
    Holds C s (.globally false A f) := by
  classical
  obtain ⟨hf, mu, hmu⟩ := h
  have witnesses : ∀ t, ∃ F : Strategy C A,
      moveOutcome C A s mu t →
      ∀ path, out_paths C A t F path → ∀ n, Holds C (path n) f := by
    intro t
    by_cases ht : moveOutcome C A s mu t
    · obtain ⟨F, hF⟩ := hmu t ht
      exact ⟨F, fun _ => hF⟩
    · exact ⟨defaultStrategy C A, fun h => False.elim (ht h)⟩
  choose K hK using witnesses
  refine ⟨spliceStrategy C A s mu K, ?_⟩
  intro path hout n
  obtain ⟨ht, htail⟩ := out_paths_splice_tail C A s mu K path hout
  cases n with
  | zero => simpa only [hout.1] using hf
  | succ n => exact hK (path 1) ht (tailPath path) htail n

theorem until_positive_of_step {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f g : Form P Agt)
    (h : Holds C s g ∨
      (Holds C s f ∧ Holds C s (.next false A (.until false A f g)))) :
    Holds C s (.until false A f g) := by
  classical
  rcases h with hg | ⟨hf, mu, hmu⟩
  · refine ⟨defaultStrategy C A, ?_⟩
    intro path hout
    exact ⟨0, by simpa only [hout.1] using hg,
      fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  · have witnesses : ∀ t, ∃ F : Strategy C A,
        moveOutcome C A s mu t → ∀ path, out_paths C A t F path →
        PathUntil (fun u => Holds C u f) (fun u => Holds C u g) path := by
      intro t
      by_cases ht : moveOutcome C A s mu t
      · obtain ⟨F, hF⟩ := hmu t ht
        exact ⟨F, fun _ => hF⟩
      · exact ⟨defaultStrategy C A, fun h => False.elim (ht h)⟩
    choose K hK using witnesses
    refine ⟨spliceStrategy C A s mu K, ?_⟩
    intro path hout
    obtain ⟨ht, htail⟩ := out_paths_splice_tail C A s mu K path hout
    obtain ⟨n, hn, hbefore⟩ := hK (path 1) ht (tailPath path) htail
    refine ⟨n + 1, hn, ?_⟩
    intro j hj
    cases j with
    | zero => simpa only [hout.1] using hf
    | succ j => exact hbefore j (Nat.lt_of_succ_lt_succ hj)

/-- Semantic unfolding equivalences, not a solution of the automaton's cycles. -/
theorem globally_positive_unfold {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f : Form P Agt) :
    Holds C s (.globally false A f) ↔
      Holds C s f ∧ Holds C s (.next false A (.globally false A f)) :=
  ⟨globally_positive_step C s A f, globally_positive_of_step C s A f⟩

theorem until_positive_unfold {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f g : Form P Agt) :
    Holds C s (.until false A f g) ↔
      Holds C s g ∨ (Holds C s f ∧ Holds C s (.next false A (.until false A f g))) :=
  ⟨until_positive_step C s A f g, until_positive_of_step C s A f g⟩

theorem local_globally_positive {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f : Form P Agt) :
    LocalStep C s (.globally false A f) ↔ Holds C s (.globally false A f) := by
  change (Holds C s f ∧ LocalStep C s (.next false A (.globally false A f))) ↔ _
  rw [local_next_positive]
  exact (globally_positive_unfold C s A f).symm

theorem local_until_positive {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f g : Form P Agt) :
    LocalStep C s (.until false A f g) ↔ Holds C s (.until false A f g) := by
  change (Holds C s g ∨
    (Holds C s f ∧ LocalStep C s (.next false A (.until false A f g)))) ↔ _
  rw [local_next_positive]
  exact (until_positive_unfold C s A f g).symm

#print axioms spliceStrategy_initial
#print axioms out_paths_splice_tail
#print axioms globally_positive_unfold
#print axioms until_positive_unfold
#print axioms local_globally_positive
#print axioms local_until_positive


theorem local_globally_negative {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f : Form P Agt) :
    LocalStep C s (.globally true A f) ↔ Holds C s (.globally true A f) := by
  classical
  change (Holds C s (negate f) ∨
    LocalStep C s (.next true A (.globally false A f))) ↔ _
  rw [negate_correct, local_next_negative]
  change (¬ Holds C s f ∨ ¬ Holds C s (.next false A (.globally false A f))) ↔
    ¬ Holds C s (.globally false A f)
  simpa only [not_and_or] using (not_congr (globally_positive_unfold C s A f)).symm

theorem local_until_negative {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (A : Agt → Prop) (f g : Form P Agt) :
    LocalStep C s (.until true A f g) ↔ Holds C s (.until true A f g) := by
  classical
  change (Holds C s (negate g) ∧ (Holds C s (negate f) ∨
    LocalStep C s (.next true A (.until false A f g)))) ↔ _
  rw [negate_correct, negate_correct, local_next_negative]
  change (¬ Holds C s g ∧
    (¬ Holds C s f ∨ ¬ Holds C s (.next false A (.until false A f g)))) ↔
      ¬ Holds C s (.until false A f g)
  simpa only [not_or, not_and_or] using (not_congr (until_positive_unfold C s A f g)).symm

/-- Every transition has the intended local semantic meaning.
This is not the global run-acceptance theorem: cycles still need Buchi arguments. -/
theorem local_step_correct {P Agt S : Type} (C : CGS P Agt S)
    (s : S) (f : Form P Agt) : LocalStep C s f ↔ Holds C s f := by
  cases f with
  | truth b => exact local_truth C s b
  | lit b p => exact local_lit C s b p
  | conj f g => exact local_conj C s f g
  | disj f g => exact local_disj C s f g
  | next b A f => exact local_next C s b A f
  | globally b A f =>
      cases b
      · exact local_globally_positive C s A f
      · exact local_globally_negative C s A f
  | «until» b A f g =>
      cases b
      · exact local_until_positive C s A f g
      · exact local_until_negative C s A f g

theorem finite_local_step_correct {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S) :
    evalPosBool (acgAtomCoverage C
      (fun x => Holds C x.2 (candidateLabel root x.1)) s)
      ((finiteAutomaton root).delta i (C.labeling s)) ↔
      Holds C s (candidateLabel root i) := by
  have h := finite_local_step C root i s
  rw [covered_model_iff] at h
  exact h.trans (local_step_correct C s (candidateLabel root i))

#print axioms local_globally_negative
#print axioms local_until_negative
#print axioms local_step_correct
#print axioms finite_local_step_correct


-- Well-founded induction on rejecting continuations of an accepting run.

/-- Actual nodes only; off-domain labels have no role in this relation. -/
abbrev ActualNode {L : Type} (r : RunTree L) := {xs : List Nat // r.nodes xs}

/-- Child-to-parent orientation for accessibility and well-founded recursion.
An edge belongs to this relation only when its child is nonaccepting. -/
def RejectingChild {L : Type} (r : RunTree L) (F : L → Prop)
    (child parent : ActualNode r) : Prop :=
  (∃ k : Nat, child.val = parent.val ++ [k]) ∧ ¬ F (r.label child.val)

/-- If accessibility failed, there would be a nonaccessible immediate predecessor. -/
theorem inaccessible_has_predecessor {X : Type} (R : X → X → Prop)
    (x : X) (hx : ¬ Acc R x) :
    ∃ y, R y x ∧ ¬ Acc R y := by
  classical
  by_contra h
  apply hx
  constructor
  intro y hy
  by_contra hn
  exact h ⟨y, hy, hn⟩

/-- Buchi acceptance forbids an infinite descent through rejecting children.
No finite branching or finite state space is assumed. -/
theorem buchi_rejecting_root_accessible {L : Type} (r : RunTree L)
    (F : L → Prop)
    (hB : ∀ branch, RunBranch r branch →
      buchiCondition F (fun n => r.label (branch n))) :
    Acc (RejectingChild r F) (⟨[], r.root⟩ : ActualNode r) := by
  classical
  by_contra hroot
  let Bad := {x : ActualNode r // ¬ Acc (RejectingChild r F) x}
  let start : Bad := ⟨⟨[], r.root⟩, hroot⟩
  have next_exists (x : Bad) :
      ∃ y : Bad, RejectingChild r F y.val x.val := by
    obtain ⟨y, hy, hn⟩ :=
      inaccessible_has_predecessor (RejectingChild r F) x.val x.property
    exact ⟨⟨y, hn⟩, hy⟩
  let next : Bad → Bad := fun x => Classical.choose (next_exists x)
  have next_spec (x : Bad) : RejectingChild r F (next x).val x.val :=
    Classical.choose_spec (next_exists x)
  let walk : Nat → Bad := Nat.rec start (fun _ x => next x)
  have walk_zero : walk 0 = start := rfl
  have walk_succ (n : Nat) : walk (n + 1) = next (walk n) := rfl
  let branch : Nat → List Nat := fun n => (walk n).val.val
  have hb : RunBranch r branch := by
    refine ⟨rfl, fun n => (walk n).val.property, ?_⟩
    intro n
    exact (next_spec (walk n)).1
  obtain ⟨m, hm, hgood⟩ := hB branch hb 1
  cases m with
  | zero => omega
  | succ n =>
    have hbad := (next_spec (walk n)).2
    exact hbad hgood

/-- The compiled run admits induction along all consecutive non-Buchi nodes. -/
theorem accepting_run_rejecting_accessible {P Agt S : Type}
    (root : Form P Agt) (r : ACGRun (CandidateIndex root) S)
    (hr : acceptingACGRun (finiteAutomaton root) r) :
    Acc (RejectingChild r (fun x => buchiSpec (candidateLabel root x.1)))
      (⟨[], r.root⟩ : ActualNode r) :=
  buchi_rejecting_root_accessible r
    (fun x => buchiSpec (candidateLabel root x.1)) hr

/-- A concrete child retaining a positive-until label is a rejecting continuation. -/
theorem until_child_is_rejecting {P Agt S : Type}
    (root : Form P Agt) (r : ACGRun (CandidateIndex root) S)
    (A : Agt → Prop) (f g : Form P Agt) (child parent : ActualNode r)
    (hedge : ∃ k, child.val = parent.val ++ [k])
    (hl : candidateLabel root (r.label child.val).1 = .until false A f g) :
    RejectingChild r (fun x => buchiSpec (candidateLabel root x.1)) child parent := by
  refine ⟨hedge, ?_⟩
  simp only [hl, buchiSpec, not_false_eq_true]

theorem neg_globally_child_is_rejecting {P Agt S : Type}
    (root : Form P Agt) (r : ACGRun (CandidateIndex root) S)
    (A : Agt → Prop) (f : Form P Agt) (child parent : ActualNode r)
    (hedge : ∃ k, child.val = parent.val ++ [k])
    (hl : candidateLabel root (r.label child.val).1 = .globally true A f) :
    RejectingChild r (fun x => buchiSpec (candidateLabel root x.1)) child parent := by
  refine ⟨hedge, ?_⟩
  simp only [hl, buchiSpec, not_false_eq_true]

/-- Usable induction principle: every recursive call follows a rejecting child.
The property may carry semantic obligations and strategy-construction data. -/
theorem accepting_run_rejecting_induction {P Agt S : Type}
    (root : Form P Agt) (r : ACGRun (CandidateIndex root) S)
    (hr : acceptingACGRun (finiteAutomaton root) r)
    (M : ActualNode r → Prop)
    (step : ∀ parent, (∀ child,
      RejectingChild r (fun x => buchiSpec (candidateLabel root x.1)) child parent →
        M child) → M parent) :
    M ⟨[], r.root⟩ := by
  have aux : ∀ node : ActualNode r,
      Acc (RejectingChild r (fun x => buchiSpec (candidateLabel root x.1))) node →
        M node := by
    intro node hacc
    induction hacc with
    | intro node hchildren ih => exact step node ih
  exact aux _ (accepting_run_rejecting_accessible root r hr)

#print axioms inaccessible_has_predecessor
#print axioms buchi_rejecting_root_accessible
#print axioms accepting_run_rejecting_accessible
#print axioms until_child_is_rejecting
#print axioms neg_globally_child_is_rejecting
#print axioms accepting_run_rejecting_induction


-- Soundness of positive until, using Buchi-founded continuation induction.

theorem run_nodes_prefix {L : Type} (r : RunTree L) (xs ys : List Nat)
    (h : r.nodes (xs ++ ys)) : r.nodes xs := by
  induction ys generalizing xs with
  | nil => simpa only [List.append_nil] using h
  | cons i ys ih =>
    have hp : r.nodes ((xs ++ [i]) ++ ys) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    exact r.parent_closed xs i (ih (xs ++ [i]) hp)

/-- Any actual node of a valid accepting run starts an accepting sub-run. -/
theorem run_node_accepts {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (node : List Nat)
    (r : ACGRun Q S) (q : Q) (s : S)
    (hv : validACGRunFrom C A q s r) (ha : acceptingACGRun A r)
    (hn : r.nodes node) :
    AcceptsCGSByRunFrom C A (r.label node).1 (r.label node).2 := by
  induction node generalizing r q s with
  | nil =>
    have hv' : validACGRunFrom C A (r.label []).1 (r.label []).2 r :=
      ⟨rfl, hv.2⟩
    exact ⟨r, hv', ha⟩
  | cons i xs ih =>
    have hi : r.nodes [i] := run_nodes_prefix r [i] xs hn
    exact ih (ACGRunOps.child r i hi) (r.label [i]).1 (r.label [i]).2
      (ACGRunOps.valid_child C A q s r hv i hi)
      (ACGRunOps.accepting_child A r i hi ha) hn

theorem run_child_accepts_at {P Agt S Q : Type} (C : CGS P Agt S)
    (A : ACG (P → Prop) Agt Q) (r : ACGRun Q S) (q : Q) (s : S)
    (hv : validACGRunFrom C A q s r) (ha : acceptingACGRun A r)
    (node : List Nat) (x : Q × S) (hx : runChildLabels r node x) :
    AcceptsCGSByRunFrom C A x.1 x.2 := by
  obtain ⟨k, hk, hl⟩ := hx
  have h := run_node_accepts C A (node ++ [k]) r q s hv ha hk
  simpa only [hl] using h

/-- The temporal soundness step needs only soundness, not completeness, of operands.
The self-reference is discharged by accessibility, not assumed as an IH. -/
theorem finite_until_sound {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until false A f g)
    (ihf : ∀ j t, candidateLabel root j = f →
      AcceptsCGSByRunFrom C (finiteAutomaton root) j t → Holds C t f)
    (ihg : ∀ j t, candidateLabel root j = g →
      AcceptsCGSByRunFrom C (finiteAutomaton root) j t → Holds C t g)
    (hacc : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    Holds C s (.until false A f g) := by
  obtain ⟨r, hv, ha⟩ := hacc
  have hroot := accepting_run_rejecting_induction root r ha
    (fun node => candidateLabel root (r.label node.val).1 = .until false A f g →
      Holds C (r.label node.val).2 (.until false A f g)) (by
      intro node ih hn
      have htargets := delta_targets_closed root (candidateLabel root (r.label node.val).1)
        (candidateLabel_mem root (r.label node.val).1) (C.labeling (r.label node.val).2)
      rw [hn] at htargets
      change (g ∈ closureCandidates root) ∧
        ((f ∈ closureCandidates root) ∧ (.until false A f g ∈ closureCandidates root))
        at htargets
      have hgl := stateIndex_label root g htargets.1
      have hfl := stateIndex_label root f htargets.2.1
      have hul := stateIndex_label root (.until false A f g) htargets.2.2
      obtain ⟨H, hH, hc⟩ := hv.2 node.val node.property
      have hlocal := evalPosBool_mono hc _ hH
      have hd : (finiteAutomaton root).delta (r.label node.val).1
          (C.labeling (r.label node.val).2) =
          .or (.var (.silent (stateIndex root g)))
            (.and (.var (.silent (stateIndex root f)))
              (.var (.box (stateIndex root (.until false A f g)) A))) := by
        simp [finiteAutomaton, hn, deltaSpec, mapPosBool, mapAtom]
      rw [hd] at hlocal
      change runChildLabels r node.val (stateIndex root g, (r.label node.val).2) ∨
        (runChildLabels r node.val (stateIndex root f, (r.label node.val).2) ∧
          acgAtomCoverage C (runChildLabels r node.val) (r.label node.val).2
            (.box (stateIndex root (.until false A f g)) A)) at hlocal
      apply until_positive_of_step C (r.label node.val).2 A f g
      rcases hlocal with hg | ⟨hf, hnext⟩
      · exact Or.inl (ihg _ _ hgl
          (run_child_accepts_at C (finiteAutomaton root) r i s hv ha node.val _ hg))
      · refine Or.inr ⟨ihf _ _ hfl
          (run_child_accepts_at C (finiteAutomaton root) r i s hv ha node.val _ hf), ?_⟩
        obtain ⟨mu, hmu⟩ := (acg_box_coverage_iff C (runChildLabels r node.val)
          (r.label node.val).2 (stateIndex root (.until false A f g)) A).mp hnext
        refine ⟨mu, ?_⟩
        intro t ht
        obtain ⟨k, hk, hl⟩ := hmu t ht
        let child : ActualNode r := ⟨node.val ++ [k], hk⟩
        have hcl : candidateLabel root (r.label child.val).1 = .until false A f g := by
          change candidateLabel root (r.label (node.val ++ [k])).1 = _
          rw [hl]
          exact hul
        have hcRel := until_child_is_rejecting root r A f g child node ⟨k, rfl⟩ hcl
        have h := ih child hcRel hcl
        change Holds C (r.label (node.val ++ [k])).2 (.until false A f g) at h
        simpa only [hl] using h)
  have hl : candidateLabel root (r.label []).1 = .until false A f g := by
    rw [hv.1]
    exact hi
  have h := hroot hl
  simpa only [hv.1] using h

/-- Unconditional soundness for until whose operands are in the verified next fragment. -/
theorem finite_until_nextFragment_sound {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until false A f g)
    (hf : NextFragment f) (hg : NextFragment g)
    (ha : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    Holds C s (.until false A f g) := by
  apply finite_until_sound C root i s A f g hi ?_ ?_ ha
  · intro j t hj hacc
    have h := (finite_nextFragment_correct C root j t (by rw [hj]; exact hf)).mp hacc
    simpa only [hj] using h
  · intro j t hj hacc
    have h := (finite_nextFragment_correct C root j t (by rw [hj]; exact hg)).mp hacc
    simpa only [hj] using h

/-- Source-level compiler soundness for until over arbitrary Boolean/next operands. -/
theorem compile_until_nextOnly_sound {P Agt S : Type} (C : CGS P Agt S)
    (hscope : C.InThesisScope) (s : S) (A : Agt → Prop) (f g : ATLForm P Agt)
    (hf : NextOnly f) (hg : NextOnly g)
    (ha : AcceptsCGSByRunFrom C (compile (.au A f g)).automaton
      (compile (.au A f g)).automaton.q0 s) :
    models C s (.au A f g) := by
  letI : Finite Agt := hscope.2.1
  have h := finite_until_nextFragment_sound C (normalize (.au A f g) false)
    (finiteAutomaton (normalize (.au A f g) false)).q0 s A
    (normalize f false) (normalize g false)
    (finite_initial_label _) (normalize_nextOnly f false hf) (normalize_nextOnly g false hg) ha
  exact (normalize_correct C (.au A f g) false s).mp h

#print axioms run_nodes_prefix
#print axioms run_node_accepts
#print axioms finite_until_sound
#print axioms finite_until_nextFragment_sound
#print axioms compile_until_nextOnly_sound


-- Constructing accepting until runs from a well-founded progress certificate.

/-- Full acceptance equation at a positive-until root.
Its recursive acceptance premise must still be justified by progress. -/
theorem finite_until_root_iff {P Agt S : Type} [Finite Agt] (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until false A f g) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root g) s ∨
      (AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root f) s ∧
        acgAtomCoverage C
          (fun x => AcceptsCGSByRunFrom C (finiteAutomaton root) x.1 x.2) s
          (.box (stateIndex root (.until false A f g)) A)) := by
  classical
  have hd : (finiteAutomaton root).delta i (C.labeling s) =
      .or (.var (.silent (stateIndex root g)))
        (.and (.var (.silent (stateIndex root f)))
          (.var (.box (stateIndex root (.until false A f g)) A))) := by
    simp [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom]
  constructor
  · intro h
    have hr := ACGRunOps.acceptance_root_condition C (finiteAutomaton root) i s h
    simpa only [hd, evalPosBool, acgAtomCoverage] using hr
  · rintro (hg | ⟨hf, mu, hmu⟩)
    · apply ACGRunOps.accepts_finite_family C (finiteAutomaton root) i s 1
        (fun _ => (stateIndex root g, s)) (fun _ => hg)
      rw [hd]
      exact Or.inl ⟨0, rfl⟩
    · letI : Finite (CoalitionMove C (complement A) s) := finite_coalition_moves C _ s
      obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (CoalitionMove C (complement A) s)
      let targets : Fin (n + 1) → CandidateIndex root × S :=
        Fin.cases (stateIndex root f, s)
          (fun k => (stateIndex root (.until false A f g),
            C.tau s (combineMoves C A s mu (e.symm k))))
      apply ACGRunOps.accepts_finite_family C (finiteAutomaton root) i s (n + 1) targets
      · intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · exact hf
        · exact hmu (e.symm j)
      · rw [hd]
        refine Or.inr ⟨⟨0, rfl⟩, mu, ?_⟩
        intro nu
        refine ⟨(e nu).succ, ?_⟩
        simp only [targets, Fin.cases_succ, Equiv.symm_apply_apply]

/-- A progress certificate may store an entire history and its strategy memory.
Only the selected continuation relation must decrease, not the CGS transition graph. -/
def UntilProgress {P Agt S X : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (f g : Form P Agt)
    (state : X → S) (R : X → X → Prop) : Prop :=
  ∀ x, Holds C (state x) g ∨
    (Holds C (state x) f ∧ ∃ mu : CoalitionMove C A (state x),
      ∀ t, moveOutcome C A (state x) mu t →
        ∃ y, R y x ∧ state y = t)

/-- Completeness from accessible progress; operand completeness is explicit.
Accessibility is a proof obligation, never an axiom or a presumed natural bound. -/
theorem finite_until_complete_of_progress {P Agt S X : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt)
    (A : Agt → Prop) (f g : Form P Agt)
    (state : X → S) (R : X → X → Prop)
    (hprogress : UntilProgress C A f g state R)
    (ihf : ∀ j t, candidateLabel root j = f →
      Holds C t f → AcceptsCGSByRunFrom C (finiteAutomaton root) j t)
    (ihg : ∀ j t, candidateLabel root j = g →
      Holds C t g → AcceptsCGSByRunFrom C (finiteAutomaton root) j t)
    (x : X) (hx : Acc R x) (i : CandidateIndex root)
    (hi : candidateLabel root i = .until false A f g) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i (state x) := by
  have aux : ∀ x, Acc R x → ∀ i : CandidateIndex root,
      candidateLabel root i = .until false A f g →
      AcceptsCGSByRunFrom C (finiteAutomaton root) i (state x) := by
    intro x hacc
    induction hacc with
    | intro x hchildren ih =>
      intro i hi
      have ht := delta_targets_closed root (candidateLabel root i)
        (candidateLabel_mem root i) (C.labeling (state x))
      rw [hi] at ht
      change (g ∈ closureCandidates root) ∧
        ((f ∈ closureCandidates root) ∧ (.until false A f g ∈ closureCandidates root)) at ht
      have hgl := stateIndex_label root g ht.1
      have hfl := stateIndex_label root f ht.2.1
      have hul := stateIndex_label root (.until false A f g) ht.2.2
      apply (finite_until_root_iff C root i (state x) A f g hi).mpr
      rcases hprogress x with hg | ⟨hf, mu, hmu⟩
      · exact Or.inl (ihg _ _ hgl hg)
      · refine Or.inr ⟨ihf _ _ hfl hf, ?_⟩
        apply (acg_box_coverage_iff C
          (fun z => AcceptsCGSByRunFrom C (finiteAutomaton root) z.1 z.2)
          (state x) (stateIndex root (.until false A f g)) A).mpr
        refine ⟨mu, ?_⟩
        intro t ht
        obtain ⟨y, hy, heq⟩ := hmu t ht
        have h := ih y hy (stateIndex root (.until false A f g)) hul
        simpa only [heq] using h
  exact aux x hx i hi

/-- The same certificate also implies ATL satisfaction, independently of automata. -/
theorem until_holds_of_progress {P Agt S X : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (f g : Form P Agt)
    (state : X → S) (R : X → X → Prop)
    (hp : UntilProgress C A f g state R) (x : X) (hx : Acc R x) :
    Holds C (state x) (.until false A f g) := by
  induction hx with
  | intro x hchildren ih =>
    apply until_positive_of_step C (state x) A f g
    rcases hp x with hg | ⟨hf, mu, hmu⟩
    · exact Or.inl hg
    · refine Or.inr ⟨hf, mu, ?_⟩
      intro t ht
      obtain ⟨y, hy, heq⟩ := hmu t ht
      simpa only [heq] using ih y hy

theorem finite_until_nextFragment_complete_of_progress
    {P Agt S X : Type} [Finite Agt] (C : CGS P Agt S)
    (root : Form P Agt) (A : Agt → Prop) (f g : Form P Agt)
    (hf : NextFragment f) (hg : NextFragment g)
    (state : X → S) (R : X → X → Prop)
    (hp : UntilProgress C A f g state R)
    (x : X) (hx : Acc R x) (i : CandidateIndex root)
    (hi : candidateLabel root i = .until false A f g) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i (state x) := by
  apply finite_until_complete_of_progress C root A f g state R hp ?_ ?_ x hx i hi
  · intro j t hj ht
    apply (finite_nextFragment_correct C root j t (by rw [hj]; exact hf)).mpr
    simpa only [hj] using ht
  · intro j t hj ht
    apply (finite_nextFragment_correct C root j t (by rw [hj]; exact hg)).mpr
    simpa only [hj] using ht

#print axioms finite_until_root_iff
#print axioms finite_until_complete_of_progress
#print axioms until_holds_of_progress
#print axioms finite_until_nextFragment_complete_of_progress


-- Deriving progress from the original history-dependent winning strategy.

/-- Compatible successive residual strategies determine an outcome of the first one. -/
theorem residual_strategies_out {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (states : Nat → S) (strategies : Nat → Strategy C A)
    (hres : ∀ n, strategyAfter C A (strategies n) (states n) = strategies (n + 1))
    (hmove : ∀ n, moveOutcome C A (states n)
      (strategies n [states n] (by simp)) (states (n + 1))) :
    out_paths C A (states 0) (strategies 0) states := by
  have allowed : ∀ n k, strategyAllows C A (strategies k)
      (pathHistory (fun j => states (k + j)) n) (history_not_empty _ _)
      (states (k + n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro k
      have hh : pathHistory (fun j => states (k + j)) 0 = [states k] := by
        rw [pathHistory_zero, Nat.add_zero]
      exact (strategyAllows_congr C A (strategies k)
        (history_not_empty _ _) (by simp) hh (states (k + 1))).mpr (hmove k)
    | succ n ih =>
      intro k
      have heq : (fun j => states (k + j)) =
          prependPath (states k) (fun j => states (k + 1 + j)) := by
        funext j
        cases j with
        | zero => simp [prependPath]
        | succ j => simp [prependPath, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      have hh : pathHistory (fun j => states (k + j)) (n + 1) =
          states k :: pathHistory (fun j => states (k + 1 + j)) n := by
        rw [heq, pathHistory_prepend]
      apply (strategyAllows_congr C A (strategies k)
        (history_not_empty _ _) (by simp) hh (states (k + (n + 1) + 1))).mpr
      apply (strategyAfter_allows C A (strategies k) (states k)
        (pathHistory (fun j => states (k + 1 + j)) n)
        (history_not_empty _ _) (states (k + (n + 1) + 1))).mp
      rw [hres k]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k + 1)
  refine ⟨rfl, ?_⟩
  intro n
  have heq : (fun j => states (0 + j)) = states := by
    funext j
    rw [Nat.zero_add]
  have hh := congrArg (fun path : Path S => pathHistory path n) heq
  have ht : states (0 + n + 1) = states (n + 1) := by rw [Nat.zero_add]
  have h : strategyAllows C A (strategies 0)
      (pathHistory (fun j => states (0 + j)) n) (history_not_empty _ _)
      (states (n + 1)) := ht ▸ allowed n 0
  exact (strategyAllows_congr C A (strategies 0)
    (history_not_empty _ _) (history_not_empty _ _) hh (states (n + 1))).mp h

/-- A position retains its entire residual strategy, not just a CGS state. -/
structure UntilPosition {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (f g : Form P Agt) where
  state : S
  strategy : Strategy C A
  wins : ∀ path, out_paths C A state strategy path →
    PathUntil (fun t => Holds C t f) (fun t => Holds C t g) path

def UntilContinuation {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (f g : Form P Agt)
    (child parent : UntilPosition C A f g) : Prop :=
  ¬ Holds C parent.state g ∧
  moveOutcome C A parent.state (parent.strategy [parent.state] (by simp)) child.state ∧
  child.strategy = strategyAfter C A parent.strategy parent.state

theorem until_positions_progress {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (f g : Form P Agt) :
    UntilProgress C A f g (fun x : UntilPosition C A f g => x.state)
      (UntilContinuation C A f g) := by
  classical
  intro x
  by_cases hg : Holds C x.state g
  · exact Or.inl hg
  have hf : Holds C x.state f := by
    obtain ⟨path, hout⟩ := out_paths_nonempty C A x.state x.strategy
    obtain ⟨n, hn, hbefore⟩ := x.wins path hout
    cases n with
    | zero => exact False.elim (hg (by simpa only [hout.1] using hn))
    | succ n => simpa only [hout.1] using hbefore 0 (Nat.zero_lt_succ n)
  refine Or.inr ⟨hf, x.strategy [x.state] (by simp), ?_⟩
  intro t ht
  let y : UntilPosition C A f g :=
    ⟨t, strategyAfter C A x.strategy x.state,
      until_strategy_after C A x.strategy x.state t
        (fun u => Holds C u f) (fun u => Holds C u g) x.wins hg ht⟩
  exact ⟨y, ⟨hg, ht, rfl⟩, rfl⟩

/-- An infinite continuation chain would be a losing outcome of a winning strategy. -/
theorem until_position_accessible {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (f g : Form P Agt) (x : UntilPosition C A f g) :
    Acc (UntilContinuation C A f g) x := by
  classical
  by_contra hx
  let Bad := {y : UntilPosition C A f g // ¬ Acc (UntilContinuation C A f g) y}
  let start : Bad := ⟨x, hx⟩
  have next_exists (y : Bad) :
      ∃ z : Bad, UntilContinuation C A f g z.val y.val := by
    obtain ⟨z, hz, hn⟩ :=
      inaccessible_has_predecessor (UntilContinuation C A f g) y.val y.property
    exact ⟨⟨z, hn⟩, hz⟩
  let next : Bad → Bad := fun y => Classical.choose (next_exists y)
  have next_spec (y : Bad) : UntilContinuation C A f g (next y).val y.val :=
    Classical.choose_spec (next_exists y)
  let walk : Nat → Bad := Nat.rec start (fun _ y => next y)
  let states : Nat → S := fun n => (walk n).val.state
  let strategies : Nat → Strategy C A := fun n => (walk n).val.strategy
  have hres : ∀ n, strategyAfter C A (strategies n) (states n) = strategies (n + 1) :=
    fun n => (next_spec (walk n)).2.2.symm
  have hmove : ∀ n, moveOutcome C A (states n)
      (strategies n [states n] (by simp)) (states (n + 1)) :=
    fun n => (next_spec (walk n)).2.1
  have hout := residual_strategies_out C A states strategies hres hmove
  obtain ⟨n, hn, _⟩ := x.wins states hout
  exact (next_spec (walk n)).1 hn

/-- Full completeness step for positive until, with only operand completeness assumed. -/
theorem finite_until_complete {P Agt S : Type} [Finite Agt] (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until false A f g)
    (ihf : ∀ j t, candidateLabel root j = f →
      Holds C t f → AcceptsCGSByRunFrom C (finiteAutomaton root) j t)
    (ihg : ∀ j t, candidateLabel root j = g →
      Holds C t g → AcceptsCGSByRunFrom C (finiteAutomaton root) j t)
    (h : Holds C s (.until false A f g)) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s := by
  obtain ⟨F, hF⟩ := h
  let x : UntilPosition C A f g := ⟨s, F, hF⟩
  exact finite_until_complete_of_progress C root A f g
    (fun y : UntilPosition C A f g => y.state) (UntilContinuation C A f g)
    (until_positions_progress C A f g) ihf ihg x
    (until_position_accessible C A f g x) i hi

theorem finite_until_nextFragment_correct {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until false A f g)
    (hf : NextFragment f) (hg : NextFragment g) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔ Holds C s (.until false A f g) := by
  constructor
  · exact finite_until_nextFragment_sound C root i s A f g hi hf hg
  · intro h
    apply finite_until_complete C root i s A f g hi ?_ ?_ h
    · intro j t hj ht
      apply (finite_nextFragment_correct C root j t (by rw [hj]; exact hf)).mpr
      simpa only [hj] using ht
    · intro j t hj ht
      apply (finite_nextFragment_correct C root j t (by rw [hj]; exact hg)).mpr
      simpa only [hj] using ht

/-- The full Correct contract for until with Boolean/next operands. -/
theorem compile_until_nextOnly_correct {P Agt : Type} (A : Agt → Prop)
    (f g : ATLForm P Agt) (hf : NextOnly f) (hg : NextOnly g) :
    Correct (.au A f g) (compile (.au A f g)) := by
  intro S C hscope s
  letI : Finite Agt := hscope.2.1
  have h := finite_until_nextFragment_correct C (normalize (.au A f g) false)
    (finiteAutomaton (normalize (.au A f g) false)).q0 s A
    (normalize f false) (normalize g false) (finite_initial_label _)
    (normalize_nextOnly f false hf) (normalize_nextOnly g false hg)
  exact h.trans (normalize_correct C (.au A f g) false s)

#print axioms residual_strategies_out
#print axioms until_positions_progress
#print axioms until_position_accessible
#print axioms finite_until_complete
#print axioms finite_until_nextFragment_correct
#print axioms compile_until_nextOnly_correct


-- Soundness of positive globally by a preserved semantic invariant.

/-- A state-based choice is used inside the existing history-strategy type.
This constructs a particular strategy, without restricting the general semantics. -/
noncomputable def preservingStrategy {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (W : S → Prop)
    (hstep : ∀ s, W s → ∃ mu : CoalitionMove C A s,
      ∀ t, moveOutcome C A s mu t → W t) : Strategy C A := by
  classical
  intro h hne
  exact if hw : W (h.getLast hne) then Classical.choose (hstep (h.getLast hne) hw)
    else defaultCoalitionMove C A (h.getLast hne)

theorem preservingStrategy_step {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (W : S → Prop)
    (hstep : ∀ s, W s → ∃ mu : CoalitionMove C A s,
      ∀ t, moveOutcome C A s mu t → W t)
    (h : List S) (hne : h ≠ []) (hw : W (h.getLast hne)) (t : S)
    (ht : strategyAllows C A (preservingStrategy C A W hstep) h hne t) :
    W t := by
  classical
  apply Classical.choose_spec (hstep (h.getLast hne) hw) t
  simpa only [strategyAllows, preservingStrategy, dif_pos hw] using ht

/-- Every outcome stays in W at every finite position. -/
theorem preservingStrategy_invariant {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (W : S → Prop)
    (hstep : ∀ s, W s → ∃ mu : CoalitionMove C A s,
      ∀ t, moveOutcome C A s mu t → W t)
    (s : S) (hs : W s) (path : Path S)
    (hout : out_paths C A s (preservingStrategy C A W hstep) path) :
    ∀ n, W (path n) := by
  intro n
  induction n with
  | zero => simpa only [hout.1] using hs
  | succ n ih =>
    exact preservingStrategy_step C A W hstep (pathHistory path n)
      (history_not_empty path n) (by simpa only [pathHistory_getLast] using ih)
      (path (n + 1)) (hout.2 n)

/-- Semantic invariant rule for globally, proved directly from strategies and outcomes. -/
theorem globally_of_invariant {P Agt S : Type} (C : CGS P Agt S)
    (A : Agt → Prop) (f : Form P Agt) (W : S → Prop)
    (hgood : ∀ s, W s → Holds C s f)
    (hstep : ∀ s, W s → ∃ mu : CoalitionMove C A s,
      ∀ t, moveOutcome C A s mu t → W t)
    (s : S) (hs : W s) :
    Holds C s (.globally false A f) := by
  refine ⟨preservingStrategy C A W hstep, ?_⟩
  intro path hout n
  exact hgood (path n) (preservingStrategy_invariant C A W hstep s hs path hout n)

/-- Acceptance of G yields its operand and an enforceable accepting G continuation.
No soundness assumption about G is used here. -/
theorem finite_globally_acceptance_step {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally false A f)
    (ha : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root f) s ∧
      ∃ mu : CoalitionMove C A s, ∀ t, moveOutcome C A s mu t →
        AcceptsCGSByRunFrom C (finiteAutomaton root)
          (stateIndex root (.globally false A f)) t := by
  have h := ACGRunOps.acceptance_root_condition C (finiteAutomaton root) i s ha
  have hd : (finiteAutomaton root).delta i (C.labeling s) =
      .and (.var (.silent (stateIndex root f)))
        (.var (.box (stateIndex root (.globally false A f)) A)) := by
    simp [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom]
  rw [hd] at h
  exact ⟨h.1, (acg_box_coverage_iff C
    (fun x => AcceptsCGSByRunFrom C (finiteAutomaton root) x.1 x.2)
    s (stateIndex root (.globally false A f)) A).mp h.2⟩

/-- Global soundness for G with only operand soundness as an explicit hypothesis. -/
theorem finite_globally_sound {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally false A f)
    (ihf : ∀ j t, candidateLabel root j = f →
      AcceptsCGSByRunFrom C (finiteAutomaton root) j t → Holds C t f)
    (ha : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    Holds C s (.globally false A f) := by
  let W : S → Prop := fun t => ∃ j : CandidateIndex root,
    candidateLabel root j = .globally false A f ∧
      AcceptsCGSByRunFrom C (finiteAutomaton root) j t
  have hclosed : ∀ t, W t →
      Holds C t f ∧ ∃ mu : CoalitionMove C A t,
        ∀ u, moveOutcome C A t mu u → W u := by
    rintro t ⟨j, hj, hacc⟩
    have ht := delta_targets_closed root (candidateLabel root j)
      (candidateLabel_mem root j) (C.labeling t)
    rw [hj] at ht
    change (f ∈ closureCandidates root) ∧ (.globally false A f ∈ closureCandidates root) at ht
    have hfl := stateIndex_label root f ht.1
    have hgl := stateIndex_label root (.globally false A f) ht.2
    obtain ⟨hf, mu, hmu⟩ := finite_globally_acceptance_step C root j t A f hj hacc
    exact ⟨ihf _ _ hfl hf, mu, fun u hu => ⟨_, hgl, hmu u hu⟩⟩
  exact globally_of_invariant C A f W (fun t ht => (hclosed t ht).1)
    (fun t ht => (hclosed t ht).2) s ⟨i, hi, ha⟩

theorem finite_globally_nextFragment_sound {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally false A f) (hf : NextFragment f)
    (ha : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    Holds C s (.globally false A f) := by
  apply finite_globally_sound C root i s A f hi ?_ ha
  intro j t hj hacc
  have h := (finite_nextFragment_correct C root j t (by rw [hj]; exact hf)).mp hacc
  simpa only [hj] using h

theorem compile_globally_nextOnly_sound {P Agt S : Type} (C : CGS P Agt S)
    (hscope : C.InThesisScope) (s : S) (A : Agt → Prop) (f : ATLForm P Agt)
    (hf : NextOnly f)
    (ha : AcceptsCGSByRunFrom C (compile (.ag A f)).automaton
      (compile (.ag A f)).automaton.q0 s) :
    models C s (.ag A f) := by
  letI : Finite Agt := hscope.2.1
  have h := finite_globally_nextFragment_sound C (normalize (.ag A f) false)
    (finiteAutomaton (normalize (.ag A f) false)).q0 s A (normalize f false)
    (finite_initial_label _) (normalize_nextOnly f false hf) ha
  exact (normalize_correct C (.ag A f) false s).mp h

#print axioms preservingStrategy_step
#print axioms preservingStrategy_invariant
#print axioms globally_of_invariant
#print axioms finite_globally_acceptance_step
#print axioms finite_globally_sound
#print axioms finite_globally_nextFragment_sound
#print axioms compile_globally_nextOnly_sound


-- Persistent unfolding: an accepting spine with accepting side runs.
namespace PersistentRun

structure Plan (X L : Type) where
  label : X → L
  side : X → RunTree L
  arity : X → Nat
  next : (x : X) → Fin (arity x) → X

def nodes {X L : Type} (p : Plan X L) : X → List Nat → Prop
  | _, [] => True
  | x, 0 :: xs => (p.side x).nodes xs
  | x, (k + 1) :: xs =>
      if hk : k < p.arity x then nodes p (p.next x ⟨k, hk⟩) xs else False

def label {X L : Type} (p : Plan X L) : X → List Nat → L
  | x, [] => p.label x
  | x, 0 :: xs => (p.side x).label xs
  | x, (k + 1) :: xs =>
      if hk : k < p.arity x then label p (p.next x ⟨k, hk⟩) xs else p.label x

theorem nodes_singleton {X L : Type} (p : Plan X L) (x : X) (k : Nat) :
    nodes p x [k] ↔ k ≤ p.arity x := by
  cases k with
  | zero => simp [nodes, (p.side x).root]
  | succ k => simp [nodes]; omega

theorem nodes_parent {X L : Type} (p : Plan X L) (x : X)
    (xs : List Nat) (j : Nat) (h : nodes p x (xs ++ [j])) : nodes p x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons k xs ih =>
    cases k with
    | zero => exact (p.side x).parent_closed xs j h
    | succ k =>
      by_cases hk : k < p.arity x
      · simp only [List.cons_append, nodes, dif_pos hk] at h ⊢
        exact ih _ h
      · simp only [List.cons_append, nodes, dif_neg hk] at h

theorem nodes_sibling {X L : Type} (p : Plan X L) (x : X)
    (xs : List Nat) (i j : Nat) (hji : j < i)
    (h : nodes p x (xs ++ [i])) : nodes p x (xs ++ [j]) := by
  induction xs generalizing x with
  | nil =>
    apply (nodes_singleton p x j).mpr
    have hi := (nodes_singleton p x i).mp h
    omega
  | cons k xs ih =>
    cases k with
    | zero => exact (p.side x).sibling_closed xs i j hji h
    | succ k =>
      by_cases hk : k < p.arity x
      · simp only [List.cons_append, nodes, dif_pos hk] at h ⊢
        exact ih _ h
      · simp only [List.cons_append, nodes, dif_neg hk] at h

def tree {X L : Type} (p : Plan X L) (x : X) : RunTree L where
  nodes := nodes p x
  root := True.intro
  parent_closed := nodes_parent p x
  sibling_closed := nodes_sibling p x
  label := label p x

theorem root_children {X L : Type} (p : Plan X L) (x : X) :
    runChildLabels (tree p x) [] =
      fun z => (p.side x).label [] = z ∨
        ∃ k : Fin (p.arity x), p.label (p.next x k) = z := by
  funext z
  apply propext
  constructor
  · rintro ⟨k, hk, hl⟩
    cases k with
    | zero => exact Or.inl hl
    | succ k =>
      have hlt : k < p.arity x := by
        have hle := (nodes_singleton p x (k + 1)).mp hk
        omega
      refine Or.inr ⟨⟨k, hlt⟩, ?_⟩
      simpa only [List.nil_append, tree, label, dif_pos hlt] using hl
  · rintro (hl | ⟨k, hl⟩)
    · exact ⟨0, (p.side x).root, hl⟩
    · refine ⟨k.val + 1, ?_, ?_⟩
      · exact (nodes_singleton p x _).mpr (by have := k.isLt; omega)
      · simpa only [List.nil_append, tree, label, dif_pos k.isLt] using hl

theorem zero_child_labels {X L : Type} (p : Plan X L) (x : X) (xs : List Nat) :
    runChildLabels (tree p x) (0 :: xs) = runChildLabels (p.side x) xs := rfl

theorem succ_child_labels {X L : Type} (p : Plan X L) (x : X)
    (k : Fin (p.arity x)) (xs : List Nat) :
    runChildLabels (tree p x) ((k.val + 1) :: xs) =
      runChildLabels (tree p (p.next x k)) xs := by
  funext z
  simp only [runChildLabels, List.cons_append, tree, nodes, label, dif_pos k.isLt]

/-- A finite-horizon induction proves Buchi for every infinite branch.
At each spine node we either enter an accepting side run or keep a good spine label. -/
theorem buchi {X L : Type} (p : Plan X L) (F : L → Prop)
    (hlabel : ∀ x, F (p.label x))
    (hside : ∀ x, ACGRunOps.Buchi F (p.side x)) (x : X) :
    ACGRunOps.Buchi F (tree p x) := by
  have aux : ∀ n x branch, RunBranch (tree p x) branch →
      ∃ m, n ≤ m ∧ F ((tree p x).label (branch m)) := by
    intro n
    induction n with
    | zero =>
      intro x branch hb
      exact ⟨0, Nat.zero_le _, by rw [hb.1]; exact hlabel x⟩
    | succ n ih =>
      intro x branch hb
      obtain ⟨k, hk, ht, heq⟩ := ACGRunOps.branch_tail (tree p x) branch hb
      cases k with
      | zero =>
        have hs : RunBranch (p.side x) (fun j => (branch (j + 1)).tail) :=
          ⟨ht.1, ht.2.1, ht.2.2⟩
        obtain ⟨m, hm, hF⟩ := hside x _ hs n
        refine ⟨m + 1, by omega, ?_⟩
        rw [heq m]
        exact hF
      | succ k =>
        have hlt : k < p.arity x := by
          have hle := (nodes_singleton p x (k + 1)).mp hk
          omega
        let idx : Fin (p.arity x) := ⟨k, hlt⟩
        have hs : RunBranch (tree p (p.next x idx))
            (fun j => (branch (j + 1)).tail) := by
          refine ⟨ht.1, ?_, ht.2.2⟩
          intro j
          have hj := ht.2.1 j
          change nodes p x ((k + 1) :: (branch (j + 1)).tail) at hj
          change nodes p (p.next x ⟨k, hlt⟩) (branch (j + 1)).tail
          simpa only [nodes, dif_pos hlt] using hj
        obtain ⟨m, hm, hF⟩ := ih (p.next x idx) _ hs
        refine ⟨m + 1, by omega, ?_⟩
        rw [heq m]
        simpa only [tree, label, dif_pos hlt] using hF
  intro branch hb n
  exact aux n x branch hb

/-- The infinite unfolding is valid when every side run and every spine root is valid. -/
theorem valid {P Agt S Q X : Type} (C : CGS P Agt S)
    (aut : ACG (P → Prop) Agt Q) (p : Plan X (Q × S))
    (hside : ∀ x, validACGRunFrom C aut ((p.side x).label []).1
      ((p.side x).label []).2 (p.side x))
    (hroot : ∀ x, evalPosBool
      (acgAtomCoverage C
        (fun z => (p.side x).label [] = z ∨
          ∃ k : Fin (p.arity x), p.label (p.next x k) = z)
        (p.label x).2)
      (aut.delta (p.label x).1 (C.labeling (p.label x).2))) (x : X) :
    validACGRunFrom C aut (p.label x).1 (p.label x).2 (tree p x) := by
  refine ⟨rfl, ?_⟩
  intro xs hx
  induction xs generalizing x with
  | nil =>
    refine ⟨acgAtomCoverage C (runChildLabels (tree p x) []) (p.label x).2, ?_, ?_⟩
    · change evalPosBool
        (acgAtomCoverage C (runChildLabels (tree p x) []) (p.label x).2)
        (aut.delta (p.label x).1 (C.labeling (p.label x).2))
      rw [root_children]
      exact hroot x
    · exact fun _ h => h
  | cons k xs ih =>
    cases k with
    | zero =>
      obtain ⟨H, hH, hc⟩ := (hside x).2 xs hx
      exact ⟨H, hH, hc⟩
    | succ k =>
      have hlt : k < p.arity x := by
        by_contra hn
        simp only [tree, nodes, dif_neg hn] at hx
      let idx : Fin (p.arity x) := ⟨k, hlt⟩
      have hxs : (tree p (p.next x idx)).nodes xs := by
        simpa only [tree, nodes, dif_pos hlt] using hx
      obtain ⟨H, hH, hc⟩ := ih (p.next x idx) hxs
      refine ⟨H, ?_, ?_⟩
      · simpa only [tree, label, dif_pos hlt] using hH
      · intro a ha
        change acgAtomCoverage C (runChildLabels (tree p x) ((idx.val + 1) :: xs))
          ((tree p x).label ((idx.val + 1) :: xs)).2 a
        rw [succ_child_labels]
        simpa only [tree, label, dif_pos idx.isLt] using hc a ha

#print axioms nodes_parent
#print axioms nodes_sibling
#print axioms buchi
#print axioms valid

end PersistentRun


/-- Completeness of positive G via a persistent run, with operand completeness explicit. -/
theorem finite_globally_complete {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally false A f)
    (ihf : ∀ j t, candidateLabel root j = f →
      Holds C t f → AcceptsCGSByRunFrom C (finiteAutomaton root) j t)
    (h : Holds C s (.globally false A f)) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s := by
  classical
  have ht := delta_targets_closed root (candidateLabel root i)
    (candidateLabel_mem root i) (C.labeling s)
  rw [hi] at ht
  change (f ∈ closureCandidates root) ∧ (.globally false A f ∈ closureCandidates root) at ht
  have hfl := stateIndex_label root f ht.1
  have hgl := stateIndex_label root (.globally false A f) ht.2
  let X := {z : CandidateIndex root × S //
    candidateLabel root z.1 = .globally false A f ∧ Holds C z.2 (.globally false A f)}
  let start : X := ⟨(i, s), hi, h⟩
  have data (x : X) : ∃ mu : CoalitionMove C A x.val.2,
      (∀ nu : CoalitionMove C (complement A) x.val.2,
        Holds C (C.tau x.val.2 (combineMoves C A x.val.2 mu nu)) (.globally false A f)) ∧
      AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root f) x.val.2 := by
    obtain ⟨hf, mu, hmu⟩ := globally_positive_step C x.val.2 A f x.property.2
    refine ⟨mu, ?_, ihf _ _ hfl hf⟩
    intro nu
    exact hmu _ ⟨combineMoves C A x.val.2 mu nu,
      restrict_combine_left C A x.val.2 mu nu, rfl⟩
  choose mu hmu hoperand using data
  let side : X → ACGRun (CandidateIndex root) S :=
    fun x => Classical.choose (hoperand x)
  have hside (x : X) :
      validACGRunFrom C (finiteAutomaton root) (stateIndex root f) x.val.2 (side x) ∧
        acceptingACGRun (finiteAutomaton root) (side x) :=
    Classical.choose_spec (hoperand x)
  have hsideLabel (x : X) : (side x).label [] = (stateIndex root f, x.val.2) :=
    (hside x).1.1
  have enumeration (x : X) :
      ∃ n, Nonempty (CoalitionMove C (complement A) x.val.2 ≃ Fin n) := by
    letI : Finite (CoalitionMove C (complement A) x.val.2) :=
      finite_coalition_moves C _ x.val.2
    exact Finite.exists_equiv_fin _
  choose arity he using enumeration
  let e (x : X) : CoalitionMove C (complement A) x.val.2 ≃ Fin (arity x) :=
    Classical.choice (he x)
  let next (x : X) (k : Fin (arity x)) : X :=
    ⟨(stateIndex root (.globally false A f),
      C.tau x.val.2 (combineMoves C A x.val.2 (mu x) ((e x).symm k))),
      hgl, hmu x ((e x).symm k)⟩
  let p : PersistentRun.Plan X (CandidateIndex root × S) :=
    ⟨fun x => x.val, side, arity, next⟩
  have hvside : ∀ x, validACGRunFrom C (finiteAutomaton root)
      ((p.side x).label []).1 ((p.side x).label []).2 (p.side x) := by
    intro x
    change validACGRunFrom C (finiteAutomaton root)
      ((side x).label []).1 ((side x).label []).2 (side x)
    rw [hsideLabel]
    exact (hside x).1
  have hvroot : ∀ x, evalPosBool
      (acgAtomCoverage C
        (fun z => (p.side x).label [] = z ∨
          ∃ k : Fin (p.arity x), p.label (p.next x k) = z) (p.label x).2)
      ((finiteAutomaton root).delta (p.label x).1 (C.labeling (p.label x).2)) := by
    intro x
    have hd : (finiteAutomaton root).delta x.val.1 (C.labeling x.val.2) =
        .and (.var (.silent (stateIndex root f)))
          (.var (.box (stateIndex root (.globally false A f)) A)) := by
      simp [finiteAutomaton, x.property.1, deltaSpec, mapPosBool, mapAtom]
    change evalPosBool _ ((finiteAutomaton root).delta x.val.1 (C.labeling x.val.2))
    rw [hd]
    refine ⟨Or.inl (hsideLabel x), mu x, ?_⟩
    intro nu
    refine Or.inr ⟨e x nu, ?_⟩
    change (stateIndex root (.globally false A f),
      C.tau x.val.2 (combineMoves C A x.val.2 (mu x) ((e x).symm (e x nu)))) =
        (stateIndex root (.globally false A f),
          C.tau x.val.2 (combineMoves C A x.val.2 (mu x) nu))
    rw [Equiv.symm_apply_apply]
  have hB : ∀ x, (finiteAutomaton root).B (p.label x).1 := by
    intro x
    change buchiSpec (candidateLabel root x.val.1)
    rw [x.property.1]
    trivial
  refine ⟨PersistentRun.tree p start,
    PersistentRun.valid C (finiteAutomaton root) p hvside hvroot start, ?_⟩
  exact PersistentRun.buchi p (fun z => (finiteAutomaton root).B z.1)
    hB (fun x => (hside x).2) start

theorem finite_globally_nextFragment_correct {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally false A f) (hf : NextFragment f) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔ Holds C s (.globally false A f) := by
  constructor
  · exact finite_globally_nextFragment_sound C root i s A f hi hf
  · intro h
    apply finite_globally_complete C root i s A f hi ?_ h
    intro j t hj ht
    apply (finite_nextFragment_correct C root j t (by rw [hj]; exact hf)).mpr
    simpa only [hj] using ht

theorem compile_globally_nextOnly_correct {P Agt : Type}
    (A : Agt → Prop) (f : ATLForm P Agt) (hf : NextOnly f) :
    Correct (.ag A f) (compile (.ag A f)) := by
  intro S C hscope s
  letI : Finite Agt := hscope.2.1
  have h := finite_globally_nextFragment_correct C (normalize (.ag A f) false)
    (finiteAutomaton (normalize (.ag A f) false)).q0 s A (normalize f false)
    (finite_initial_label _) (normalize_nextOnly f false hf)
  exact h.trans (normalize_correct C (.ag A f) false s)

#print axioms finite_globally_complete
#print axioms finite_globally_nextFragment_correct
#print axioms compile_globally_nextOnly_correct


-- Soundness of negated globally: every received move has a suitable response.

/-- The induction hypothesis concerns the normalized negation of the operand.
The recurring negative-G obligation is handled by rejecting-child accessibility. -/
theorem finite_neg_globally_sound {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally true A f)
    (ihf : ∀ j t, candidateLabel root j = negate f →
      AcceptsCGSByRunFrom C (finiteAutomaton root) j t → Holds C t (negate f))
    (hacc : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    Holds C s (.globally true A f) := by
  obtain ⟨r, hv, ha⟩ := hacc
  have hroot := accepting_run_rejecting_induction root r ha
    (fun node => candidateLabel root (r.label node.val).1 = .globally true A f →
      Holds C (r.label node.val).2 (.globally true A f)) (by
      intro node ih hn
      have ht := delta_targets_closed root (candidateLabel root (r.label node.val).1)
        (candidateLabel_mem root (r.label node.val).1) (C.labeling (r.label node.val).2)
      rw [hn] at ht
      change (negate f ∈ closureCandidates root) ∧
        (.globally true A f ∈ closureCandidates root) at ht
      have hfl := stateIndex_label root (negate f) ht.1
      have hgl := stateIndex_label root (.globally true A f) ht.2
      obtain ⟨H, hH, hc⟩ := hv.2 node.val node.property
      have hlocal := evalPosBool_mono hc _ hH
      have hd : (finiteAutomaton root).delta (r.label node.val).1
          (C.labeling (r.label node.val).2) =
          .or (.var (.silent (stateIndex root (negate f))))
            (.var (.diamond (stateIndex root (.globally true A f)) (complement A))) := by
        simp [finiteAutomaton, hn, deltaSpec, mapPosBool, mapAtom]
      rw [hd] at hlocal
      change runChildLabels r node.val (stateIndex root (negate f), (r.label node.val).2) ∨
        acgAtomCoverage C (runChildLabels r node.val) (r.label node.val).2
          (.diamond (stateIndex root (.globally true A f)) (complement A)) at hlocal
      apply (local_globally_negative C (r.label node.val).2 A f).mp
      rcases hlocal with hf | hnext
      · exact Or.inl (ihf _ _ hfl
          (run_child_accepts_at C (finiteAutomaton root) r i s hv ha node.val _ hf))
      · apply Or.inr
        intro received
        obtain ⟨response, k, hk, hl⟩ := hnext received
        let child : ActualNode r := ⟨node.val ++ [k], hk⟩
        have hcl : candidateLabel root (r.label child.val).1 = .globally true A f := by
          change candidateLabel root (r.label (node.val ++ [k])).1 = _
          rw [hl]
          exact hgl
        have hrel := neg_globally_child_is_rejecting root r A f child node ⟨k, rfl⟩ hcl
        have h := ih child hrel hcl
        refine ⟨response, ?_⟩
        change Holds C (r.label (node.val ++ [k])).2 (.globally true A f) at h
        simpa only [hl] using h)
  have hl : candidateLabel root (r.label []).1 = .globally true A f := by
    rw [hv.1]
    exact hi
  have h := hroot hl
  simpa only [hv.1] using h

theorem finite_neg_globally_nextFragment_sound {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally true A f) (hf : NextFragment f)
    (ha : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    Holds C s (.globally true A f) := by
  apply finite_neg_globally_sound C root i s A f hi ?_ ha
  intro j t hj hacc
  have hneg : NextFragment (negate f) := (nextFragment_negate f).mpr hf
  have h := (finite_nextFragment_correct C root j t (by rw [hj]; exact hneg)).mp hacc
  simpa only [hj] using h

theorem compile_neg_globally_nextOnly_sound {P Agt S : Type} (C : CGS P Agt S)
    (hscope : C.InThesisScope) (s : S) (A : Agt → Prop) (f : ATLForm P Agt)
    (hf : NextOnly f)
    (ha : AcceptsCGSByRunFrom C (compile (.neg (.ag A f))).automaton
      (compile (.neg (.ag A f))).automaton.q0 s) :
    models C s (.neg (.ag A f)) := by
  letI : Finite Agt := hscope.2.1
  have h := finite_neg_globally_nextFragment_sound C (normalize (.neg (.ag A f)) false)
    (finiteAutomaton (normalize (.neg (.ag A f)) false)).q0 s A (normalize f false)
    (finite_initial_label _) (normalize_nextOnly f false hf) ha
  exact (normalize_correct C (.neg (.ag A f)) false s).mp h

/-- Positive and negative G cannot both be accepted, using the two soundness results.
No general automaton complementation or game determinacy is presumed. -/
theorem finite_globally_polarities_disjoint {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i j : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally false A f)
    (hj : candidateLabel root j = .globally true A f) (hf : NextFragment f) :
    ¬ (AcceptsCGSByRunFrom C (finiteAutomaton root) i s ∧
      AcceptsCGSByRunFrom C (finiteAutomaton root) j s) := by
  rintro ⟨hp, hn⟩
  have hpos := finite_globally_nextFragment_sound C root i s A f hi hf hp
  have hneg := finite_neg_globally_nextFragment_sound C root j s A f hj hf hn
  exact hneg hpos

#print axioms finite_neg_globally_sound
#print axioms finite_neg_globally_nextFragment_sound
#print axioms compile_neg_globally_nextOnly_sound
#print axioms finite_globally_polarities_disjoint


-- Completeness of negative G from an invariant of nonacceptance.

/-- Acceptance at negative G unfolds using finite response-dependent grafting. -/
theorem finite_neg_globally_root_iff {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally true A f) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root (negate f)) s ∨
      acgAtomCoverage C
        (fun x => AcceptsCGSByRunFrom C (finiteAutomaton root) x.1 x.2) s
        (.diamond (stateIndex root (.globally true A f)) (complement A)) := by
  classical
  have hd : (finiteAutomaton root).delta i (C.labeling s) =
      .or (.var (.silent (stateIndex root (negate f))))
        (.var (.diamond (stateIndex root (.globally true A f)) (complement A))) := by
    simp [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom]
  constructor
  · intro h
    have hr := ACGRunOps.acceptance_root_condition C (finiteAutomaton root) i s h
    simpa only [hd, evalPosBool, acgAtomCoverage] using hr
  · rintro (hf | hnext)
    · apply ACGRunOps.accepts_finite_family C (finiteAutomaton root) i s 1
        (fun _ => (stateIndex root (negate f), s)) (fun _ => hf)
      rw [hd]
      exact Or.inl ⟨0, rfl⟩
    · let response (received : CoalitionMove C (complement (complement A)) s) :
          CoalitionMove C (complement A) s := Classical.choose (hnext received)
      have hr (received : CoalitionMove C (complement (complement A)) s) :
          AcceptsCGSByRunFrom C (finiteAutomaton root)
            (stateIndex root (.globally true A f))
            (C.tau s (combineMoves C (complement A) s (response received) received)) :=
        Classical.choose_spec (hnext received)
      letI : Finite (CoalitionMove C (complement (complement A)) s) :=
        finite_coalition_moves C _ s
      obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
        (CoalitionMove C (complement (complement A)) s)
      apply ACGRunOps.accepts_finite_family C (finiteAutomaton root) i s n
        (fun k => (stateIndex root (.globally true A f),
          C.tau s (combineMoves C (complement A) s (response (e.symm k)) (e.symm k))))
        (fun k => hr (e.symm k))
      rw [hd]
      apply Or.inr
      intro received
      exact ⟨response received, e received, by simp only [Equiv.symm_apply_apply]⟩

/-- If negative G were not accepted, its nonacceptance region would enforce positive G.
Only completeness of the normalized negated operand is an induction hypothesis. -/
theorem finite_neg_globally_complete {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally true A f)
    (ihf : ∀ j t, candidateLabel root j = negate f →
      Holds C t (negate f) → AcceptsCGSByRunFrom C (finiteAutomaton root) j t)
    (h : Holds C s (.globally true A f)) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s := by
  classical
  by_contra hn
  have ht := delta_targets_closed root (candidateLabel root i)
    (candidateLabel_mem root i) (C.labeling s)
  rw [hi] at ht
  change (negate f ∈ closureCandidates root) ∧ (.globally true A f ∈ closureCandidates root) at ht
  have hfl := stateIndex_label root (negate f) ht.1
  have hgl := stateIndex_label root (.globally true A f) ht.2
  let W : S → Prop := fun t =>
    ¬ AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root (.globally true A f)) t
  have hgood : ∀ t, W t → Holds C t f := by
    intro t ht
    by_contra hf
    have hneg : Holds C t (negate f) := (negate_correct C f t).mpr hf
    apply ht
    apply (finite_neg_globally_root_iff C root
      (stateIndex root (.globally true A f)) t A f hgl).mpr
    exact Or.inl (ihf _ _ hfl hneg)
  have hstep : ∀ t, W t → ∃ mu : CoalitionMove C A t,
      ∀ u, moveOutcome C A t mu u → W u := by
    intro t ht
    apply (goranko_van_drimmelen C A t W).mpr
    intro hcounter
    apply ht
    apply (finite_neg_globally_root_iff C root
      (stateIndex root (.globally true A f)) t A f hgl).mpr
    apply Or.inr
    rw [acg_diamond_coverage_iff_counterMove, complement_twice]
    simpa only [W, not_not] using hcounter
  have hs : W s := by
    intro hcanonical
    apply hn
    apply (finite_neg_globally_root_iff C root i s A f hi).mpr
    exact (finite_neg_globally_root_iff C root
      (stateIndex root (.globally true A f)) s A f hgl).mp hcanonical
  have hpos := globally_of_invariant C A f W hgood hstep s hs
  exact h hpos

theorem finite_neg_globally_nextFragment_correct {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hi : candidateLabel root i = .globally true A f) (hf : NextFragment f) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔ Holds C s (.globally true A f) := by
  constructor
  · exact finite_neg_globally_nextFragment_sound C root i s A f hi hf
  · intro h
    apply finite_neg_globally_complete C root i s A f hi ?_ h
    intro j t hj ht
    have hnf := (nextFragment_negate f).mpr hf
    apply (finite_nextFragment_correct C root j t (by rw [hj]; exact hnf)).mpr
    simpa only [hj] using ht

theorem compile_neg_globally_nextOnly_correct {P Agt : Type}
    (A : Agt → Prop) (f : ATLForm P Agt) (hf : NextOnly f) :
    Correct (.neg (.ag A f)) (compile (.neg (.ag A f))) := by
  intro S C hscope s
  letI : Finite Agt := hscope.2.1
  have h := finite_neg_globally_nextFragment_correct C (normalize (.neg (.ag A f)) false)
    (finiteAutomaton (normalize (.neg (.ag A f)) false)).q0 s A (normalize f false)
    (finite_initial_label _) (normalize_nextOnly f false hf)
  exact h.trans (normalize_correct C (.neg (.ag A f)) false s)

/-- Actual acceptance complementation for G with verified Boolean/next operands.
This statement is derived from both correctness results, never assumed. -/
theorem finite_globally_acceptance_complement {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (positive negative : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f : Form P Agt)
    (hp : candidateLabel root positive = .globally false A f)
    (hn : candidateLabel root negative = .globally true A f) (hf : NextFragment f) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) negative s ↔
      ¬ AcceptsCGSByRunFrom C (finiteAutomaton root) positive s := by
  rw [finite_neg_globally_nextFragment_correct C root negative s A f hn hf,
    finite_globally_nextFragment_correct C root positive s A f hp hf]
  rfl

#print axioms finite_neg_globally_root_iff
#print axioms finite_neg_globally_complete
#print axioms finite_neg_globally_nextFragment_correct
#print axioms compile_neg_globally_nextOnly_correct
#print axioms finite_globally_acceptance_complement


-- Soundness of negative until, tested against a winning positive-until strategy.

theorem finite_neg_until_acceptance_step {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until true A f g)
    (ha : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root (negate g)) s ∧
      (AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root (negate f)) s ∨
        acgAtomCoverage C
          (fun x => AcceptsCGSByRunFrom C (finiteAutomaton root) x.1 x.2) s
          (.diamond (stateIndex root (.until true A f g)) (complement A))) := by
  have h := ACGRunOps.acceptance_root_condition C (finiteAutomaton root) i s ha
  have hd : (finiteAutomaton root).delta i (C.labeling s) =
      .and (.var (.silent (stateIndex root (negate g))))
        (.or (.var (.silent (stateIndex root (negate f))))
          (.var (.diamond (stateIndex root (.until true A f g)) (complement A)))) := by
    simp [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom]
  simpa only [hd, evalPosBool, acgAtomCoverage] using h

/-- Soundness needs only soundness of the two normalized negated operands.
Progress comes from the opposing positive-U strategy, not from a negative-U branch. -/
theorem finite_neg_until_sound {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until true A f g)
    (ihf : ∀ j t, candidateLabel root j = negate f →
      AcceptsCGSByRunFrom C (finiteAutomaton root) j t → Holds C t (negate f))
    (ihg : ∀ j t, candidateLabel root j = negate g →
      AcceptsCGSByRunFrom C (finiteAutomaton root) j t → Holds C t (negate g))
    (ha : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    Holds C s (.until true A f g) := by
  have aux : ∀ x : UntilPosition C A f g, Acc (UntilContinuation C A f g) x →
      ∀ j : CandidateIndex root, candidateLabel root j = .until true A f g →
        ¬ AcceptsCGSByRunFrom C (finiteAutomaton root) j x.state := by
    intro x hx
    induction hx with
    | intro x hchildren ih =>
      intro j hj haccepted
      have ht := delta_targets_closed root (candidateLabel root j)
        (candidateLabel_mem root j) (C.labeling x.state)
      rw [hj] at ht
      change (negate g ∈ closureCandidates root) ∧
        ((negate f ∈ closureCandidates root) ∧ (.until true A f g ∈ closureCandidates root)) at ht
      have hgl := stateIndex_label root (negate g) ht.1
      have hfl := stateIndex_label root (negate f) ht.2.1
      have hul := stateIndex_label root (.until true A f g) ht.2.2
      obtain ⟨hng, haltOrContinue⟩ :=
        finite_neg_until_acceptance_step C root j x.state A f g hj haccepted
      have hnotg : ¬ Holds C x.state g :=
        (negate_correct C g x.state).mp (ihg _ _ hgl hng)
      rcases until_positions_progress C A f g x with hg | ⟨hf, mu, hmu⟩
      · exact hnotg hg
      · rcases haltOrContinue with hnf | hnext
        · exact ((negate_correct C f x.state).mp (ihf _ _ hfl hnf)) hf
        · have hc : ∃ counter : CounterMove C A x.state,
              ∀ t, counterMoveOutcome C A x.state counter t →
                AcceptsCGSByRunFrom C (finiteAutomaton root)
                  (stateIndex root (.until true A f g)) t := by
            rw [acg_diamond_coverage_iff_counterMove, complement_twice] at hnext
            exact hnext
          obtain ⟨counter, hcounter⟩ := hc
          have hresponse := hcounter (counter.val mu) ⟨mu, rfl⟩
          obtain ⟨y, hy, heq⟩ := hmu (counter.val mu) (counter.property mu)
          apply ih y hy (stateIndex root (.until true A f g)) hul
          simpa only [heq] using hresponse
  change ¬ Holds C s (.until false A f g)
  intro hpositive
  obtain ⟨F, hF⟩ := hpositive
  let x : UntilPosition C A f g := ⟨s, F, hF⟩
  exact aux x (until_position_accessible C A f g x) i hi ha

theorem finite_neg_until_nextFragment_sound {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until true A f g)
    (hf : NextFragment f) (hg : NextFragment g)
    (ha : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    Holds C s (.until true A f g) := by
  apply finite_neg_until_sound C root i s A f g hi ?_ ?_ ha
  · intro j t hj hacc
    have hnf := (nextFragment_negate f).mpr hf
    have h := (finite_nextFragment_correct C root j t (by rw [hj]; exact hnf)).mp hacc
    simpa only [hj] using h
  · intro j t hj hacc
    have hng := (nextFragment_negate g).mpr hg
    have h := (finite_nextFragment_correct C root j t (by rw [hj]; exact hng)).mp hacc
    simpa only [hj] using h

theorem compile_neg_until_nextOnly_sound {P Agt S : Type} (C : CGS P Agt S)
    (hscope : C.InThesisScope) (s : S) (A : Agt → Prop) (f g : ATLForm P Agt)
    (hf : NextOnly f) (hg : NextOnly g)
    (ha : AcceptsCGSByRunFrom C (compile (.neg (.au A f g))).automaton
      (compile (.neg (.au A f g))).automaton.q0 s) :
    models C s (.neg (.au A f g)) := by
  letI : Finite Agt := hscope.2.1
  have h := finite_neg_until_nextFragment_sound C (normalize (.neg (.au A f g)) false)
    (finiteAutomaton (normalize (.neg (.au A f g)) false)).q0 s A
    (normalize f false) (normalize g false) (finite_initial_label _)
    (normalize_nextOnly f false hf) (normalize_nextOnly g false hg) ha
  exact (normalize_correct C (.neg (.au A f g)) false s).mp h

theorem finite_until_polarities_disjoint {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (positive negative : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hp : candidateLabel root positive = .until false A f g)
    (hn : candidateLabel root negative = .until true A f g)
    (hf : NextFragment f) (hg : NextFragment g) :
    ¬ (AcceptsCGSByRunFrom C (finiteAutomaton root) positive s ∧
      AcceptsCGSByRunFrom C (finiteAutomaton root) negative s) := by
  rintro ⟨ha, hb⟩
  exact (finite_neg_until_nextFragment_sound C root negative s A f g hn hf hg hb)
    (finite_until_nextFragment_sound C root positive s A f g hp hf hg ha)

#print axioms finite_neg_until_acceptance_step
#print axioms finite_neg_until_sound
#print axioms finite_neg_until_nextFragment_sound
#print axioms compile_neg_until_nextOnly_sound
#print axioms finite_until_polarities_disjoint


-- Persistent unfolding with exits to already accepting executions.
namespace PersistentExit

structure Plan (X L : Type) where
  label : X → L
  side : X → RunTree L
  arity : X → Nat
  next : (x : X) → Fin (arity x) → X
  stop : X → Prop
  terminal : X → RunTree L
  terminal_root : ∀ x, (terminal x).label [] = label x

open Classical in
noncomputable def nodes {X L : Type} (p : Plan X L) : X → List Nat → Prop
  | x, [] => if p.stop x then (p.terminal x).nodes [] else True
  | x, 0 :: xs => if p.stop x then (p.terminal x).nodes (0 :: xs) else (p.side x).nodes xs
  | x, (k + 1) :: xs => if p.stop x then (p.terminal x).nodes ((k + 1) :: xs)
      else if hk : k < p.arity x then nodes p (p.next x ⟨k, hk⟩) xs else False

open Classical in
noncomputable def label {X L : Type} (p : Plan X L) : X → List Nat → L
  | x, [] => if p.stop x then (p.terminal x).label [] else p.label x
  | x, 0 :: xs => if p.stop x then (p.terminal x).label (0 :: xs) else (p.side x).label xs
  | x, (k + 1) :: xs => if p.stop x then (p.terminal x).label ((k + 1) :: xs)
      else if hk : k < p.arity x then label p (p.next x ⟨k, hk⟩) xs else p.label x

theorem nodes_stop {X L : Type} (p : Plan X L) (x : X) (hs : p.stop x) (xs : List Nat) :
    nodes p x xs = (p.terminal x).nodes xs := by
  cases xs with
  | nil => simp only [nodes, if_pos hs]
  | cons k xs => cases k <;> simp only [nodes, if_pos hs]

theorem label_stop {X L : Type} (p : Plan X L) (x : X) (hs : p.stop x) (xs : List Nat) :
    label p x xs = (p.terminal x).label xs := by
  cases xs with
  | nil => simp only [label, if_pos hs]
  | cons k xs => cases k <;> simp only [label, if_pos hs]

theorem nodes_root {X L : Type} (p : Plan X L) (x : X) : nodes p x [] := by
  classical
  by_cases hs : p.stop x
  · rw [nodes_stop p x hs]; exact (p.terminal x).root
  · simp only [nodes, if_neg hs]

theorem label_root {X L : Type} (p : Plan X L) (x : X) : label p x [] = p.label x := by
  classical
  by_cases hs : p.stop x
  · rw [label_stop p x hs]; exact p.terminal_root x
  · simp only [label, if_neg hs]

theorem nodes_singleton {X L : Type} (p : Plan X L) (x : X) (hs : ¬ p.stop x) (k : Nat) :
    nodes p x [k] ↔ k ≤ p.arity x := by
  cases k with
  | zero => simp only [nodes, if_neg hs]; simp [(p.side x).root]
  | succ k =>
    simp only [nodes, if_neg hs]
    by_cases hk : k < p.arity x
    · simp only [dif_pos hk]
      constructor
      · intro _; omega
      · intro _
        split
        · exact (p.terminal _).root
        · trivial
    · simp only [dif_neg hk, false_iff]; omega

theorem nodes_parent {X L : Type} (p : Plan X L) (x : X)
    (xs : List Nat) (j : Nat) (h : nodes p x (xs ++ [j])) : nodes p x xs := by
  classical
  induction xs generalizing x with
  | nil => exact nodes_root p x
  | cons k xs ih =>
    by_cases hs : p.stop x
    · rw [nodes_stop p x hs] at h ⊢
      exact (p.terminal x).parent_closed (k :: xs) j h
    · cases k with
      | zero =>
        simpa only [nodes, if_neg hs] using
          (p.side x).parent_closed xs j (by simpa only [List.cons_append, nodes, if_neg hs] using h)
      | succ k =>
        by_cases hk : k < p.arity x
        · simp only [List.cons_append, nodes, if_neg hs, dif_pos hk] at h ⊢
          exact ih _ h
        · simp only [List.cons_append, nodes, if_neg hs, dif_neg hk] at h

theorem nodes_sibling {X L : Type} (p : Plan X L) (x : X)
    (xs : List Nat) (i j : Nat) (hji : j < i)
    (h : nodes p x (xs ++ [i])) : nodes p x (xs ++ [j]) := by
  classical
  induction xs generalizing x with
  | nil =>
    by_cases hs : p.stop x
    · rw [nodes_stop p x hs] at h ⊢
      exact (p.terminal x).sibling_closed [] i j hji h
    · apply (nodes_singleton p x hs j).mpr
      have hi := (nodes_singleton p x hs i).mp h
      omega
  | cons k xs ih =>
    by_cases hs : p.stop x
    · rw [nodes_stop p x hs] at h ⊢
      exact (p.terminal x).sibling_closed (k :: xs) i j hji h
    · cases k with
      | zero =>
        simpa only [List.cons_append, nodes, if_neg hs] using
          (p.side x).sibling_closed xs i j hji
            (by simpa only [List.cons_append, nodes, if_neg hs] using h)
      | succ k =>
        by_cases hk : k < p.arity x
        · simp only [List.cons_append, nodes, if_neg hs, dif_pos hk] at h ⊢
          exact ih _ h
        · simp only [List.cons_append, nodes, if_neg hs, dif_neg hk] at h

noncomputable def tree {X L : Type} (p : Plan X L) (x : X) : RunTree L where
  nodes := nodes p x
  root := nodes_root p x
  parent_closed := nodes_parent p x
  sibling_closed := nodes_sibling p x
  label := label p x

theorem runTree_eq {L : Type} (r t : RunTree L)
    (hn : r.nodes = t.nodes) (hl : r.label = t.label) : r = t := by
  cases r
  cases t
  cases hn
  cases hl
  rfl

theorem tree_stop {X L : Type} (p : Plan X L) (x : X) (hs : p.stop x) :
    tree p x = p.terminal x :=
  runTree_eq _ _ (funext (nodes_stop p x hs)) (funext (label_stop p x hs))

theorem root_children {X L : Type} (p : Plan X L) (x : X) (hs : ¬ p.stop x) :
    runChildLabels (tree p x) [] =
      fun z => (p.side x).label [] = z ∨
        ∃ k : Fin (p.arity x), p.label (p.next x k) = z := by
  funext z
  apply propext
  constructor
  · rintro ⟨k, hk, hl⟩
    cases k with
    | zero => exact Or.inl (by simpa only [List.nil_append, tree, label, if_neg hs] using hl)
    | succ k =>
      have hlt : k < p.arity x := by
        have hle := (nodes_singleton p x hs (k + 1)).mp hk
        omega
      refine Or.inr ⟨⟨k, hlt⟩, ?_⟩
      simpa only [List.nil_append, tree, label, if_neg hs, dif_pos hlt, p.terminal_root, ite_self] using hl
  · rintro (hl | ⟨k, hl⟩)
    · refine ⟨0, ?_, ?_⟩
      · simpa only [List.nil_append, tree, nodes, if_neg hs] using (p.side x).root
      · simpa only [List.nil_append, tree, label, if_neg hs] using hl
    · refine ⟨k.val + 1, (nodes_singleton p x hs _).mpr (by have := k.isLt; omega), ?_⟩
      simpa only [List.nil_append, tree, label, if_neg hs, dif_pos k.isLt, p.terminal_root, ite_self] using hl

theorem zero_child_labels {X L : Type} (p : Plan X L) (x : X) (hs : ¬ p.stop x)
    (xs : List Nat) :
    runChildLabels (tree p x) (0 :: xs) = runChildLabels (p.side x) xs := by
  funext z
  simp only [runChildLabels, List.cons_append, tree, nodes, label, if_neg hs]

theorem succ_child_labels {X L : Type} (p : Plan X L) (x : X) (hs : ¬ p.stop x)
    (k : Fin (p.arity x)) (xs : List Nat) :
    runChildLabels (tree p x) ((k.val + 1) :: xs) =
      runChildLabels (tree p (p.next x k)) xs := by
  funext z
  simp only [runChildLabels, List.cons_append, tree, nodes, label, if_neg hs, dif_pos k.isLt]

theorem buchi {X L : Type} (p : Plan X L) (F : L → Prop)
    (hlabel : ∀ x, ¬ p.stop x → F (p.label x))
    (hside : ∀ x, ACGRunOps.Buchi F (p.side x))
    (hterminal : ∀ x, p.stop x → ACGRunOps.Buchi F (p.terminal x)) (x : X) :
    ACGRunOps.Buchi F (tree p x) := by
  classical
  have aux : ∀ n x branch, RunBranch (tree p x) branch →
      ∃ m, n ≤ m ∧ F ((tree p x).label (branch m)) := by
    intro n
    induction n with
    | zero =>
      intro x branch hb
      by_cases hs : p.stop x
      · rw [tree_stop p x hs] at hb ⊢
        exact hterminal x hs branch hb 0
      · exact ⟨0, Nat.zero_le _, by rw [hb.1]; change F (label p x []); rw [label_root]; exact hlabel x hs⟩
    | succ n ih =>
      intro x branch hb
      by_cases hs : p.stop x
      · rw [tree_stop p x hs] at hb ⊢
        exact hterminal x hs branch hb (n + 1)
      · obtain ⟨k, hk, ht, heq⟩ := ACGRunOps.branch_tail (tree p x) branch hb
        cases k with
        | zero =>
          have hsb : RunBranch (p.side x) (fun j => (branch (j + 1)).tail) := by
            refine ⟨ht.1, ?_, ht.2.2⟩
            intro j
            have hj := ht.2.1 j
            simpa only [ACGRunOps.child, tree, nodes, if_neg hs] using hj
          obtain ⟨m, hm, hF⟩ := hside x _ hsb n
          refine ⟨m + 1, by omega, ?_⟩
          rw [heq m]
          simpa only [tree, label, if_neg hs] using hF
        | succ k =>
          have hlt : k < p.arity x := by
            have hle := (nodes_singleton p x hs (k + 1)).mp hk
            omega
          let idx : Fin (p.arity x) := ⟨k, hlt⟩
          have hsb : RunBranch (tree p (p.next x idx))
              (fun j => (branch (j + 1)).tail) := by
            refine ⟨ht.1, ?_, ht.2.2⟩
            intro j
            have hj := ht.2.1 j
            change nodes p (p.next x ⟨k, hlt⟩) (branch (j + 1)).tail
            simpa only [ACGRunOps.child, tree, nodes, if_neg hs, dif_pos hlt] using hj
          obtain ⟨m, hm, hF⟩ := ih (p.next x idx) _ hsb
          refine ⟨m + 1, by omega, ?_⟩
          rw [heq m]
          simpa only [tree, label, if_neg hs, dif_pos hlt] using hF

  intro branch hb n
  exact aux n x branch hb

theorem valid {P Agt S Q X : Type} (C : CGS P Agt S)
    (aut : ACG (P → Prop) Agt Q) (p : Plan X (Q × S))
    (hside : ∀ x, validACGRunFrom C aut ((p.side x).label []).1
      ((p.side x).label []).2 (p.side x))
    (hterminal : ∀ x, p.stop x →
      validACGRunFrom C aut (p.label x).1 (p.label x).2 (p.terminal x))
    (hroot : ∀ x, ¬ p.stop x → evalPosBool
      (acgAtomCoverage C
        (fun z => (p.side x).label [] = z ∨
          ∃ k : Fin (p.arity x), p.label (p.next x k) = z) (p.label x).2)
      (aut.delta (p.label x).1 (C.labeling (p.label x).2))) (x : X) :
    validACGRunFrom C aut (p.label x).1 (p.label x).2 (tree p x) := by
  classical
  refine ⟨label_root p x, ?_⟩
  intro xs hx
  induction xs generalizing x with
  | nil =>
    by_cases hs : p.stop x
    · rw [tree_stop p x hs] at hx ⊢
      exact (hterminal x hs).2 [] hx
    · refine ⟨acgAtomCoverage C (runChildLabels (tree p x) []) (p.label x).2, ?_, ?_⟩
      · change evalPosBool _
          (aut.delta (label p x []).1 (C.labeling (label p x []).2))
        rw [label_root, root_children p x hs]
        exact hroot x hs
      · intro a ha
        change acgAtomCoverage C _ (label p x []).2 a
        rw [label_root]
        exact ha
  | cons k xs ih =>
    by_cases hs : p.stop x
    · rw [tree_stop p x hs] at hx ⊢
      exact (hterminal x hs).2 (k :: xs) hx
    · cases k with
      | zero =>
        have hxs : (p.side x).nodes xs := by simpa only [tree, nodes, if_neg hs] using hx
        obtain ⟨H, hH, hc⟩ := (hside x).2 xs hxs
        refine ⟨H, ?_, ?_⟩
        · simpa only [tree, label, if_neg hs] using hH
        · intro a ha
          rw [zero_child_labels p x hs]
          simpa only [tree, label, if_neg hs] using hc a ha
      | succ k =>
        have hlt : k < p.arity x := by
          by_contra hn
          simp only [tree, nodes, if_neg hs, dif_neg hn] at hx
        let idx : Fin (p.arity x) := ⟨k, hlt⟩
        have hxs : (tree p (p.next x idx)).nodes xs := by
          simpa only [tree, nodes, if_neg hs, dif_pos hlt] using hx
        obtain ⟨H, hH, hc⟩ := ih (p.next x idx) hxs
        refine ⟨H, ?_, ?_⟩
        · simpa only [tree, label, if_neg hs, dif_pos hlt] using hH
        · intro a ha
          change acgAtomCoverage C (runChildLabels (tree p x) ((idx.val + 1) :: xs))
            ((tree p x).label ((idx.val + 1) :: xs)).2 a
          rw [succ_child_labels p x hs]
          simpa only [tree, label, if_neg hs, dif_pos idx.isLt] using hc a ha

#print axioms nodes_parent
#print axioms nodes_sibling
#print axioms tree_stop
#print axioms buchi
#print axioms valid

end PersistentExit


/-- Both negated operands can discharge negative U immediately. -/
theorem finite_neg_until_halt {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until true A f g)
    (hf : AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root (negate f)) s)
    (hg : AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root (negate g)) s) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s := by
  classical
  apply ACGRunOps.accepts_finite_family C (finiteAutomaton root) i s 2
    (fun k => if k.val = 0 then (stateIndex root (negate g), s)
      else (stateIndex root (negate f), s))
  · intro k
    by_cases hk : k.val = 0
    · simpa only [if_pos hk] using hg
    · simpa only [if_neg hk] using hf
  · have hd : (finiteAutomaton root).delta i (C.labeling s) =
        .and (.var (.silent (stateIndex root (negate g))))
          (.or (.var (.silent (stateIndex root (negate f))))
            (.var (.diamond (stateIndex root (.until true A f g)) (complement A)))) := by
      simp [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom]
    rw [hd]
    exact ⟨⟨0, rfl⟩, Or.inl ⟨1, rfl⟩⟩

/-- Negative-U completeness permits both permanent continuation and accepted exits. -/
theorem finite_neg_until_complete {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until true A f g)
    (ihf : ∀ j t, candidateLabel root j = negate f →
      Holds C t (negate f) → AcceptsCGSByRunFrom C (finiteAutomaton root) j t)
    (ihg : ∀ j t, candidateLabel root j = negate g →
      Holds C t (negate g) → AcceptsCGSByRunFrom C (finiteAutomaton root) j t)
    (h : Holds C s (.until true A f g)) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s := by
  classical
  have ht := delta_targets_closed root (candidateLabel root i)
    (candidateLabel_mem root i) (C.labeling s)
  rw [hi] at ht
  change (negate g ∈ closureCandidates root) ∧
    ((negate f ∈ closureCandidates root) ∧ (.until true A f g ∈ closureCandidates root)) at ht
  have hgl := stateIndex_label root (negate g) ht.1
  have hfl := stateIndex_label root (negate f) ht.2.1
  have hul := stateIndex_label root (.until true A f g) ht.2.2
  let X := {z : CandidateIndex root × S //
    candidateLabel root z.1 = .until true A f g ∧ Holds C z.2 (.until true A f g)}
  let start : X := ⟨(i, s), hi, h⟩
  let stop : X → Prop := fun x => Holds C x.val.2 (negate f)
  have hlocal (x : X) : LocalStep C x.val.2 (.until true A f g) :=
    (local_until_negative C x.val.2 A f g).mpr x.property.2
  have hng (x : X) : Holds C x.val.2 (negate g) := (hlocal x).1
  have hcontinue (x : X) (hs : ¬ stop x) :
      ∀ received : CoalitionMove C (complement (complement A)) x.val.2,
        ∃ response : CoalitionMove C (complement A) x.val.2,
          Holds C (C.tau x.val.2 (combineMoves C (complement A) x.val.2 response received))
            (.until true A f g) := by
    rcases (hlocal x).2 with hf | hc
    · exact False.elim (hs hf)
    · exact hc
  have operand (x : X) :
      AcceptsCGSByRunFrom C (finiteAutomaton root) (stateIndex root (negate g)) x.val.2 :=
    ihg _ _ hgl (hng x)
  let side : X → ACGRun (CandidateIndex root) S := fun x => Classical.choose (operand x)
  have hside (x : X) :
      validACGRunFrom C (finiteAutomaton root) (stateIndex root (negate g)) x.val.2 (side x) ∧
      acceptingACGRun (finiteAutomaton root) (side x) := Classical.choose_spec (operand x)
  have hsideLabel (x : X) : (side x).label [] = (stateIndex root (negate g), x.val.2) :=
    (hside x).1.1
  have halt (x : X) (hs : stop x) :
      AcceptsCGSByRunFrom C (finiteAutomaton root) x.val.1 x.val.2 :=
    finite_neg_until_halt C root x.val.1 x.val.2 A f g x.property.1
      (ihf _ _ hfl hs) (operand x)
  let terminal (x : X) : ACGRun (CandidateIndex root) S :=
    if hs : stop x then Classical.choose (halt x hs) else singletonRun x.val
  have hterminalLabel (x : X) : (terminal x).label [] = x.val := by
    by_cases hs : stop x
    · simp only [terminal, dif_pos hs]
      exact (Classical.choose_spec (halt x hs)).1.1
    · simp only [terminal, dif_neg hs, singletonRun]
  let response (x : X) (received : CoalitionMove C (complement (complement A)) x.val.2) :
      CoalitionMove C (complement A) x.val.2 :=
    if hs : stop x then defaultCoalitionMove C (complement A) x.val.2
      else Classical.choose (hcontinue x hs received)
  have hresponse (x : X) (hs : ¬ stop x)
      (received : CoalitionMove C (complement (complement A)) x.val.2) :
      Holds C (C.tau x.val.2 (combineMoves C (complement A) x.val.2 (response x received) received))
        (.until true A f g) := by
    simp only [response, dif_neg hs]
    exact Classical.choose_spec (hcontinue x hs received)
  have enumeration (x : X) :
      ∃ n, Nonempty (CoalitionMove C (complement (complement A)) x.val.2 ≃ Fin n) := by
    letI : Finite (CoalitionMove C (complement (complement A)) x.val.2) :=
      finite_coalition_moves C _ x.val.2
    exact Finite.exists_equiv_fin _
  choose arity he using enumeration
  let e (x : X) : CoalitionMove C (complement (complement A)) x.val.2 ≃ Fin (arity x) :=
    Classical.choice (he x)
  let next (x : X) (k : Fin (arity x)) : X :=
    if hs : stop x then x else
      ⟨(stateIndex root (.until true A f g),
        C.tau x.val.2 (combineMoves C (complement A) x.val.2
          (response x ((e x).symm k)) ((e x).symm k))),
        hul, hresponse x hs ((e x).symm k)⟩
  let p : PersistentExit.Plan X (CandidateIndex root × S) :=
    ⟨fun x => x.val, side, arity, next, stop, terminal, hterminalLabel⟩
  have hvside : ∀ x, validACGRunFrom C (finiteAutomaton root)
      ((p.side x).label []).1 ((p.side x).label []).2 (p.side x) := by
    intro x
    change validACGRunFrom C (finiteAutomaton root)
      ((side x).label []).1 ((side x).label []).2 (side x)
    rw [hsideLabel]
    exact (hside x).1
  have hvterminal : ∀ x, p.stop x →
      validACGRunFrom C (finiteAutomaton root) (p.label x).1 (p.label x).2 (p.terminal x) := by
    intro x hs
    change stop x at hs
    change validACGRunFrom C (finiteAutomaton root) x.val.1 x.val.2 (terminal x)
    simp only [terminal, dif_pos hs]
    exact (Classical.choose_spec (halt x hs)).1
  have hvroot : ∀ x, ¬ p.stop x → evalPosBool
      (acgAtomCoverage C
        (fun z => (p.side x).label [] = z ∨
          ∃ k : Fin (p.arity x), p.label (p.next x k) = z) (p.label x).2)
      ((finiteAutomaton root).delta (p.label x).1 (C.labeling (p.label x).2)) := by
    intro x hs
    change ¬ stop x at hs
    have hd : (finiteAutomaton root).delta x.val.1 (C.labeling x.val.2) =
        .and (.var (.silent (stateIndex root (negate g))))
          (.or (.var (.silent (stateIndex root (negate f))))
            (.var (.diamond (stateIndex root (.until true A f g)) (complement A)))) := by
      simp [finiteAutomaton, x.property.1, deltaSpec, mapPosBool, mapAtom]
    change evalPosBool _ ((finiteAutomaton root).delta x.val.1 (C.labeling x.val.2))
    rw [hd]
    refine ⟨Or.inl (hsideLabel x), Or.inr ?_⟩
    intro received
    refine ⟨response x received, Or.inr ⟨e x received, ?_⟩⟩
    change (next x (e x received)).val = _
    simp only [next, dif_neg hs, Equiv.symm_apply_apply]
    rfl
  have hB : ∀ x, ¬ p.stop x → (finiteAutomaton root).B (p.label x).1 := by
    intro x _
    change buchiSpec (candidateLabel root x.val.1)
    rw [x.property.1]
    trivial
  have haTerminal : ∀ x, p.stop x → acceptingACGRun (finiteAutomaton root) (p.terminal x) := by
    intro x hs
    change stop x at hs
    change acceptingACGRun (finiteAutomaton root) (terminal x)
    simp only [terminal, dif_pos hs]
    exact (Classical.choose_spec (halt x hs)).2
  refine ⟨PersistentExit.tree p start,
    PersistentExit.valid C (finiteAutomaton root) p hvside hvterminal hvroot start, ?_⟩
  exact PersistentExit.buchi p (fun z => (finiteAutomaton root).B z.1)
    hB (fun x => (hside x).2) haTerminal start

theorem finite_neg_until_nextFragment_correct {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (A : Agt → Prop) (f g : Form P Agt)
    (hi : candidateLabel root i = .until true A f g)
    (hf : NextFragment f) (hg : NextFragment g) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔ Holds C s (.until true A f g) := by
  constructor
  · exact finite_neg_until_nextFragment_sound C root i s A f g hi hf hg
  · intro h
    apply finite_neg_until_complete C root i s A f g hi ?_ ?_ h
    · intro j t hj ht
      have hnf := (nextFragment_negate f).mpr hf
      apply (finite_nextFragment_correct C root j t (by rw [hj]; exact hnf)).mpr
      simpa only [hj] using ht
    · intro j t hj ht
      have hng := (nextFragment_negate g).mpr hg
      apply (finite_nextFragment_correct C root j t (by rw [hj]; exact hng)).mpr
      simpa only [hj] using ht

theorem compile_neg_until_nextOnly_correct {P Agt : Type}
    (A : Agt → Prop) (f g : ATLForm P Agt) (hf : NextOnly f) (hg : NextOnly g) :
    Correct (.neg (.au A f g)) (compile (.neg (.au A f g))) := by
  intro S C hscope s
  letI : Finite Agt := hscope.2.1
  have h := finite_neg_until_nextFragment_correct C (normalize (.neg (.au A f g)) false)
    (finiteAutomaton (normalize (.neg (.au A f g)) false)).q0 s A
    (normalize f false) (normalize g false) (finite_initial_label _)
    (normalize_nextOnly f false hf) (normalize_nextOnly g false hg)
  exact h.trans (normalize_correct C (.neg (.au A f g)) false s)

#print axioms finite_neg_until_halt
#print axioms finite_neg_until_complete
#print axioms finite_neg_until_nextFragment_correct
#print axioms compile_neg_until_nextOnly_correct


/-- Only the outer constructor is restricted; operands may contain arbitrary temporal nesting. -/
def NonTemporalRoot {P Agt : Type} : Form P Agt → Prop
  | .globally _ _ _ | .until _ _ _ _ => False
  | _ => True

theorem nonTemporalRoot_targets_decrease {P Agt : Type}
    (f : Form P Agt) (sigma : P → Prop) (hf : NonTemporalRoot f) :
    AllTargets (fun g => nodeCount g < nodeCount f) (deltaSpec f sigma) := by
  classical
  cases f with
  | truth b => cases b <;> trivial
  | lit b p => simp only [deltaSpec]; split <;> trivial
  | conj f g =>
    change nodeCount f < 1 + nodeCount f + nodeCount g ∧
      nodeCount g < 1 + nodeCount f + nodeCount g
    constructor <;> omega
  | disj f g =>
    change nodeCount f < 1 + nodeCount f + nodeCount g ∧
      nodeCount g < 1 + nodeCount f + nodeCount g
    constructor <;> omega
  | next b A f =>
    cases b <;> simp [deltaSpec, AllTargets, atomTarget, nodeCount, negate_nodeCount]
  | globally b A f => exact False.elim hf
  | «until» b A f g => exact False.elim hf

theorem finite_nonTemporalRoot_iff {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (hf : NonTemporalRoot (candidateLabel root i)) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      evalPosBool
        (acgAtomCoverage C (fun x => AcceptsCGSByRunFrom C (finiteAutomaton root) x.1 x.2) s)
        ((finiteAutomaton root).delta i (C.labeling s)) := by
  classical
  cases hi : candidateLabel root i with
  | truth b =>
      have h := finite_truth_acceptance C root i s b hi
      cases b <;> simpa [finiteAutomaton, hi, deltaSpec, mapPosBool, evalPosBool] using h
  | lit b p =>
      have h := finite_lit_acceptance C root i s b p hi
      by_cases hp : signedTruth b (C.labeling s p) <;>
        simpa [finiteAutomaton, hi, deltaSpec, hp, mapPosBool, evalPosBool] using h
  | conj f g =>
      simpa [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom,
        evalPosBool, acgAtomCoverage] using finite_conj_acceptance C root i s f g hi
  | disj f g =>
      simpa [finiteAutomaton, hi, deltaSpec, mapPosBool, mapAtom,
        evalPosBool, acgAtomCoverage] using finite_disj_acceptance C root i s f g hi
  | next b A f => exact finite_next_root_iff C root i s b A f hi
  | globally b A f => simp [hi, NonTemporalRoot] at hf
  | «until» b A f g => simp [hi, NonTemporalRoot] at hf


theorem finite_nonTemporal_correct_of_smaller {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (hf : NonTemporalRoot (candidateLabel root i))
    (ih : ∀ j t, nodeCount (candidateLabel root j) < nodeCount (candidateLabel root i) →
      (AcceptsCGSByRunFrom C (finiteAutomaton root) j t ↔
        Holds C t (candidateLabel root j))) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      Holds C s (candidateLabel root i) := by
  have hd := nonTemporalRoot_targets_decrease (candidateLabel root i) (C.labeling s) hf
  have hm := allTargets_map
    (fun g => nodeCount g < nodeCount (candidateLabel root i))
    (candidateLabel root) ((finiteAutomaton root).delta i (C.labeling s))
  rw [finite_delta_labels] at hm
  have ht := hm.mp hd
  have htargets : AllTargets (fun k => ∀ u,
      AcceptsCGSByRunFrom C (finiteAutomaton root) k u ↔
        Holds C u (candidateLabel root k))
      ((finiteAutomaton root).delta i (C.labeling s)) :=
    allTargets_mono (fun k hk u => ih k u hk) _ ht
  exact (finite_nonTemporalRoot_iff C root i s hf).trans
    ((eval_coverage_congr_targets C _ _ s _ htargets).trans
      (finite_local_step_correct C root i s))

/-- Soundness and completeness at every candidate index, with arbitrary temporal nesting. -/
theorem finite_correct {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (i : CandidateIndex root) (s : S) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) i s ↔
      Holds C s (candidateLabel root i) := by
  have aux : ∀ n : Nat, ∀ (j : CandidateIndex root) (t : S),
      nodeCount (candidateLabel root j) = n →
      (AcceptsCGSByRunFrom C (finiteAutomaton root) j t ↔
        Holds C t (candidateLabel root j)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j t hn
      have smaller (f : Form P Agt) (hlt : nodeCount f < n)
          (k : CandidateIndex root) (u : S) (hk : candidateLabel root k = f) :
          AcceptsCGSByRunFrom C (finiteAutomaton root) k u ↔ Holds C u f := by
        have h := ih (nodeCount (candidateLabel root k)) (by rw [hk]; exact hlt) k u rfl
        simpa only [hk] using h
      by_cases hr : NonTemporalRoot (candidateLabel root j)
      · apply finite_nonTemporal_correct_of_smaller C root j t hr
        intro k u hk
        exact ih (nodeCount (candidateLabel root k)) (by simpa only [hn] using hk) k u rfl
      · cases hj : candidateLabel root j with
        | truth b => exact False.elim (hr (by simp [hj, NonTemporalRoot]))
        | lit b p => exact False.elim (hr (by simp [hj, NonTemporalRoot]))
        | conj f g => exact False.elim (hr (by simp [hj, NonTemporalRoot]))
        | disj f g => exact False.elim (hr (by simp [hj, NonTemporalRoot]))
        | next b A f => exact False.elim (hr (by simp [hj, NonTemporalRoot]))
        | globally b A f =>
          have hnf : nodeCount f < n := by rw [hj] at hn; simp only [nodeCount] at hn; omega
          cases b with
          | false =>
            have hf := smaller f hnf
            exact ⟨finite_globally_sound C root j t A f hj
              (fun k u hk => (hf k u hk).mp),
              finite_globally_complete C root j t A f hj
              (fun k u hk => (hf k u hk).mpr)⟩
          | true =>
            have hf := smaller (negate f) (by simpa only [negate_nodeCount] using hnf)
            exact ⟨finite_neg_globally_sound C root j t A f hj
              (fun k u hk => (hf k u hk).mp),
              finite_neg_globally_complete C root j t A f hj
              (fun k u hk => (hf k u hk).mpr)⟩
        | «until» b A f g =>
          have hnf : nodeCount f < n := by rw [hj] at hn; simp only [nodeCount] at hn; omega
          have hng : nodeCount g < n := by rw [hj] at hn; simp only [nodeCount] at hn; omega
          cases b with
          | false =>
            have hf := smaller f hnf
            have hg := smaller g hng
            exact ⟨finite_until_sound C root j t A f g hj
              (fun k u hk => (hf k u hk).mp) (fun k u hk => (hg k u hk).mp),
              finite_until_complete C root j t A f g hj
              (fun k u hk => (hf k u hk).mpr) (fun k u hk => (hg k u hk).mpr)⟩
          | true =>
            have hf := smaller (negate f) (by simpa only [negate_nodeCount] using hnf)
            have hg := smaller (negate g) (by simpa only [negate_nodeCount] using hng)
            exact ⟨finite_neg_until_sound C root j t A f g hj
              (fun k u hk => (hf k u hk).mp) (fun k u hk => (hg k u hk).mp),
              finite_neg_until_complete C root j t A f g hj
              (fun k u hk => (hf k u hk).mpr) (fun k u hk => (hg k u hk).mpr)⟩
  exact aux (nodeCount (candidateLabel root i)) i s rfl

/-- The semantic compilation contract for every ATL formula in the stated CGS scope.
Acceptance is by valid accepting runs; no runtime bound or game-equivalence is asserted here. -/
theorem compile_correct {P Agt : Type} (f : ATLForm P Agt) :
    Correct f (compile f) := by
  intro S C hscope s
  letI : Finite Agt := hscope.2.1
  change AcceptsCGSByRunFrom C (finiteAutomaton (normalize f false))
    (finiteAutomaton (normalize f false)).q0 s ↔ models C s f
  have h := finite_correct C (normalize f false)
    (finiteAutomaton (normalize f false)).q0 s
  rw [finite_initial_label] at h
  exact h.trans (by simpa only [signedTruth, Bool.false_eq_true, ↓reduceIte] using
    normalize_correct C f false s)

#print axioms nonTemporalRoot_targets_decrease
#print axioms finite_nonTemporalRoot_iff
#print axioms finite_nonTemporal_correct_of_smaller
#print axioms finite_correct
#print axioms compile_correct


/-- Satisfaction of any ATL formula yields a history-winning acceptance-game strategy.
The full equivalence with historical game acceptance is stated below. -/
theorem compile_history_complete {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) (s : S) (h : models C s f) :
    AcceptsCGSByHistoryFrom C (compile f).automaton (compile f).automaton.q0 s :=
  ACGRunGame.run_implies_history C _ _ _ ((compile_correct f S C hscope s).mpr h)

#print axioms compile_history_complete


/-- Full semantic correctness of ATL compilation for the acceptance game with
historical strategies. This does not assert positional determinacy or runtime. -/
theorem compile_history_correct {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) (s : S) :
    AcceptsCGSByHistoryFrom C (compile f).automaton (compile f).automaton.q0 s ↔
      models C s f := by
  letI : Finite Agt := hscope.2.1
  exact (ACGHistoryRun.history_iff_run C (compile f).automaton
    (compile f).automaton.q0 s).trans (compile_correct f S C hscope s)

#print axioms compile_history_correct


/-- Soundness for the positional acceptance game, at any CGS state.
Completeness for positional strategies is a separate obligation. -/
theorem compile_positional_sound {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) (s : S)
    (h : WinningRegionAcc (acgAcceptanceGame C (compile f).automaton)
      (.statePos (compile f).automaton.q0 s)) : models C s f := by
  letI : Finite Agt := hscope.2.1
  exact (compile_correct f S C hscope s).mp
    (acg_positional_implies_run_from C (compile f).automaton
      (compile f).automaton.q0 s h)

/-- Soundness for the repository's original AcceptsCGS predicate. -/
theorem compile_positional_sound_initial {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope)
    (h : AcceptsCGS C (compile f).automaton) : models C C.s0 f :=
  compile_positional_sound f C hscope C.s0 h

#print axioms compile_positional_sound
#print axioms compile_positional_sound_initial


/-- Full ATL correctness for the original positional acceptance-game notion,
at any starting state. The CGS state space may be infinite. -/
theorem compile_positional_correct {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) (s : S) :
    WinningRegionAcc (acgAcceptanceGame C (compile f).automaton)
      (.statePos (compile f).automaton.q0 s) ↔ models C s f := by
  letI : Finite Agt := hscope.2.1
  exact (acg_history_iff_positional_from C (compile f).automaton
    (compile f).automaton.q0 s).symm.trans (compile_history_correct f C hscope s)

/-- The semantic main theorem uses the repository's original AcceptsCGS
predicate. This theorem does not assert a runtime bound. -/
theorem compile_accepts_iff {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) :
    AcceptsCGS C (compile f).automaton ↔ models C C.s0 f :=
  compile_positional_correct f C hscope C.s0

#print axioms compile_positional_correct
#print axioms compile_accepts_iff



/- Declarative closure from MAIN_REVISADO.tex, def:atl-tree-closure.
This definition does not refer to the candidate enumeration. -/
def ChildrenIn {P Agt : Type} (K : Form P Agt → Prop) : Form P Agt → Prop
  | .truth _ | .lit _ _ => True
  | .conj f g | .disj f g | .until _ _ f g => K f ∧ K g
  | .next _ _ f | .globally _ _ f => K f

structure ClosureRules {P Agt : Type} (K : Form P Agt → Prop) : Prop where
  neg : ∀ f, K f → K (negate f)
  children : ∀ f, K f → ChildrenIn K f
  globally_next : ∀ A f, K (.globally false A f) →
    K (.next false A (.globally false A f)) ∧
    K (.next true A (.globally false A f))
  until_next : ∀ A f g, K (.until false A f g) →
    K (.next false A (.until false A f g)) ∧
    K (.next true A (.until false A f g))

/-- Intersection of all sets containing root and satisfying the closure rules.
Signs are encoded in Form; the positive part of a negative strategic formula
is supplied by closure under normalized negation. -/
def DeclarativeClosure {P Agt : Type} (root q : Form P Agt) : Prop :=
  ∀ K : Form P Agt → Prop, ClosureRules K → K root → K q

theorem children_mono {P Agt : Type} {K L : Form P Agt → Prop}
    (h : ∀ f, K f → L f) (f : Form P Agt) :
    ChildrenIn K f → ChildrenIn L f := by
  cases f <;> simp only [ChildrenIn]
  all_goals first | exact id | exact h _ | exact fun hx => ⟨h _ hx.1, h _ hx.2⟩

theorem children_candidates {P Agt : Type} (f : Form P Agt) :
    ChildrenIn (fun q => q ∈ closureCandidates f) f := by
  cases f <;> simp [ChildrenIn, closureCandidates, self_mem_candidates]

theorem candidates_closed {P Agt : Type} (root : Form P Agt) :
    ClosureRules (fun q => q ∈ closureCandidates root) := by
  constructor
  · intro q hq
    exact candidates_trans root q (negate q) hq (negate_mem_candidates q)
  · intro q hq
    exact children_mono (fun r hr => candidates_trans root q r hq hr) q
      (children_candidates q)
  · intro A f hf
    constructor <;> apply candidates_trans root (.globally false A f) _ hf
    all_goals simp [closureCandidates]
  · intro A f g hf
    constructor <;> apply candidates_trans root (.until false A f g) _ hf
    all_goals simp [closureCandidates]

/-- Minimality: enumeration introduces no formula beyond the stated rules. -/
theorem candidates_subset_of_closed {P Agt : Type} (K : Form P Agt → Prop)
    (hK : ClosureRules K) (root : Form P Agt) (hroot : K root)
    (q : Form P Agt) (hq : q ∈ closureCandidates root) : K q := by
  induction root generalizing q with
  | truth b =>
    simp only [closureCandidates, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hroot
    · exact hK.neg _ hroot
  | lit b p =>
    simp only [closureCandidates, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hroot
    · exact hK.neg _ hroot
  | conj f g ihf ihg =>
    have hc := hK.children _ hroot
    simp only [closureCandidates, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | rfl | hf | hg
    · exact hroot
    · exact hK.neg _ hroot
    · exact ihf hc.1 q hf
    · exact ihg hc.2 q hg
  | disj f g ihf ihg =>
    have hc := hK.children _ hroot
    simp only [closureCandidates, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | rfl | hf | hg
    · exact hroot
    · exact hK.neg _ hroot
    · exact ihf hc.1 q hf
    · exact ihg hc.2 q hg
  | next b A f ih =>
    have hc := hK.children _ hroot
    simp only [closureCandidates, List.mem_cons] at hq
    rcases hq with rfl | rfl | hf
    · exact hroot
    · exact hK.neg _ hroot
    · exact ih hc q hf
  | globally b A f ih =>
    have hc := hK.children _ hroot
    have hp : K (.globally false A f) := by
      cases b with
      | false => exact hroot
      | true => simpa only [negate, Bool.not_true] using hK.neg _ hroot
    have hn := hK.globally_next A f hp
    simp only [closureCandidates, List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | rfl | hf
    · exact hroot
    · exact hK.neg _ hroot
    · exact hn.1
    · exact hn.2
    · exact ih hc q hf
  | «until» b A f g ihf ihg =>
    have hc := hK.children _ hroot
    have hp : K (.until false A f g) := by
      cases b with
      | false => exact hroot
      | true => simpa only [negate, Bool.not_true] using hK.neg _ hroot
    have hn := hK.until_next A f g hp
    simp only [closureCandidates, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | rfl | rfl | rfl | hf | hg
    · exact hroot
    · exact hK.neg _ hroot
    · exact hn.1
    · exact hn.2
    · exact ihf hc.1 q hf
    · exact ihg hc.2 q hg

theorem declarativeClosure_iff_candidates {P Agt : Type} (root q : Form P Agt) :
    DeclarativeClosure root q ↔ q ∈ closureCandidates root := by
  constructor
  · intro h
    exact h _ (candidates_closed root) (self_mem_candidates root)
  · intro h K hK hr
    exact candidates_subset_of_closed K hK root hr q h

/-- The actual state type of the formula-labelled presentation. -/
abbrev FormulaState {P Agt : Type} (root : Form P Agt) :=
  {q : Form P Agt // DeclarativeClosure root q}

def formulaProjection {P Agt : Type} (root : Form P Agt)
    (i : CandidateIndex root) : FormulaState root :=
  ⟨candidateLabel root i,
    (declarativeClosure_iff_candidates root _).mpr (candidateLabel_mem root i)⟩

theorem formulaProjection_surjective {P Agt : Type} (root : Form P Agt) :
    Function.Surjective (formulaProjection root) := by
  intro q
  let i := memberIndex root q.val ((declarativeClosure_iff_candidates root q.val).mp q.property)
  refine ⟨i, ?_⟩
  apply Subtype.ext
  exact memberIndex_label root q.val _

theorem formulaState_finite {P Agt : Type} (root : Form P Agt) :
    Finite (FormulaState root) := by
  apply finite_subtype_of_cover (DeclarativeClosure root) (candidateLabel root)
  intro q hq
  exact ⟨memberIndex root q ((declarativeClosure_iff_candidates root q).mp hq),
    memberIndex_label root q _⟩

#print axioms candidates_closed
#print axioms candidates_subset_of_closed
#print axioms declarativeClosure_iff_candidates
#print axioms formulaProjection_surjective
#print axioms formulaState_finite



theorem declarativeClosure_root {P Agt : Type} (root : Form P Agt) :
    DeclarativeClosure root root :=
  fun _ _ hr => hr

open Classical in
/-- Total target conversion. Its default case is unused on transition targets. -/
noncomputable def formulaTarget {P Agt : Type} (root q : Form P Agt) :
    FormulaState root :=
  if h : DeclarativeClosure root q then ⟨q, h⟩
  else ⟨root, declarativeClosure_root root⟩

/-- The thesis presentation: states are formulas in the declarative closure.
The transitions and Buchi set come directly from the formula rules. -/
noncomputable def formulaAutomaton {P Agt : Type} (root : Form P Agt) :
    ACG (P → Prop) Agt (FormulaState root) where
  q0 := ⟨root, declarativeClosure_root root⟩
  delta q sigma := mapPosBool (mapAtom (formulaTarget root)) (deltaSpec q.val sigma)
  B q := buchiSpec q.val

theorem formulaProjection_stateIndex {P Agt : Type} (root q : Form P Agt)
    (hq : q ∈ closureCandidates root) :
    formulaProjection root (stateIndex root q) = formulaTarget root q := by
  apply Subtype.ext
  change candidateLabel root (stateIndex root q) = (formulaTarget root q).val
  rw [stateIndex_label root q hq]
  simp only [formulaTarget, dif_pos ((declarativeClosure_iff_candidates root q).mpr hq)]

theorem formula_transition_projection {P Agt : Type} (root : Form P Agt)
    (d : PosBool (StrategicAtom (Form P Agt) Agt))
    (hd : AllTargets (fun q => q ∈ closureCandidates root) d) :
    mapPosBool (mapAtom (formulaProjection root))
      (mapPosBool (mapAtom (stateIndex root)) d) =
      mapPosBool (mapAtom (formulaTarget root)) d := by
  induction d with
  | top => rfl
  | bot => rfl
  | var a =>
    cases a <;> simp_all only [AllTargets, atomTarget, mapPosBool, mapAtom,
      formulaProjection_stateIndex]
  | and f g ihf ihg =>
    exact congrArg₂ PosBool.and (ihf hd.1) (ihg hd.2)
  | or f g ihf ihg =>
    exact congrArg₂ PosBool.or (ihf hd.1) (ihg hd.2)

theorem formulaAutomaton_initial {P Agt : Type} (root : Form P Agt) :
    formulaProjection root (finiteAutomaton root).q0 = (formulaAutomaton root).q0 := by
  apply Subtype.ext
  exact finite_initial_label root

theorem formulaAutomaton_transition {P Agt : Type} (root : Form P Agt)
    (i : CandidateIndex root) (sigma : P → Prop) :
    mapPosBool (mapAtom (formulaProjection root))
      ((finiteAutomaton root).delta i sigma) =
      (formulaAutomaton root).delta (formulaProjection root i) sigma :=
  formula_transition_projection root _ (delta_targets_closed root _ (candidateLabel_mem root i) sigma)

theorem formulaAutomaton_buchi {P Agt : Type} (root : Form P Agt)
    (i : CandidateIndex root) :
    (finiteAutomaton root).B i ↔
      (formulaAutomaton root).B (formulaProjection root i) := Iff.rfl

#print axioms formulaProjection_stateIndex
#print axioms formulaAutomaton_initial
#print axioms formulaAutomaton_transition
#print axioms formulaAutomaton_buchi



/- Global transport of runs under a transition-preserving state map. -/
def relabelRun {Q R S : Type} (m : Q → R) (r : ACGRun Q S) : ACGRun R S where
  nodes := r.nodes
  root := r.root
  parent_closed := r.parent_closed
  sibling_closed := r.sibling_closed
  label n := (m (r.label n).1, (r.label n).2)

theorem eval_map_image {X Y : Type} (m : X → Y) (H : X → Prop)
    (d : PosBool X) (hd : evalPosBool H d) :
    evalPosBool (fun y => ∃ x, H x ∧ m x = y) (mapPosBool m d) := by
  induction d with
  | top => trivial
  | bot => exact hd
  | var x => exact ⟨x, hd, rfl⟩
  | and f g ihf ihg => exact ⟨ihf hd.1, ihg hd.2⟩
  | or f g ihf ihg => exact hd.elim (fun h => Or.inl (ihf h)) (fun h => Or.inr (ihg h))

theorem relabelRun_child {Q R S : Type} (m : Q → R) (r : ACGRun Q S)
    (n : List Nat) (q : Q) (s : S) (h : runChildLabels r n (q,s)) :
    runChildLabels (relabelRun m r) n (m q,s) := by
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, hi, ?_⟩
  change (m (r.label (n ++ [i])).1, (r.label (n ++ [i])).2) = _
  rw [he]

theorem relabelRun_coverage {P Agt S Q R : Type} (C : CGS P Agt S)
    (m : Q → R) (r : ACGRun Q S) (n : List Nat) (s : S)
    (a : StrategicAtom Q Agt) (h : acgAtomCoverage C (runChildLabels r n) s a) :
    acgAtomCoverage C (runChildLabels (relabelRun m r) n) s (mapAtom m a) := by
  cases a with
  | silent q => exact relabelRun_child m r n q s h
  | box q A =>
    obtain ⟨mu, hm⟩ := h
    exact ⟨mu, fun nu => relabelRun_child m r n q _ (hm nu)⟩
  | diamond q A =>
    intro nu
    obtain ⟨mu, hm⟩ := h nu
    exact ⟨mu, relabelRun_child m r n q _ hm⟩

theorem relabelRun_valid {P Agt S Q R : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (N : ACG (P → Prop) Agt R) (m : Q → R)
    (hd : ∀ q sigma, mapPosBool (mapAtom m) (M.delta q sigma) = N.delta (m q) sigma)
    (q : Q) (s : S) (r : ACGRun Q S) (hr : validACGRunFrom C M q s r) :
    validACGRunFrom C N (m q) s (relabelRun m r) := by
  constructor
  · change (m (r.label []).1, (r.label []).2) = _
    rw [hr.1]
  · intro n hn
    obtain ⟨H, hH, hc⟩ := hr.2 n hn
    refine ⟨(fun b => ∃ a, H a ∧ mapAtom m a = b), ?_, ?_⟩
    · change evalPosBool _ (N.delta (m (r.label n).1) (C.labeling (r.label n).2))
      rw [← hd]
      exact eval_map_image (mapAtom m) H _ hH
    · rintro b ⟨a, ha, rfl⟩
      exact relabelRun_coverage C m r n _ a (hc a ha)

theorem relabelRun_accepting {P Agt S Q R : Type}
    (M : ACG (P → Prop) Agt Q) (N : ACG (P → Prop) Agt R) (m : Q → R)
    (hB : ∀ q, M.B q → N.B (m q))
    (r : ACGRun Q S) (hr : acceptingACGRun M r) :
    acceptingACGRun N (relabelRun m r) := by
  intro b hb n
  obtain ⟨k, hk, hBk⟩ := hr b hb n
  exact ⟨k, hk, hB _ hBk⟩

theorem accepts_map {P Agt S Q R : Type} (C : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (N : ACG (P → Prop) Agt R) (m : Q → R)
    (hd : ∀ q sigma, mapPosBool (mapAtom m) (M.delta q sigma) = N.delta (m q) sigma)
    (hB : ∀ q, M.B q → N.B (m q)) (q : Q) (s : S)
    (h : AcceptsCGSByRunFrom C M q s) : AcceptsCGSByRunFrom C N (m q) s := by
  obtain ⟨r, hv, ha⟩ := h
  exact ⟨relabelRun m r, relabelRun_valid C M N m hd q s r hv,
    relabelRun_accepting M N m hB r ha⟩

/-- Projection preserves the full execution tree and all its infinite branches.
Injectivity of the state map is not required. -/
theorem indexed_run_implies_formula_run {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (i : CandidateIndex root) (s : S)
    (h : AcceptsCGSByRunFrom C (finiteAutomaton root) i s) :
    AcceptsCGSByRunFrom C (formulaAutomaton root) (formulaProjection root i) s :=
  accepts_map C _ _ (formulaProjection root) (formulaAutomaton_transition root)
    (fun q hq => (formulaAutomaton_buchi root q).mp hq) i s h

#print axioms relabelRun_valid
#print axioms relabelRun_accepting
#print axioms accepts_map
#print axioms indexed_run_implies_formula_run



/-- A fixed representative for each formula state. The compiled transitions
already use this representative for every destination formula. -/
noncomputable def formulaEmbedding {P Agt : Type} (root : Form P Agt)
    (q : FormulaState root) : CandidateIndex root :=
  stateIndex root q.val

theorem formulaEmbedding_label {P Agt : Type} (root : Form P Agt)
    (q : FormulaState root) : candidateLabel root (formulaEmbedding root q) = q.val :=
  stateIndex_label root q.val ((declarativeClosure_iff_candidates root q.val).mp q.property)

theorem formulaProjection_embedding {P Agt : Type} (root : Form P Agt)
    (q : FormulaState root) : formulaProjection root (formulaEmbedding root q) = q := by
  apply Subtype.ext
  exact formulaEmbedding_label root q

theorem formulaEmbedding_target {P Agt : Type} (root q : Form P Agt)
    (hq : q ∈ closureCandidates root) :
    formulaEmbedding root (formulaTarget root q) = stateIndex root q := by
  simp only [formulaEmbedding, formulaTarget,
    dif_pos ((declarativeClosure_iff_candidates root q).mpr hq)]

theorem formula_transition_embedding {P Agt : Type} (root : Form P Agt)
    (d : PosBool (StrategicAtom (Form P Agt) Agt))
    (hd : AllTargets (fun q => q ∈ closureCandidates root) d) :
    mapPosBool (mapAtom (formulaEmbedding root))
      (mapPosBool (mapAtom (formulaTarget root)) d) =
      mapPosBool (mapAtom (stateIndex root)) d := by
  induction d with
  | top => rfl
  | bot => rfl
  | var a =>
    cases a <;> simp_all only [AllTargets, atomTarget, mapPosBool, mapAtom,
      formulaEmbedding_target]
  | and f g ihf ihg => exact congrArg₂ PosBool.and (ihf hd.1) (ihg hd.2)
  | or f g ihf ihg => exact congrArg₂ PosBool.or (ihf hd.1) (ihg hd.2)

theorem formulaEmbedding_initial {P Agt : Type} (root : Form P Agt) :
    formulaEmbedding root (formulaAutomaton root).q0 = (finiteAutomaton root).q0 := by
  change stateIndex root root = memberIndex root root (self_mem_candidates root)
  rw [stateIndex, dif_pos (self_mem_candidates root)]

theorem formulaEmbedding_transition {P Agt : Type} (root : Form P Agt)
    (q : FormulaState root) (sigma : P → Prop) :
    mapPosBool (mapAtom (formulaEmbedding root)) ((formulaAutomaton root).delta q sigma) =
      (finiteAutomaton root).delta (formulaEmbedding root q) sigma := by
  change mapPosBool _ (mapPosBool _ (deltaSpec q.val sigma)) =
    mapPosBool _ (deltaSpec (candidateLabel root (formulaEmbedding root q)) sigma)
  rw [formulaEmbedding_label]
  exact formula_transition_embedding root _
    (delta_targets_closed root q.val
      ((declarativeClosure_iff_candidates root q.val).mp q.property) sigma)

theorem formulaEmbedding_buchi {P Agt : Type} (root : Form P Agt)
    (q : FormulaState root) :
    (formulaAutomaton root).B q ↔ (finiteAutomaton root).B (formulaEmbedding root q) := by
  change buchiSpec q.val ↔ buchiSpec (candidateLabel root (formulaEmbedding root q))
  rw [formulaEmbedding_label]

/-- Reverse transport keeps the entire tree. No claim is made for an arbitrary
surjective map: formulaEmbedding_transition is the additional crucial fact. -/
theorem formula_run_implies_indexed_run {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (q : FormulaState root) (s : S)
    (h : AcceptsCGSByRunFrom C (formulaAutomaton root) q s) :
    AcceptsCGSByRunFrom C (finiteAutomaton root) (formulaEmbedding root q) s :=
  accepts_map C _ _ (formulaEmbedding root) (formulaEmbedding_transition root)
    (fun q hq => (formulaEmbedding_buchi root q).mp hq) q s h

/-- Equivalence of languages from the declared roots, proved by run transport
alone, independently of ATL satisfaction and without finite-agent assumptions. -/
theorem formula_indexed_run_iff {P Agt S : Type} (C : CGS P Agt S)
    (root : Form P Agt) (s : S) :
    AcceptsCGSByRunFrom C (formulaAutomaton root) (formulaAutomaton root).q0 s ↔
      AcceptsCGSByRunFrom C (finiteAutomaton root) (finiteAutomaton root).q0 s := by
  constructor
  · intro h
    have hi := formula_run_implies_indexed_run C root _ s h
    rw [formulaEmbedding_initial] at hi
    exact hi
  · intro h
    have hf := indexed_run_implies_formula_run C root _ s h
    rw [formulaAutomaton_initial] at hf
    exact hf

/-- Soundness and completeness directly on the thesis's formula-state ACG. -/
theorem formulaAutomaton_correct {P Agt S : Type} [Finite Agt]
    (C : CGS P Agt S) (root : Form P Agt) (q : FormulaState root) (s : S) :
    AcceptsCGSByRunFrom C (formulaAutomaton root) q s ↔ Holds C s q.val := by
  constructor
  · intro h
    have hi := formula_run_implies_indexed_run C root q s h
    have ht := (finite_correct C root (formulaEmbedding root q) s).mp hi
    simpa only [formulaEmbedding_label] using ht
  · intro h
    have hi : AcceptsCGSByRunFrom C (finiteAutomaton root) (formulaEmbedding root q) s :=
      (finite_correct C root (formulaEmbedding root q) s).mpr
        (by simpa only [formulaEmbedding_label] using h)
    have hf := indexed_run_implies_formula_run C root (formulaEmbedding root q) s hi
    rw [formulaProjection_embedding] at hf
    exact hf

theorem formula_compile_run_correct {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) (s : S) :
    AcceptsCGSByRunFrom C (formulaAutomaton (normalize f false))
      (formulaAutomaton (normalize f false)).q0 s ↔ models C s f := by
  letI : Finite Agt := hscope.2.1
  have h := formulaAutomaton_correct C (normalize f false)
    (formulaAutomaton (normalize f false)).q0 s
  change _ ↔ Holds C s (normalize f false) at h
  exact h.trans (by simpa only [signedTruth, Bool.false_eq_true, ↓reduceIte] using
    normalize_correct C f false s)

theorem formula_compile_accepts_iff {P Agt S : Type} (f : ATLForm P Agt)
    (C : CGS P Agt S) (hscope : C.InThesisScope) :
    AcceptsCGS C (formulaAutomaton (normalize f false)) ↔ models C C.s0 f := by
  letI : Finite Agt := hscope.2.1
  letI : Finite (FormulaState (normalize f false)) := formulaState_finite _
  exact (acg_positional_iff_run_from C (formulaAutomaton (normalize f false))
    (formulaAutomaton (normalize f false)).q0 C.s0).trans
      (formula_compile_run_correct f C hscope C.s0)

#print axioms formulaProjection_embedding
#print axioms formulaEmbedding_initial
#print axioms formulaEmbedding_transition
#print axioms formulaEmbedding_buchi
#print axioms formula_run_implies_indexed_run
#print axioms formula_indexed_run_iff
#print axioms formulaAutomaton_correct
#print axioms formula_compile_run_correct
#print axioms formula_compile_accepts_iff

end ATLCompilation
