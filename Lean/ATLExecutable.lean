import ATLCompilation

/-! Executable local transition emission for the occurrence-based compiler.
Only interpretation into the Prop-valued mathematical specification is
noncomputable. This module does not yet allocate a whole automaton or prove
a runtime bound. Coalition codes and references are parameters. -/
namespace ATLExecutable
open ATLCompilation

inductive Schema (P C R : Type)
  | truth : Bool → Schema P C R
  | test : Bool → P → Schema P C R
  | silent : R → Schema P C R
  | box : R → C → Schema P C R
  | diamond : R → C → Schema P C R
  | conj : Schema P C R → Schema P C R → Schema P C R
  | disj : Schema P C R → Schema P C R → Schema P C R

/-- One parsed constructor; children and self are stored by reference. -/
inductive Node (P C R : Type)
  | truth : Bool → Node P C R
  | lit : Bool → P → Node P C R
  | conj : R → R → Node P C R
  | disj : R → R → Node P C R
  | next : Bool → C → R → Node P C R
  | globally : Bool → C → R → Node P C R
  | until : Bool → C → R → R → Node P C R

def emit {P C R : Type} (flip : C → C) (neg : R → R) (self : R) :
    Node P C R → Schema P C R
  | .truth b => .truth b
  | .lit b p => .test b p
  | .conj f g => .conj (.silent f) (.silent g)
  | .disj f g => .disj (.silent f) (.silent g)
  | .next false A f => .box f A
  | .next true A f => .diamond (neg f) (flip A)
  | .globally false A f => .conj (.silent f) (.box self A)
  | .globally true A f => .disj (.silent (neg f)) (.diamond self (flip A))
  | .until false A f g => .disj (.silent g) (.conj (.silent f) (.box self A))
  | .until true A f g =>
      .conj (.silent (neg g)) (.disj (.silent (neg f)) (.diamond self (flip A)))

def acceptingBit {P C R : Type} : Node P C R → Bool
  | .globally false _ _ | .until true _ _ _ => true
  | _ => false

def schemaSize {P C R : Type} : Schema P C R → Nat
  | .conj f g | .disj f g => 1 + schemaSize f + schemaSize g
  | _ => 1

/-- Count records in the emitted expression, not machine execution steps. -/
theorem emit_size_le {P C R : Type} (flip : C → C) (neg : R → R)
    (self : R) (n : Node P C R) :
    schemaSize (emit flip neg self n) ≤ 5 := by
  cases n with
  | truth b => simp [emit, schemaSize]
  | lit b p => simp [emit, schemaSize]
  | conj f g => simp [emit, schemaSize]
  | disj f g => simp [emit, schemaSize]
  | next b A f => cases b <;> simp [emit, schemaSize]
  | globally b A f => cases b <;> simp [emit, schemaSize]
  | «until» b A f g => cases b <;> simp [emit, schemaSize]

def meaning {P C R Agt : Type} (coal : C → Agt → Prop)
    (label : R → Form P Agt) : Node P C R → Form P Agt
  | .truth b => .truth b
  | .lit b p => .lit b p
  | .conj f g => .conj (label f) (label g)
  | .disj f g => .disj (label f) (label g)
  | .next b A f => .next b (coal A) (label f)
  | .globally b A f => .globally b (coal A) (label f)
  | .until b A f g => .until b (coal A) (label f) (label g)

open Classical in
noncomputable def interpret {P C R Agt : Type} (coal : C → Agt → Prop)
    (label : R → Form P Agt) (sigma : P → Prop) :
    Schema P C R → PosBool (StrategicAtom (Form P Agt) Agt)
  | .truth b => if b then .top else .bot
  | .test b p => if signedTruth b (sigma p) then .top else .bot
  | .silent r => .var (.silent (label r))
  | .box r A => .var (.box (label r) (coal A))
  | .diamond r A => .var (.diamond (label r) (coal A))
  | .conj f g => .and (interpret coal label sigma f) (interpret coal label sigma g)
  | .disj f g => .or (interpret coal label sigma f) (interpret coal label sigma g)

/-- Local correctness under the contracts the global allocator must establish. -/
theorem emit_correct {P C R Agt : Type}
    (coal : C → Agt → Prop) (flip : C → C) (neg : R → R)
    (label : R → Form P Agt)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (hneg : ∀ r, label (neg r) = negate (label r))
    (self : R) (n : Node P C R) (hself : label self = meaning coal label n)
    (sigma : P → Prop) :
    interpret coal label sigma (emit flip neg self n) =
      deltaSpec (meaning coal label n) sigma := by
  cases n with
  | truth b => cases b <;> simp [emit, interpret, meaning, deltaSpec]
  | lit b p => rfl
  | conj f g => rfl
  | disj f g => rfl
  | next b A f => cases b <;> simp [emit, interpret, meaning, deltaSpec, hflip, hneg]
  | globally b A f =>
      cases b <;> simp_all [emit, interpret, meaning, deltaSpec]
  | «until» b A f g =>
      cases b <;> simp_all [emit, interpret, meaning, deltaSpec]

theorem acceptingBit_correct {P C R Agt : Type}
    (coal : C → Agt → Prop) (label : R → Form P Agt) (n : Node P C R) :
    acceptingBit n = true ↔ buchiSpec (meaning coal label n) := by
  cases n with
  | truth b => cases b <;> simp [acceptingBit, meaning, buchiSpec]
  | lit b p => simp [acceptingBit, meaning, buchiSpec]
  | conj f g => simp [acceptingBit, meaning, buchiSpec]
  | disj f g => simp [acceptingBit, meaning, buchiSpec]
  | next b A f => cases b <;> simp [acceptingBit, meaning, buchiSpec]
  | globally b A f => cases b <;> simp [acceptingBit, meaning, buchiSpec]
  | «until» b A f g => cases b <;> simp [acceptingBit, meaning, buchiSpec]

-- A concrete executable instance: signed references and Boolean coalition codes.
-- These reductions cover the two negative continuation polarities.
example :
    emit Bool.not (fun r : Nat => r + 1) 8
      (Node.globally true true 2 : Node Nat Bool Nat) =
    Schema.disj (.silent 3) (.diamond 8 false) := rfl

example :
    emit Bool.not (fun r : Nat => r + 1) 8
      (Node.until true true 2 4 : Node Nat Bool Nat) =
    Schema.conj (.silent 5) (.disj (.silent 3) (.diamond 8 false)) := rfl

#print axioms emit_size_le
#print axioms emit_correct
#print axioms acceptingBit_correct


/-- A pair identifier and its polarity; toggling polarity never changes bounds. -/
structure Ref where
  index : Nat
  negative : Bool
  deriving DecidableEq, Repr

def negRef (r : Ref) : Ref := ⟨r.index, !r.negative⟩

theorem negRef_involutive (r : Ref) : negRef (negRef r) = r := by
  cases r with
  | mk i b => cases b <;> rfl

def dualNode {P C : Type} : Node P C Ref → Node P C Ref
  | .truth b => .truth (!b)
  | .lit b p => .lit (!b) p
  | .conj f g => .disj (negRef f) (negRef g)
  | .disj f g => .conj (negRef f) (negRef g)
  | .next b A f => .next (!b) A f
  | .globally b A f => .globally (!b) A f
  | .until b A f g => .until (!b) A f g

theorem dualNode_meaning {P C Agt : Type} (coal : C → Agt → Prop)
    (label : Ref → Form P Agt)
    (hn : ∀ r, label (negRef r) = negate (label r)) (n : Node P C Ref) :
    meaning coal label (dualNode n) = negate (meaning coal label n) := by
  cases n <;> simp [dualNode, meaning, negate, hn]

def refsBelow {P C : Type} (bound : Nat) : Node P C Ref → Prop
  | .truth _ | .lit _ _ => True
  | .conj f g | .disj f g | .until _ _ f g =>
      f.index < bound ∧ g.index < bound
  | .next _ _ f | .globally _ _ f => f.index < bound

theorem refsBelow_mono {P C : Type} {a b : Nat} (h : a ≤ b)
    (n : Node P C Ref) (hn : refsBelow a n) : refsBelow b n := by
  cases n <;> simp_all [refsBelow] <;> omega

theorem dualNode_refsBelow {P C : Type} (bound : Nat) (n : Node P C Ref) :
    refsBelow bound (dualNode n) ↔ refsBelow bound n := by
  cases n <;> simp [dualNode, refsBelow, negRef]

/-- Rows are stored newest first. The cached counter avoids traversing the list
to allocate a new pair. Proof fields are erased on execution. -/
structure Store (P C : Type) where
  next : Nat
  rows : List (Node P C Ref)
  size_ok : rows.length = next
  valid : ∀ n ∈ rows, refsBelow next n

def emptyStore (P C : Type) : Store P C :=
  ⟨0, [], rfl, by simp⟩

structure Built (P C : Type) (lower : Nat) where
  store : Store P C
  root : Ref
  root_bound : root.index < store.next
  grows : lower ≤ store.next

def rebase {P C : Type} {a b : Nat} (h : a ≤ b) (r : Built P C b) :
    Built P C a :=
  ⟨r.store, r.root, r.root_bound, Nat.le_trans h r.grows⟩

/-- Allocate one pair after its children; the new pair's own continuation
reference is supplied to emit later, not stored as a syntax child. -/
def pushNode {P C : Type} (s : Store P C) (n : Node P C Ref)
    (hn : refsBelow s.next n) : Built P C s.next where
  store := {
    next := s.next + 1
    rows := n :: s.rows
    size_ok := by simp [s.size_ok]
    valid := by
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact refsBelow_mono (Nat.le_succ _) _ hn
      · exact refsBelow_mono (Nat.le_succ _) m (s.valid m hm)
  }
  root := ⟨s.next, false⟩
  root_bound := Nat.lt_succ_self _
  grows := Nat.le_succ _

/-- Retain the historical auxiliary next pair for a temporal obligation.
If the stored obligation is negative, flip its reference to point to
the positive globally/until formula required by the closure. -/
def addAuxiliary {P C : Type} {lower : Nat}
    (r : Built P C lower) (negative : Bool) (A : C) : Built P C lower := by
  let target : Ref := ⟨r.root.index, negative⟩
  let a := pushNode r.store (.next false A target) r.root_bound
  exact ⟨a.store, r.root, Nat.lt_of_lt_of_le r.root_bound a.grows,
    Nat.le_trans r.grows a.grows⟩

/-- Concrete parsed signed syntax, with finite coalition codes supplied by C. -/
inductive Syntax (P C : Type)
  | truth : Bool → Syntax P C
  | lit : Bool → P → Syntax P C
  | conj : Syntax P C → Syntax P C → Syntax P C
  | disj : Syntax P C → Syntax P C → Syntax P C
  | next : Bool → C → Syntax P C → Syntax P C
  | globally : Bool → C → Syntax P C → Syntax P C
  | until : Bool → C → Syntax P C → Syntax P C → Syntax P C

/-- Postorder allocator. Each occurrence gets a pair; G/U also get a next pair.
No formula equality, classical selection, list append, or subtree copying. -/
def build {P C : Type} : Syntax P C → (s : Store P C) → Built P C s.next
  | .truth b, s => pushNode s (.truth b) trivial
  | .lit b p, s => pushNode s (.lit b p) trivial
  | .conj f g, s => by
      let x := build f s
      let y := build g x.store
      let z := pushNode y.store (.conj x.root y.root)
        ⟨Nat.lt_of_lt_of_le x.root_bound y.grows, y.root_bound⟩
      exact rebase (Nat.le_trans x.grows y.grows) z
  | .disj f g, s => by
      let x := build f s
      let y := build g x.store
      let z := pushNode y.store (.disj x.root y.root)
        ⟨Nat.lt_of_lt_of_le x.root_bound y.grows, y.root_bound⟩
      exact rebase (Nat.le_trans x.grows y.grows) z
  | .next b A f, s => by
      let x := build f s
      exact rebase x.grows (pushNode x.store (.next b A x.root) x.root_bound)
  | .globally b A f, s => by
      let x := build f s
      let z := pushNode x.store (.globally b A x.root) x.root_bound
      exact rebase x.grows (addAuxiliary z b A)
  | .until b A f g, s => by
      let x := build f s
      let y := build g x.store
      let z := pushNode y.store (.until b A x.root y.root)
        ⟨Nat.lt_of_lt_of_le x.root_bound y.grows, y.root_bound⟩
      exact rebase (Nat.le_trans x.grows y.grows) (addAuxiliary z b A)

theorem build_root_in_bounds {P C : Type} (f : Syntax P C) (s : Store P C) :
    (build f s).root.index < (build f s).store.next :=
  (build f s).root_bound

theorem build_all_refs_in_bounds {P C : Type} (f : Syntax P C) (s : Store P C) :
    ∀ n ∈ (build f s).store.rows, refsBelow (build f s).store.next n :=
  (build f s).store.valid

theorem build_counter_exact {P C : Type} (f : Syntax P C) (s : Store P C) :
    (build f s).store.rows.length = (build f s).store.next :=
  (build f s).store.size_ok

/-- Executable examples include historical auxiliary pairs and negative G. -/
example : (build (Syntax.globally true true (.lit false 0))
    (emptyStore Nat Bool)).store.next = 3 := rfl

example : (build (Syntax.globally true true (.lit false 0))
    (emptyStore Nat Bool)).root = ⟨1, false⟩ := rfl

example : (build (Syntax.globally true true (.lit false 0))
    (emptyStore Nat Bool)).store.rows.head? =
      some (.next false true ⟨1, true⟩) := rfl

#print axioms negRef_involutive
#print axioms dualNode_meaning
#print axioms dualNode_refsBelow
#print axioms build_root_in_bounds
#print axioms build_all_refs_in_bounds
#print axioms build_counter_exact


def syntaxSize {P C : Type} : Syntax P C → Nat
  | .truth _ | .lit _ _ => 1
  | .next _ _ f | .globally _ _ f => 1 + syntaxSize f
  | .conj f g | .disj f g | .until _ _ f g => 1 + syntaxSize f + syntaxSize g

def temporalCount {P C : Type} : Syntax P C → Nat
  | .truth _ | .lit _ _ => 0
  | .next _ _ f => temporalCount f
  | .globally _ _ f => 1 + temporalCount f
  | .conj f g | .disj f g => temporalCount f + temporalCount g
  | .until _ _ f g => 1 + temporalCount f + temporalCount g

theorem temporalCount_le_size {P C : Type} (f : Syntax P C) :
    temporalCount f ≤ syntaxSize f := by
  induction f <;> simp_all [temporalCount, syntaxSize] <;> omega

/-- Exact number of pair records allocated, including historical next pairs. -/
theorem build_count {P C : Type} (f : Syntax P C) (s : Store P C) :
    (build f s).store.next = s.next + syntaxSize f + temporalCount f := by
  induction f generalizing s <;>
    simp_all [syntaxSize, temporalCount, build, pushNode, rebase, addAuxiliary] <;> omega

/-- Two polarities per pair: this is output size, not an execution-time bound. -/
theorem build_linear_states {P C : Type} (f : Syntax P C) :
    2 * (build f (emptyStore P C)).store.next ≤ 4 * syntaxSize f := by
  rw [build_count]
  have h := temporalCount_le_size f
  simp only [emptyStore] at *
  omega

#print axioms build_count
#print axioms build_linear_states


/-- Mathematical denotation of parsed syntax. This is not executed by build. -/
def syntaxMeaning {P C Agt : Type} (coal : C → Agt → Prop) :
    Syntax P C → Form P Agt
  | .truth b => .truth b
  | .lit b p => .lit b p
  | .conj f g => .conj (syntaxMeaning coal f) (syntaxMeaning coal g)
  | .disj f g => .disj (syntaxMeaning coal f) (syntaxMeaning coal g)
  | .next b A f => .next b (coal A) (syntaxMeaning coal f)
  | .globally b A f => .globally b (coal A) (syntaxMeaning coal f)
  | .until b A f g => .until b (coal A) (syntaxMeaning coal f) (syntaxMeaning coal g)

/-- Interpret a signed reference from the denotations of its base records. -/
def signedLabel {P Agt : Type} (base : Nat → Form P Agt) (r : Ref) : Form P Agt :=
  if r.negative then negate (base r.index) else base r.index

theorem signedLabel_negRef {P Agt : Type} (base : Nat → Form P Agt) (r : Ref) :
    signedLabel base (negRef r) = negate (signedLabel base r) := by
  cases r with
  | mk i b => cases b <;> simp [signedLabel, negRef, negate_involutive]

/-- Interpret newest-first records using only the denotations of earlier records.
The default on absent indices is arbitrary; correctness lemmas require bounds.
This specification function is not part of the executable allocator's cost. -/
def rowMeaning {P C Agt : Type} (coal : C → Agt → Prop) :
    List (Node P C Ref) → Nat → Form P Agt
  | [] => fun _ => .truth false
  | n :: rows => fun i =>
      if i = rows.length then meaning coal (signedLabel (rowMeaning coal rows)) n
      else rowMeaning coal rows i

def storeLabel {P C Agt : Type} (coal : C → Agt → Prop) (s : Store P C) :
    Ref → Form P Agt := signedLabel (rowMeaning coal s.rows)

theorem storeLabel_negRef {P C Agt : Type} (coal : C → Agt → Prop)
    (s : Store P C) (r : Ref) :
    storeLabel coal s (negRef r) = negate (storeLabel coal s r) :=
  signedLabel_negRef _ r

/-- A node's denotation depends only on references that actually occur in it. -/
theorem meaning_agrees_below {P C Agt : Type} (coal : C → Agt → Prop)
    (l₁ l₂ : Ref → Form P Agt) (bound : Nat)
    (h : ∀ r, r.index < bound → l₁ r = l₂ r)
    (n : Node P C Ref) (hn : refsBelow bound n) :
    meaning coal l₁ n = meaning coal l₂ n := by
  cases n <;> simp_all [refsBelow, meaning]

/-- Allocating a fresh record preserves the meaning of every old valid reference. -/
theorem pushNode_label_old {P C Agt : Type} (coal : C → Agt → Prop)
    (s : Store P C) (n : Node P C Ref) (hn : refsBelow s.next n)
    (r : Ref) (hr : r.index < s.next) :
    storeLabel coal (pushNode s n hn).store r = storeLabel coal s r := by
  have hi : r.index ≠ s.rows.length := by rw [s.size_ok]; omega
  simp [storeLabel, signedLabel, pushNode, rowMeaning, hi]

/-- The newly allocated root denotes precisely its node, interpreted in the
final store. This also checks that child meanings survive allocation. -/
theorem pushNode_label_root {P C Agt : Type} (coal : C → Agt → Prop)
    (s : Store P C) (n : Node P C Ref) (hn : refsBelow s.next n) :
    storeLabel coal (pushNode s n hn).store (pushNode s n hn).root =
      meaning coal (storeLabel coal (pushNode s n hn).store) n := by
  have he : meaning coal (storeLabel coal (pushNode s n hn).store) n =
      meaning coal (storeLabel coal s) n :=
    meaning_agrees_below coal _ _ s.next
      (fun r hr => pushNode_label_old coal s n hn r hr) n hn
  rw [he]
  simp [storeLabel, signedLabel, pushNode, rowMeaning, s.size_ok]

/-- Both polarities of an allocated record have the intended denotation. -/
theorem pushNode_label_dual {P C Agt : Type} (coal : C → Agt → Prop)
    (s : Store P C) (n : Node P C Ref) (hn : refsBelow s.next n) :
    storeLabel coal (pushNode s n hn).store (negRef (pushNode s n hn).root) =
      meaning coal (storeLabel coal (pushNode s n hn).store) (dualNode n) := by
  rw [storeLabel_negRef, pushNode_label_root,
    dualNode_meaning coal _ (storeLabel_negRef coal _)]

/-- The local emitter's semantic contract is now discharged for an actual
allocation, rather than assumed for an abstract labelling. -/
theorem pushNode_emit_correct {P C Agt : Type}
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (s : Store P C) (n : Node P C Ref) (hn : refsBelow s.next n)
    (sigma : P → Prop) :
    interpret coal (storeLabel coal (pushNode s n hn).store) sigma
        (emit flip negRef (pushNode s n hn).root n) =
      deltaSpec (storeLabel coal (pushNode s n hn).store (pushNode s n hn).root)
        sigma := by
  rw [pushNode_label_root coal s n hn]
  exact emit_correct coal flip negRef _ hflip (storeLabel_negRef coal _)
    _ n (pushNode_label_root coal s n hn) sigma

theorem pushNode_accepting_correct {P C Agt : Type}
    (coal : C → Agt → Prop) (s : Store P C)
    (n : Node P C Ref) (hn : refsBelow s.next n) :
    acceptingBit n = true ↔
      buchiSpec (storeLabel coal (pushNode s n hn).store (pushNode s n hn).root) := by
  rw [pushNode_label_root coal s n hn]
  exact acceptingBit_correct coal _ n

/-- All roots returned by build select the stored (unflipped) member of a pair.
A signed temporal constructor may itself denote a negative formula. -/
theorem build_root_polarity {P C : Type} (f : Syntax P C) (s : Store P C) :
    (build f s).root.negative = false := by
  cases f <;> rfl

#print axioms signedLabel_negRef
#print axioms pushNode_label_old
#print axioms pushNode_label_root
#print axioms pushNode_label_dual
#print axioms pushNode_emit_correct
#print axioms pushNode_accepting_correct
#print axioms build_root_polarity


/-- Auxiliary allocation preserves every reference already in its input store. -/
theorem addAuxiliary_label_old {P C Agt : Type} (coal : C → Agt → Prop)
    {lower : Nat} (a : Built P C lower) (b : Bool) (A : C)
    (r : Ref) (hr : r.index < a.store.next) :
    storeLabel coal (addAuxiliary a b A).store r = storeLabel coal a.store r :=
  pushNode_label_old coal a.store (.next false A ⟨a.root.index, b⟩)
    a.root_bound r hr

theorem addAuxiliary_label_root {P C Agt : Type} (coal : C → Agt → Prop)
    {lower : Nat} (a : Built P C lower) (b : Bool) (A : C) :
    storeLabel coal (addAuxiliary a b A).store (addAuxiliary a b A).root =
      storeLabel coal a.store a.root :=
  addAuxiliary_label_old coal a b A a.root a.root_bound

/-- A fresh root can equivalently be interpreted in the input store. -/
theorem pushNode_label_input {P C Agt : Type} (coal : C → Agt → Prop)
    (s : Store P C) (n : Node P C Ref) (hn : refsBelow s.next n) :
    storeLabel coal (pushNode s n hn).store (pushNode s n hn).root =
      meaning coal (storeLabel coal s) n := by
  rw [pushNode_label_root]
  exact meaning_agrees_below coal _ _ s.next
    (fun r hr => pushNode_label_old coal s n hn r hr) n hn

/-- The complete recursive allocator preserves all previously valid labels. -/
theorem build_label_old {P C Agt : Type} (coal : C → Agt → Prop)
    (f : Syntax P C) (s : Store P C) (r : Ref) (hr : r.index < s.next) :
    storeLabel coal (build f s).store r = storeLabel coal s r := by
  induction f generalizing s with
  | truth b => exact pushNode_label_old coal s _ _ r hr
  | lit b p => exact pushNode_label_old coal s _ _ r hr
  | conj f g ihf ihg =>
      have hx := (build f s).grows
      have hy := (build g (build f s).store).grows
      simp only [build, rebase]
      erw [pushNode_label_old coal (build g (build f s).store).store _ _ r (by omega)]
      rw [ihg _ (by omega)]
      exact ihf s hr
  | disj f g ihf ihg =>
      have hx := (build f s).grows
      have hy := (build g (build f s).store).grows
      simp only [build, rebase]
      erw [pushNode_label_old coal (build g (build f s).store).store _ _ r (by omega)]
      rw [ihg _ (by omega)]
      exact ihf s hr
  | next b A f ihf =>
      have hx := (build f s).grows
      simp only [build, rebase]
      erw [pushNode_label_old coal (build f s).store _ _ r (by omega)]
      exact ihf s hr
  | globally b A f ihf =>
      have hx := (build f s).grows
      simp only [build, rebase]
      rw [addAuxiliary_label_old coal _ _ _ r (by
        change r.index < (build f s).store.next + 1
        omega)]
      erw [pushNode_label_old coal (build f s).store _ _ r (by omega)]
      exact ihf s hr
  | «until» b A f g ihf ihg =>
      have hx := (build f s).grows
      have hy := (build g (build f s).store).grows
      simp only [build, rebase]
      rw [addAuxiliary_label_old coal _ _ _ r (by
        change r.index < (build g (build f s).store).store.next + 1
        omega)]
      erw [pushNode_label_old coal (build g (build f s).store).store _ _ r (by omega)]
      rw [ihg _ (by omega)]
      exact ihf s hr

/-- The allocator's returned reference denotes exactly the parsed input formula,
for every starting store, including both signs of G/U and their auxiliaries. -/
theorem build_label_root {P C Agt : Type} (coal : C → Agt → Prop)
    (f : Syntax P C) (s : Store P C) :
    storeLabel coal (build f s).store (build f s).root = syntaxMeaning coal f := by
  induction f generalizing s with
  | truth b => exact pushNode_label_input coal s _ _
  | lit b p => exact pushNode_label_input coal s _ _
  | conj f g ihf ihg =>
      simp only [build, rebase]
      erw [pushNode_label_input coal (build g (build f s).store).store (.conj (build f s).root (build g (build f s).store).root)]
      simp only [meaning, syntaxMeaning]
      rw [build_label_old coal g _ _ (build f s).root_bound, ihf, ihg]
  | disj f g ihf ihg =>
      simp only [build, rebase]
      erw [pushNode_label_input coal (build g (build f s).store).store (.disj (build f s).root (build g (build f s).store).root)]
      simp only [meaning, syntaxMeaning]
      rw [build_label_old coal g _ _ (build f s).root_bound, ihf, ihg]
  | next b A f ihf =>
      simp only [build, rebase]
      erw [pushNode_label_input coal (build f s).store (.next b A (build f s).root)]
      simp only [meaning, syntaxMeaning]
      rw [ihf]
  | globally b A f ihf =>
      simp only [build, rebase]
      rw [addAuxiliary_label_root]
      erw [pushNode_label_input coal (build f s).store (.globally b A (build f s).root)]
      simp only [meaning, syntaxMeaning]
      rw [ihf]
  | «until» b A f g ihf ihg =>
      simp only [build, rebase]
      rw [addAuxiliary_label_root]
      erw [pushNode_label_input coal (build g (build f s).store).store (.until b A (build f s).root (build g (build f s).store).root)]
      simp only [meaning, syntaxMeaning]
      rw [build_label_old coal g _ _ (build f s).root_bound, ihf, ihg]
theorem build_label_neg_root {P C Agt : Type} (coal : C → Agt → Prop)
    (f : Syntax P C) (s : Store P C) :
    storeLabel coal (build f s).store (negRef (build f s).root) =
      negate (syntaxMeaning coal f) := by
  rw [storeLabel_negRef, build_label_root]

#print axioms addAuxiliary_label_old
#print axioms addAuxiliary_label_root
#print axioms build_label_old
#print axioms build_label_root
#print axioms build_label_neg_root


/-- Every syntax child points to an earlier pair, not merely somewhere in
the final store. Self-continuations are supplied separately by emit. -/
def RowsWellFormed {P C : Type} : List (Node P C Ref) → Prop
  | [] => True
  | n :: rows => refsBelow rows.length n ∧ RowsWellFormed rows

theorem pushNode_wellFormed {P C : Type} (s : Store P C)
    (n : Node P C Ref) (hn : refsBelow s.next n) (hs : RowsWellFormed s.rows) :
    RowsWellFormed (pushNode s n hn).store.rows := by
  change refsBelow s.rows.length n ∧ RowsWellFormed s.rows
  exact ⟨by simpa only [s.size_ok] using hn, hs⟩

theorem addAuxiliary_wellFormed {P C : Type} {lower : Nat}
    (a : Built P C lower) (b : Bool) (A : C)
    (hs : RowsWellFormed a.store.rows) :
    RowsWellFormed (addAuxiliary a b A).store.rows :=
  pushNode_wellFormed a.store (.next false A ⟨a.root.index, b⟩) a.root_bound hs

theorem build_wellFormed {P C : Type} (f : Syntax P C) (s : Store P C)
    (hs : RowsWellFormed s.rows) : RowsWellFormed (build f s).store.rows := by
  induction f generalizing s with
  | truth b => exact pushNode_wellFormed s _ _ hs
  | lit b p => exact pushNode_wellFormed s _ _ hs
  | conj f g ihf ihg =>
      simp only [build, rebase]
      exact pushNode_wellFormed _ _ _ (ihg _ (ihf s hs))
  | disj f g ihf ihg =>
      simp only [build, rebase]
      exact pushNode_wellFormed _ _ _ (ihg _ (ihf s hs))
  | next b A f ihf =>
      simp only [build, rebase]
      exact pushNode_wellFormed _ _ _ (ihf s hs)
  | globally b A f ihf =>
      simp only [build, rebase]
      exact addAuxiliary_wellFormed _ _ _ (pushNode_wellFormed _ _ _ (ihf s hs))
  | «until» b A f g ihf ihg =>
      simp only [build, rebase]
      exact addAuxiliary_wellFormed _ _ _
        (pushNode_wellFormed _ _ _ (ihg _ (ihf s hs)))

/-- Lookup in the current newest-first list representation. No constant-time
claim is made for this function; indexed output remains a separate step. -/
def lookupRow {P C : Type} : List (Node P C Ref) → Nat → Option (Node P C Ref)
  | [], _ => none
  | n :: rows, i => if i = rows.length then some n else lookupRow rows i

theorem lookupRow_bound {P C : Type} (rows : List (Node P C Ref))
    (i : Nat) (n : Node P C Ref) (h : lookupRow rows i = some n) :
    i < rows.length := by
  induction rows with
  | nil => simp [lookupRow] at h
  | cons m rows ih =>
      by_cases hi : i = rows.length
      · simp only [List.length_cons]; omega
      · have ht : lookupRow rows i = some n := by simpa [lookupRow, hi] using h
        have hb := ih ht
        simp only [List.length_cons]; omega

theorem lookupRow_refsBelow {P C : Type} (rows : List (Node P C Ref))
    (hw : RowsWellFormed rows) (i : Nat) (n : Node P C Ref)
    (h : lookupRow rows i = some n) : refsBelow i n := by
  induction rows with
  | nil => simp [lookupRow] at h
  | cons m rows ih =>
      by_cases hi : i = rows.length
      · have he : m = n := by simpa [lookupRow, hi] using h
        subst n
        simpa only [hi] using hw.1
      · have ht : lookupRow rows i = some n := by simpa [lookupRow, hi] using h
        exact ih hw.2 ht

theorem signedLabel_cons_old {P C Agt : Type} (coal : C → Agt → Prop)
    (n : Node P C Ref) (rows : List (Node P C Ref)) (r : Ref)
    (hr : r.index < rows.length) :
    signedLabel (rowMeaning coal (n :: rows)) r =
      signedLabel (rowMeaning coal rows) r := by
  have hi : r.index ≠ rows.length := by omega
  simp [signedLabel, rowMeaning, hi]

/-- Each actual row denotes its node using the labels of the entire final
list. The backwards-reference invariant rules out stale child denotations. -/
theorem lookupRow_meaning {P C Agt : Type} (coal : C → Agt → Prop)
    (rows : List (Node P C Ref)) (hw : RowsWellFormed rows)
    (i : Nat) (n : Node P C Ref) (h : lookupRow rows i = some n) :
    signedLabel (rowMeaning coal rows) ⟨i, false⟩ =
      meaning coal (signedLabel (rowMeaning coal rows)) n := by
  induction rows with
  | nil => simp [lookupRow] at h
  | cons m rows ih =>
      by_cases hi : i = rows.length
      · have he : m = n := by simpa [lookupRow, hi] using h
        subst n
        have hm := meaning_agrees_below coal
          (signedLabel (rowMeaning coal (m :: rows)))
          (signedLabel (rowMeaning coal rows)) rows.length
          (fun r hr => signedLabel_cons_old coal m rows r hr) m hw.1
        rw [hm]
        simp [signedLabel, rowMeaning, hi]
      · have ht : lookupRow rows i = some n := by simpa [lookupRow, hi] using h
        have hb := lookupRow_bound rows i n ht
        have hn := lookupRow_refsBelow rows hw.2 i n ht
        have hn' := refsBelow_mono (Nat.le_of_lt hb) n hn
        rw [signedLabel_cons_old coal m rows ⟨i, false⟩ hb, ih hw.2 ht]
        exact (meaning_agrees_below coal _ _ rows.length
          (fun r hr => signedLabel_cons_old coal m rows r hr) n hn').symm

/-- Select the actual node for either polarity of an allocated pair. -/
def signedNode {P C : Type} (negative : Bool) (n : Node P C Ref) : Node P C Ref :=
  if negative then dualNode n else n

theorem store_lookup_meaning {P C Agt : Type} (coal : C → Agt → Prop)
    (s : Store P C) (hw : RowsWellFormed s.rows) (r : Ref)
    (n : Node P C Ref) (h : lookupRow s.rows r.index = some n) :
    storeLabel coal s r = meaning coal (storeLabel coal s) (signedNode r.negative n) := by
  have hm := lookupRow_meaning coal s.rows hw r.index n h
  cases r with
  | mk i b =>
      cases b
      · simpa only [storeLabel, signedNode, Bool.false_eq_true, ↓reduceIte] using hm
      · change negate (signedLabel (rowMeaning coal s.rows) ⟨i, false⟩) =
          meaning coal (storeLabel coal s) (dualNode n)
        rw [hm, dualNode_meaning coal _ (storeLabel_negRef coal s)]
        rfl

/-- Global transition correspondence for any successfully looked-up row
of a well-formed final store, including either polarity and auxiliaries. -/
theorem store_emit_correct {P C Agt : Type} (coal : C → Agt → Prop)
    (flip : C → C) (hflip : ∀ A, coal (flip A) = complement (coal A))
    (s : Store P C) (hw : RowsWellFormed s.rows) (r : Ref)
    (n : Node P C Ref) (h : lookupRow s.rows r.index = some n) (sigma : P → Prop) :
    interpret coal (storeLabel coal s) sigma
        (emit flip negRef r (signedNode r.negative n)) =
      deltaSpec (storeLabel coal s r) sigma := by
  have hm := store_lookup_meaning coal s hw r n h
  have he := emit_correct coal flip negRef (storeLabel coal s) hflip
    (storeLabel_negRef coal s) r (signedNode r.negative n) hm sigma
  exact he.trans (congrArg (fun f => deltaSpec f sigma) hm.symm)

theorem store_accepting_correct {P C Agt : Type} (coal : C → Agt → Prop)
    (s : Store P C) (hw : RowsWellFormed s.rows) (r : Ref)
    (n : Node P C Ref) (h : lookupRow s.rows r.index = some n) :
    acceptingBit (signedNode r.negative n) = true ↔ buchiSpec (storeLabel coal s r) := by
  rw [store_lookup_meaning coal s hw r n h]
  exact acceptingBit_correct coal _ _

theorem build_empty_wellFormed {P C : Type} (f : Syntax P C) :
    RowsWellFormed (build f (emptyStore P C)).store.rows :=
  build_wellFormed f (emptyStore P C) trivial

#print axioms build_wellFormed
#print axioms lookupRow_bound
#print axioms lookupRow_refsBelow
#print axioms lookupRow_meaning
#print axioms store_lookup_meaning
#print axioms store_emit_correct
#print axioms store_accepting_correct
#print axioms build_empty_wellFormed


/-- Every valid pair index has a row; no default branch is reachable there. -/
theorem lookupRow_exists {P C : Type} (rows : List (Node P C Ref)) (i : Nat)
    (hi : i < rows.length) : ∃ n, lookupRow rows i = some n := by
  induction rows with
  | nil => simp at hi
  | cons m rows ih =>
      by_cases he : i = rows.length
      · exact ⟨m, by simp [lookupRow, he]⟩
      · have hb : i < rows.length := by simp only [List.length_cons] at hi; omega
        obtain ⟨n, hn⟩ := ih hb
        exact ⟨n, by simp [lookupRow, he, hn]⟩

/-- Executable total lookup. The harmless default is proved unreachable on
valid indices, so it is not an assumption about missing states. -/
def baseNode {P C : Type} (s : Store P C) (i : Nat) : Node P C Ref :=
  (lookupRow s.rows i).getD (.truth false)

theorem baseNode_lookup {P C : Type} (s : Store P C) (i : Nat) (hi : i < s.next) :
    lookupRow s.rows i = some (baseNode s i) := by
  obtain ⟨n, hn⟩ := lookupRow_exists s.rows i (by simpa only [s.size_ok] using hi)
  simp [baseNode, hn]

/-- Bounds on all destinations in a symbolic transition, including self. -/
def schemaBelow {P C : Type} (bound : Nat) : Schema P C Ref → Prop
  | .truth _ | .test _ _ => True
  | .silent r | .box r _ | .diamond r _ => r.index < bound
  | .conj f g | .disj f g => schemaBelow bound f ∧ schemaBelow bound g

theorem emit_below {P C : Type} (flip : C → C) (bound : Nat)
    (self : Ref) (hs : self.index < bound) (n : Node P C Ref)
    (hn : refsBelow bound n) :
    schemaBelow bound (emit flip negRef self n) := by
  cases n with
  | truth b => trivial
  | lit b p => trivial
  | conj f g => exact hn
  | disj f g => exact hn
  | next b A f => cases b <;> simpa [emit, schemaBelow, refsBelow, negRef] using hn
  | globally b A f =>
      cases b <;> simp_all [emit, schemaBelow, refsBelow, negRef]
  | «until» b A f g =>
      cases b <;> simp_all [emit, schemaBelow, refsBelow, negRef]

theorem signedNode_refsBelow {P C : Type} (bound : Nat) (b : Bool)
    (n : Node P C Ref) (hn : refsBelow bound n) :
    refsBelow bound (signedNode b n) := by
  cases b
  · exact hn
  · exact (dualNode_refsBelow bound n).mpr hn

/-- A symbolic compiled program. Proof fields are erased; stored data are
exactly the allocator's store and root. -/
structure Program (P C : Type) where
  store : Store P C
  root : Ref
  root_bound : root.index < store.next
  wellFormed : RowsWellFormed store.rows

def compileProgram {P C : Type} (f : Syntax P C) : Program P C where
  store := (build f (emptyStore P C)).store
  root := (build f (emptyStore P C)).root
  root_bound := (build f (emptyStore P C)).root_bound
  wellFormed := build_empty_wellFormed f

/-- Finite state interface: one pair identifier and one polarity. -/
abbrev ProgramState {P C : Type} (p : Program P C) := Fin p.store.next × Bool

def stateRef {P C : Type} {p : Program P C} (q : ProgramState p) : Ref :=
  ⟨q.1.val, q.2⟩

def initialState {P C : Type} (p : Program P C) : ProgramState p :=
  (⟨p.root.index, p.root_bound⟩, p.root.negative)

def programNode {P C : Type} (p : Program P C) (q : ProgramState p) : Node P C Ref :=
  signedNode q.2 (baseNode p.store q.1.val)

def programSchema {P C : Type} (flip : C → C) (p : Program P C)
    (q : ProgramState p) : Schema P C Ref :=
  emit flip negRef (stateRef q) (programNode p q)

def programAccepting {P C : Type} (p : Program P C) (q : ProgramState p) : Bool :=
  acceptingBit (programNode p q)

theorem programNode_below {P C : Type} (p : Program P C) (q : ProgramState p) :
    refsBelow p.store.next (programNode p q) := by
  apply signedNode_refsBelow
  exact refsBelow_mono (Nat.le_of_lt q.1.isLt) _
    (lookupRow_refsBelow p.store.rows p.wellFormed q.1.val _
      (baseNode_lookup p.store q.1.val q.1.isLt))

theorem programSchema_below {P C : Type} (flip : C → C)
    (p : Program P C) (q : ProgramState p) :
    schemaBelow p.store.next (programSchema flip p q) :=
  emit_below flip p.store.next (stateRef q) q.1.isLt _ (programNode_below p q)

theorem programSchema_correct {P C Agt : Type} (coal : C → Agt → Prop)
    (flip : C → C) (hflip : ∀ A, coal (flip A) = complement (coal A))
    (p : Program P C) (q : ProgramState p) (sigma : P → Prop) :
    interpret coal (storeLabel coal p.store) sigma (programSchema flip p q) =
      deltaSpec (storeLabel coal p.store (stateRef q)) sigma :=
  store_emit_correct coal flip hflip p.store p.wellFormed (stateRef q) _
    (baseNode_lookup p.store q.1.val q.1.isLt) sigma

theorem programAccepting_correct {P C Agt : Type} (coal : C → Agt → Prop)
    (p : Program P C) (q : ProgramState p) :
    programAccepting p q = true ↔ buchiSpec (storeLabel coal p.store (stateRef q)) :=
  store_accepting_correct coal p.store p.wellFormed (stateRef q) _
    (baseNode_lookup p.store q.1.val q.1.isLt)

theorem compileProgram_initial {P C Agt : Type} (coal : C → Agt → Prop)
    (f : Syntax P C) :
    storeLabel coal (compileProgram f).store
      (stateRef (initialState (compileProgram f))) = syntaxMeaning coal f := by
  simpa only [compileProgram, initialState, stateRef] using
    build_label_root coal f (emptyStore P C)

theorem programSchema_size {P C : Type} (flip : C → C)
    (p : Program P C) (q : ProgramState p) :
    schemaSize (programSchema flip p q) ≤ 5 :=
  emit_size_le flip negRef _ _

#print axioms lookupRow_exists
#print axioms baseNode_lookup
#print axioms emit_below
#print axioms programNode_below
#print axioms programSchema_below
#print axioms programSchema_correct
#print axioms programAccepting_correct
#print axioms compileProgram_initial
#print axioms programSchema_size


/-- Resolve references into finite states. The fallback is unreachable in
emitted schemas, by programSchema_below. -/
def resolveRef {P C : Type} (p : Program P C) (r : Ref) : ProgramState p :=
  if h : r.index < p.store.next then (⟨r.index, h⟩, r.negative) else initialState p

theorem resolveRef_correct {P C : Type} (p : Program P C) (r : Ref)
    (hr : r.index < p.store.next) : stateRef (resolveRef p r) = r := by
  cases r
  simp_all [resolveRef, stateRef]

open Classical in
/-- Mathematical evaluation of a symbolic schema into an ACG transition.
Prop-valued input letters require classical evaluation, independently of
the executable construction of the symbolic records. -/
noncomputable def evalWith {P C R Q Agt : Type} (coal : C → Agt → Prop)
    (target : R → Q) (sigma : P → Prop) : Schema P C R → PosBool (StrategicAtom Q Agt)
  | .truth b => if b then .top else .bot
  | .test b p => if signedTruth b (sigma p) then .top else .bot
  | .silent r => .var (.silent (target r))
  | .box r A => .var (.box (target r) (coal A))
  | .diamond r A => .var (.diamond (target r) (coal A))
  | .conj f g => .and (evalWith coal target sigma f) (evalWith coal target sigma g)
  | .disj f g => .or (evalWith coal target sigma f) (evalWith coal target sigma g)

theorem evalWith_map {P C R Q T Agt : Type} (coal : C → Agt → Prop)
    (target : R → Q) (label : Q → T) (sigma : P → Prop) (d : Schema P C R) :
    mapPosBool (mapAtom label) (evalWith coal target sigma d) =
      evalWith coal (fun r => label (target r)) sigma d := by
  induction d with
  | truth b => cases b <;> rfl
  | test b p =>
      classical
      by_cases h : signedTruth b (sigma p) <;> simp [evalWith, h, mapPosBool]
  | silent r => rfl
  | box r A => rfl
  | diamond r A => rfl
  | conj f g ihf ihg => simp only [evalWith, mapPosBool, ihf, ihg]
  | disj f g ihf ihg => simp only [evalWith, mapPosBool, ihf, ihg]

theorem evalWith_agrees_below {P C Q Agt : Type} (coal : C → Agt → Prop)
    (l₁ l₂ : Ref → Q) (bound : Nat)
    (h : ∀ r, r.index < bound → l₁ r = l₂ r) (sigma : P → Prop)
    (d : Schema P C Ref) (hd : schemaBelow bound d) :
    evalWith coal l₁ sigma d = evalWith coal l₂ sigma d := by
  induction d with
  | truth b => rfl
  | test b p => rfl
  | silent r => simp only [evalWith, h r hd]
  | box r A => simp only [evalWith, h r hd]
  | diamond r A => simp only [evalWith, h r hd]
  | conj f g ihf ihg => exact congrArg₂ PosBool.and (ihf hd.1) (ihg hd.2)
  | disj f g ihf ihg => exact congrArg₂ PosBool.or (ihf hd.1) (ihg hd.2)

theorem evalWith_formula {P C R Agt : Type} (coal : C → Agt → Prop)
    (label : R → Form P Agt) (sigma : P → Prop) (d : Schema P C R) :
    evalWith coal label sigma d = interpret coal label sigma d := by
  induction d <;> simp_all [evalWith, interpret]

def programLabel {P C Agt : Type} (coal : C → Agt → Prop)
    (p : Program P C) (q : ProgramState p) : Form P Agt :=
  storeLabel coal p.store (stateRef q)

/-- A genuine ACG over the program's finite state type. Only evaluation
into Prop-valued mathematical letters is noncomputable; the symbolic
allocator and schemas remain executable. -/
noncomputable def programACG {P C Agt : Type} (coal : C → Agt → Prop)
    (flip : C → C) (p : Program P C) : ACG (P → Prop) Agt (ProgramState p) where
  q0 := initialState p
  delta q sigma := evalWith coal (resolveRef p) sigma (programSchema flip p q)
  B q := programAccepting p q = true

theorem programACG_transition {P C Agt : Type} (coal : C → Agt → Prop)
    (flip : C → C) (hflip : ∀ A, coal (flip A) = complement (coal A))
    (p : Program P C) (q : ProgramState p) (sigma : P → Prop) :
    mapPosBool (mapAtom (programLabel coal p)) ((programACG coal flip p).delta q sigma) =
      deltaSpec (programLabel coal p q) sigma := by
  change mapPosBool (mapAtom (programLabel coal p))
      (evalWith coal (resolveRef p) sigma (programSchema flip p q)) = _
  rw [evalWith_map]
  have ha : ∀ r, r.index < p.store.next →
      programLabel coal p (resolveRef p r) = storeLabel coal p.store r := by
    intro r hr
    unfold programLabel
    rw [resolveRef_correct p r hr]
  rw [evalWith_agrees_below coal _ (storeLabel coal p.store) p.store.next ha sigma
    _ (programSchema_below flip p q), evalWith_formula]
  exact programSchema_correct coal flip hflip p q sigma

theorem programACG_buchi {P C Agt : Type} (coal : C → Agt → Prop)
    (flip : C → C) (p : Program P C) (q : ProgramState p) :
    (programACG coal flip p).B q ↔ buchiSpec (programLabel coal p q) :=
  programAccepting_correct coal p q

theorem programACG_initial {P C Agt : Type} (coal : C → Agt → Prop)
    (flip : C → C) (f : Syntax P C) :
    programLabel coal (compileProgram f)
      (programACG coal flip (compileProgram f)).q0 = syntaxMeaning coal f :=
  compileProgram_initial coal f

theorem programACG_finite {P C : Type} (p : Program P C) :
    Finite (ProgramState p) := by infer_instance

#print axioms resolveRef_correct
#print axioms evalWith_map
#print axioms evalWith_agrees_below
#print axioms programACG_transition
#print axioms programACG_buchi
#print axioms programACG_initial
#print axioms programACG_finite


/-- Unrestricted formula-labelled presentation of the existing transition
rules. This is an intermediate run-transport target, not a claim that its
state type is finite or that its language has already been certified. -/
noncomputable def ruleACG (P Agt : Type) : ACG (P → Prop) Agt (Form P Agt) where
  q0 := .truth false
  delta := deltaSpec
  B := buchiSpec

/-- Project an actual accepting occurrence-labelled run to a formula-labelled
run. No injectivity of programLabel and no finite CGS state space are needed.
The run tree, including every infinite branch, is preserved by relabelRun. -/
theorem program_run_projects {P C Agt S : Type}
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (p : Program P C) (G : CGS P Agt S) (q : ProgramState p) (s : S)
    (h : AcceptsCGSByRunFrom G (programACG coal flip p) q s) :
    AcceptsCGSByRunFrom G (ruleACG P Agt) (programLabel coal p q) s :=
  accepts_map G (programACG coal flip p) (ruleACG P Agt) (programLabel coal p)
    (programACG_transition coal flip hflip p)
    (fun i hi => (programACG_buchi coal flip p i).mp hi) q s h

/-- Concrete root version: a compiled accepting run projects to a run of
the formula rules starting at precisely the input formula. -/
theorem compiled_run_projects {P C Agt S : Type}
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (f : Syntax P C) (G : CGS P Agt S) (s : S)
    (h : AcceptsCGSByRunFrom G (programACG coal flip (compileProgram f))
      (programACG coal flip (compileProgram f)).q0 s) :
    AcceptsCGSByRunFrom G (ruleACG P Agt) (syntaxMeaning coal f) s := by
  have hp := program_run_projects coal flip hflip (compileProgram f) G _ s h
  rw [programACG_initial] at hp
  exact hp

/-- The projection can also be inspected at the witness level, without
passing through ATL satisfaction or an indirect semantic equivalence. -/
theorem program_run_witness_projects {P C Agt S : Type}
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (p : Program P C) (G : CGS P Agt S) (q : ProgramState p) (s : S)
    (r : ACGRun (ProgramState p) S)
    (hv : validACGRunFrom G (programACG coal flip p) q s r)
    (ha : acceptingACGRun (programACG coal flip p) r) :
    validACGRunFrom G (ruleACG P Agt) (programLabel coal p q) s
        (relabelRun (programLabel coal p) r) ∧
      acceptingACGRun (ruleACG P Agt) (relabelRun (programLabel coal p) r) :=
  ⟨relabelRun_valid G (programACG coal flip p) (ruleACG P Agt)
      (programLabel coal p) (programACG_transition coal flip hflip p) q s r hv,
    relabelRun_accepting (programACG coal flip p) (ruleACG P Agt)
      (programLabel coal p) (fun i hi => (programACG_buchi coal flip p i).mp hi) r ha⟩

#print axioms program_run_projects
#print axioms compiled_run_projects
#print axioms program_run_witness_projects


/-- Every valid signed reference has a label in a prescribed formula set. -/
def LabelsIn {P C Agt : Type} (coal : C → Agt → Prop)
    (K : Form P Agt → Prop) (s : Store P C) : Prop :=
  ∀ r, r.index < s.next → K (storeLabel coal s r)

theorem pushNode_labelsIn {P C Agt : Type} (coal : C → Agt → Prop)
    (K : Form P Agt → Prop) (hK : ClosureRules K) (s : Store P C)
    (n : Node P C Ref) (hn : refsBelow s.next n) (hs : LabelsIn coal K s)
    (hk : K (meaning coal (storeLabel coal s) n)) :
    LabelsIn coal K (pushNode s n hn).store := by
  intro r hr
  by_cases ho : r.index < s.next
  · rw [pushNode_label_old coal s n hn r ho]
    exact hs r ho
  · have he : r.index = s.next := by
      change r.index < s.next + 1 at hr
      omega
    cases r with
    | mk i b =>
      change i = s.next at he
      subst i
      cases b
      · change K (storeLabel coal (pushNode s n hn).store (pushNode s n hn).root)
        rw [pushNode_label_input]
        exact hk
      · change K (storeLabel coal (pushNode s n hn).store (negRef (pushNode s n hn).root))
        rw [storeLabel_negRef, pushNode_label_input]
        exact hK.neg _ hk

theorem label_polarity {P C Agt : Type} (coal : C → Agt → Prop)
    (s : Store P C) (r : Ref) (hr : r.negative = false) (b : Bool) :
    storeLabel coal s ⟨r.index, b⟩ =
      if b then negate (storeLabel coal s r) else storeLabel coal s r := by
  cases r with
  | mk i c =>
    cases c
    · cases b <;> rfl
    · contradiction

theorem addAuxiliary_labelsIn {P C Agt : Type} (coal : C → Agt → Prop)
    (K : Form P Agt → Prop) (hK : ClosureRules K) {lower : Nat}
    (a : Built P C lower) (b : Bool) (A : C) (hs : LabelsIn coal K a.store)
    (hr : a.root.negative = false)
    (hk : K (.next false (coal A)
      (if b then negate (storeLabel coal a.store a.root) else storeLabel coal a.store a.root))) :
    LabelsIn coal K (addAuxiliary a b A).store := by
  apply pushNode_labelsIn coal K hK a.store (.next false A ⟨a.root.index, b⟩) a.root_bound hs
  simpa only [meaning, label_polarity coal a.store a.root hr b] using hk

theorem closed_globally_aux {P Agt : Type} (K : Form P Agt → Prop)
    (hK : ClosureRules K) (b : Bool) (A : Agt → Prop) (f : Form P Agt)
    (h : K (.globally b A f)) :
    K (.next false A (if b then negate (.globally b A f) else .globally b A f)) := by
  cases b
  · exact (hK.globally_next A f h).1
  · have hp : K (.globally false A f) := by
      simpa only [negate, Bool.not_true] using hK.neg _ h
    exact (hK.globally_next A f hp).1

theorem closed_until_aux {P Agt : Type} (K : Form P Agt → Prop)
    (hK : ClosureRules K) (b : Bool) (A : Agt → Prop) (f g : Form P Agt)
    (h : K (.until b A f g)) :
    K (.next false A (if b then negate (.until b A f g) else .until b A f g)) := by
  cases b
  · exact (hK.until_next A f g h).1
  · have hp : K (.until false A f g) := by
      simpa only [negate, Bool.not_true] using hK.neg _ h
    exact (hK.until_next A f g hp).1

/-- The allocator introduces only formulas forced by the declarative closure
rules, including both signs and the historical G/U auxiliary next pairs. -/
theorem build_labelsIn {P C Agt : Type} (coal : C → Agt → Prop)
    (K : Form P Agt → Prop) (hK : ClosureRules K)
    (f : Syntax P C) (s : Store P C) (hs : LabelsIn coal K s)
    (hf : K (syntaxMeaning coal f)) :
    LabelsIn coal K (build f s).store := by
  induction f generalizing s with
  | truth b => exact pushNode_labelsIn coal K hK s _ _ hs hf
  | lit b p => exact pushNode_labelsIn coal K hK s _ _ hs hf
  | conj f g ihf ihg =>
      have hc := hK.children _ hf
      have hx := ihf s hs hc.1
      have hy := ihg (build f s).store hx hc.2
      simp only [build, rebase]
      apply pushNode_labelsIn coal K hK _ _ _ hy
      simp only [meaning]
      rw [build_label_old coal g _ _ (build f s).root_bound, build_label_root, build_label_root]
      exact hf
  | disj f g ihf ihg =>
      have hc := hK.children _ hf
      have hx := ihf s hs hc.1
      have hy := ihg (build f s).store hx hc.2
      simp only [build, rebase]
      apply pushNode_labelsIn coal K hK _ _ _ hy
      simp only [meaning]
      rw [build_label_old coal g _ _ (build f s).root_bound, build_label_root, build_label_root]
      exact hf
  | next b A f ihf =>
      have hx := ihf s hs (hK.children _ hf)
      simp only [build, rebase]
      apply pushNode_labelsIn coal K hK _ _ _ hx
      simpa only [meaning, syntaxMeaning, build_label_root] using hf
  | globally b A f ihf =>
      have hx := ihf s hs (hK.children _ hf)
      let x := build f s
      let z := pushNode x.store (.globally b A x.root) x.root_bound
      have hzlabel : storeLabel coal z.store z.root =
          Form.globally b (coal A) (syntaxMeaning coal f) := by
        exact (pushNode_label_input coal x.store _ _).trans
          (congrArg (Form.globally b (coal A)) (build_label_root coal f s))
      have hz : LabelsIn coal K z.store := by
        apply pushNode_labelsIn coal K hK _ _ _ hx
        change K (.globally b (coal A) (storeLabel coal (build f s).store (build f s).root))
        rw [build_label_root]
        exact hf
      change LabelsIn coal K (addAuxiliary z b A).store
      apply addAuxiliary_labelsIn coal K hK z b A hz rfl
      rw [hzlabel]
      exact closed_globally_aux K hK b (coal A) _ hf
  | «until» b A f g ihf ihg =>
      have hc := hK.children _ hf
      have hx := ihf s hs hc.1
      have hy := ihg (build f s).store hx hc.2
      let x := build f s
      let y := build g x.store
      let hn : refsBelow y.store.next (.until b A x.root y.root : Node P C Ref) :=
        ⟨Nat.lt_of_lt_of_le x.root_bound y.grows, y.root_bound⟩
      let z := pushNode y.store (.until b A x.root y.root) hn
      have hm : meaning coal (storeLabel coal y.store) (.until b A x.root y.root) =
          Form.until b (coal A) (syntaxMeaning coal f) (syntaxMeaning coal g) := by
        change Form.until b (coal A)
          (storeLabel coal (build g (build f s).store).store (build f s).root)
          (storeLabel coal (build g (build f s).store).store (build g (build f s).store).root) = _
        rw [build_label_old coal g _ _ (build f s).root_bound, build_label_root, build_label_root]
      have hzlabel := (pushNode_label_input coal y.store _ hn).trans hm
      have hz : LabelsIn coal K z.store :=
        pushNode_labelsIn coal K hK y.store _ hn hy (hm.symm ▸ hf)
      change LabelsIn coal K (addAuxiliary z b A).store
      apply addAuxiliary_labelsIn coal K hK z b A hz rfl
      rw [hzlabel]
      exact closed_until_aux K hK b (coal A) _ _ hf

theorem compiled_label_in_closure {P C Agt : Type} (coal : C → Agt → Prop)
    (f : Syntax P C) (q : ProgramState (compileProgram f)) :
    DeclarativeClosure (syntaxMeaning coal f) (programLabel coal (compileProgram f) q) := by
  intro K hK hf
  have hs : LabelsIn coal K (emptyStore P C) := by
    intro r hr
    simp [emptyStore] at hr
  exact build_labelsIn coal K hK f (emptyStore P C) hs hf (stateRef q) q.1.isLt

#print axioms build_labelsIn
#print axioms compiled_label_in_closure

/-- The compiled occurrence labels now land in the thesis's finite closure. -/
def compiledProjection {P C Agt : Type} (coal : C → Agt → Prop)
    (f : Syntax P C) (q : ProgramState (compileProgram f)) :
    FormulaState (syntaxMeaning coal f) :=
  ⟨programLabel coal (compileProgram f) q, compiled_label_in_closure coal f q⟩

theorem mapAtom_compose {Q R T Agt : Type} (m : Q → R) (n : R → T)
    (d : PosBool (StrategicAtom Q Agt)) :
    mapPosBool (mapAtom n) (mapPosBool (mapAtom m) d) =
      mapPosBool (mapAtom (fun q => n (m q))) d := by
  induction d with
  | top => rfl
  | bot => rfl
  | var a => cases a <;> rfl
  | and a b iha ihb => simp only [mapPosBool, iha, ihb]
  | or a b iha ihb => simp only [mapPosBool, iha, ihb]

theorem compiledProjection_transition {P C Agt : Type} (coal : C → Agt → Prop)
    (flip : C → C) (hflip : ∀ A, coal (flip A) = complement (coal A))
    (f : Syntax P C) (q : ProgramState (compileProgram f)) (sigma : P → Prop) :
    mapPosBool (mapAtom (compiledProjection coal f))
      ((programACG coal flip (compileProgram f)).delta q sigma) =
      (formulaAutomaton (syntaxMeaning coal f)).delta (compiledProjection coal f q) sigma := by
  have he : (fun q => formulaTarget (syntaxMeaning coal f)
      (programLabel coal (compileProgram f) q)) = compiledProjection coal f := by
    funext q
    apply Subtype.ext
    simp only [formulaTarget, dif_pos (compiled_label_in_closure coal f q), compiledProjection]
  have ht := congrArg (mapPosBool (mapAtom (formulaTarget (syntaxMeaning coal f))))
    (programACG_transition coal flip hflip (compileProgram f) q sigma)
  rw [mapAtom_compose, he] at ht
  exact ht

theorem compiled_run_to_closure {P C Agt S : Type}
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (f : Syntax P C) (G : CGS P Agt S) (q : ProgramState (compileProgram f)) (s : S)
    (h : AcceptsCGSByRunFrom G (programACG coal flip (compileProgram f)) q s) :
    AcceptsCGSByRunFrom G (formulaAutomaton (syntaxMeaning coal f))
      (compiledProjection coal f q) s :=
  accepts_map G _ _ (compiledProjection coal f)
    (compiledProjection_transition coal flip hflip f)
    (fun i hi => (programACG_buchi coal flip (compileProgram f) i).mp hi) q s h

/-- Soundness of the new occurrence constructor follows from the already
verified finite formula automaton, without changing ATL semantics. -/
theorem compiled_run_sound {P C Agt S : Type} [Finite Agt]
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (f : Syntax P C) (G : CGS P Agt S) (s : S)
    (h : AcceptsCGSByRunFrom G (programACG coal flip (compileProgram f))
      (programACG coal flip (compileProgram f)).q0 s) :
    Holds G s (syntaxMeaning coal f) := by
  have hp := compiled_run_to_closure coal flip hflip f G _ s h
  have hs := (formulaAutomaton_correct G (syntaxMeaning coal f) _ s).mp hp
  change Holds G s (programLabel coal (compileProgram f)
    (programACG coal flip (compileProgram f)).q0) at hs
  rw [programACG_initial] at hs
  exact hs

#print axioms compiledProjection_transition
#print axioms compiled_run_to_closure
#print axioms compiled_run_sound

namespace OccurrenceLift

structure Node {Q R S : Type} (m : Q → R) (r : ACGRun R S) where
  state : Q
  path : List Nat
  valid : r.nodes path
  mapped : (r.label path).1 = m state

def label {Q R S : Type} {m : Q → R} {r : ACGRun R S}
    (x : Node m r) : Q × S := (x.state, (r.label x.path).2)

structure Family {P Agt S Q R : Type} (G : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (m : Q → R) (r : ACGRun R S) (x : Node m r) where
  arity : Nat
  child : Fin arity → Node m r
  step : ∀ i, ∃ j, (child i).path = x.path ++ [j]
  coverage : evalPosBool (acgAtomCoverage G (fun z => ∃ i, label (child i) = z)
    (r.label x.path).2) (M.delta x.state (G.labeling (r.label x.path).2))

theorem family_exists {P Agt S Q R : Type} [Finite Agt] (G : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (N : ACG (P → Prop) Agt R) (m : Q → R)
    (hd : ∀ q sigma, mapPosBool (mapAtom m) (M.delta q sigma) = N.delta (m q) sigma)
    (r : ACGRun R S)
    (hv : ∀ path, r.nodes path → ∃ H,
      evalPosBool H (N.delta (r.label path).1 (G.labeling (r.label path).2)) ∧
      ∀ a, H a → acgAtomCoverage G (runChildLabels r path) (r.label path).2 a)
    (x : Node m r) : Nonempty (Family G M m r x) := by
  classical
  have hN := (covered_model_iff _ _).mp (hv x.path x.valid)
  rw [x.mapped, ← hd] at hN
  have hM := (eval_coverage_map G (runChildLabels r x.path)
    (r.label x.path).2 m (M.delta x.state (G.labeling (r.label x.path).2))).mp hN
  obtain ⟨zs, hz, hzs⟩ := ACGHistoryRun.transition_finite_labels G _ _ _ hM
  have witnesses (i : Fin zs.length) :
      ∃ j, r.nodes (x.path ++ [j]) ∧
        r.label (x.path ++ [j]) = (m (zs.get i).1, (zs.get i).2) :=
    hz (zs.get i) (List.get_mem zs i)
  let idx (i : Fin zs.length) := Classical.choose (witnesses i)
  have hi (i : Fin zs.length) := Classical.choose_spec (witnesses i)
  let child (i : Fin zs.length) : Node m r :=
    ⟨(zs.get i).1, x.path ++ [idx i], (hi i).1, congrArg Prod.fst (hi i).2⟩
  have hl (i : Fin zs.length) : label (child i) = zs.get i := by
    apply Prod.ext
    · rfl
    · change (r.label (x.path ++ [idx i])).2 = (zs.get i).2
      exact congrArg Prod.snd (hi i).2
  refine ⟨⟨zs.length, child, fun i => ⟨idx i, rfl⟩, ?_⟩⟩
  apply evalPosBool_mono (fun a ha => ACGRunOps.coverage_mono G _ _ ?_
    (r.label x.path).2 a ha) _ hzs
  intro z hz
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hz
  exact ⟨i, (hl i).trans hi⟩

/-- Lift an accepting run through a transition-preserving map. Occurrences
may duplicate formula labels; children are selected per lifted node.
The construction uses finite successor support, not a global section of m. -/
theorem accepts_lift {P Agt S Q R : Type} [Finite Agt] (G : CGS P Agt S)
    (M : ACG (P → Prop) Agt Q) (N : ACG (P → Prop) Agt R) (m : Q → R)
    (hd : ∀ q sigma, mapPosBool (mapAtom m) (M.delta q sigma) = N.delta (m q) sigma)
    (hB : ∀ q, N.B (m q) → M.B q) (q : Q) (s : S)
    (h : AcceptsCGSByRunFrom G N (m q) s) :
    AcceptsCGSByRunFrom G M q s := by
  classical
  obtain ⟨r, hv, ha⟩ := h
  let initial : Node m r := ⟨q, [], r.root, congrArg Prod.fst hv.1⟩
  let family (x : Node m r) : Family G M m r x :=
    Classical.choice (family_exists G M N m hd r hv.2 x)
  let arity := fun x => (family x).arity
  let next := fun x i => (family x).child i
  let tree := FiniteUnfold.tree arity next label initial
  refine ⟨tree, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change (q, (r.label []).2) = (q, s)
      rw [hv.1]
    · intro path hp
      obtain ⟨x, hx⟩ := hp
      have hl := FiniteUnfold.label_at arity next label initial path x hx
      rw [hl]
      refine ⟨acgAtomCoverage G (runChildLabels tree path) (r.label x.path).2, ?_,
        fun a ha => ha⟩
      apply evalPosBool_mono (fun a ha => ACGRunOps.coverage_mono G _ _ ?_
        (r.label x.path).2 a ha) _ (family x).coverage
      intro z hz
      exact (FiniteUnfold.child_labels arity next label initial path x hx z).mpr hz
  · intro b hb
    let x := FiniteUnfold.branchState arity next label initial b hb
    have hx (n : Nat) := FiniteUnfold.branchState_spec arity next label initial b hb n
    have hroot : x 0 = initial :=
      FiniteUnfold.branchState_root arity next label initial b hb
    have hstep (n : Nat) : ∃ i : Fin (arity (x n)), x (n + 1) = next (x n) i :=
      FiniteUnfold.branchState_step arity next label initial b hb n
    have hb' : RunBranch r (fun n => (x n).path) := by
      refine ⟨?_, fun n => (x n).valid, ?_⟩
      · change (x 0).path = []
        rw [hroot]
      · intro n
        obtain ⟨i, hi⟩ := hstep n
        change ∃ j, (x (n + 1)).path = (x n).path ++ [j]
        rw [hi]
        exact (family (x n)).step i
    intro n
    obtain ⟨j, hj, hNj⟩ := ha (fun n => (x n).path) hb' n
    refine ⟨j, hj, ?_⟩
    have hl := FiniteUnfold.label_at arity next label initial (b j) (x j) (hx j)
    change M.B (tree.label (b j)).1
    rw [hl]
    apply hB
    change N.B (m (x j).state)
    rw [← (x j).mapped]
    exact hNj

end OccurrenceLift

theorem closure_run_to_compiled {P C Agt S : Type} [Finite Agt]
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (f : Syntax P C) (G : CGS P Agt S)
    (q : ProgramState (compileProgram f)) (s : S)
    (h : AcceptsCGSByRunFrom G (formulaAutomaton (syntaxMeaning coal f))
      (compiledProjection coal f q) s) :
    AcceptsCGSByRunFrom G (programACG coal flip (compileProgram f)) q s :=
  OccurrenceLift.accepts_lift G _ _ (compiledProjection coal f)
    (compiledProjection_transition coal flip hflip f)
    (fun i hi => (programACG_buchi coal flip (compileProgram f) i).mpr hi) q s h

theorem compiled_closure_run_iff {P C Agt S : Type} [Finite Agt]
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (f : Syntax P C) (G : CGS P Agt S)
    (q : ProgramState (compileProgram f)) (s : S) :
    AcceptsCGSByRunFrom G (programACG coal flip (compileProgram f)) q s ↔
      AcceptsCGSByRunFrom G (formulaAutomaton (syntaxMeaning coal f))
        (compiledProjection coal f q) s :=
  ⟨compiled_run_to_closure coal flip hflip f G q s,
    closure_run_to_compiled coal flip hflip f G q s⟩

theorem compiled_run_correct {P C Agt S : Type} [Finite Agt]
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (f : Syntax P C) (G : CGS P Agt S) (s : S) :
    AcceptsCGSByRunFrom G (programACG coal flip (compileProgram f))
      (programACG coal flip (compileProgram f)).q0 s ↔
      Holds G s (syntaxMeaning coal f) := by
  rw [compiled_closure_run_iff coal flip hflip f G _ s,
    formulaAutomaton_correct]
  change Holds G s (programLabel coal (compileProgram f)
    (programACG coal flip (compileProgram f)).q0) ↔ _
  rw [programACG_initial]

#print axioms OccurrenceLift.family_exists
#print axioms OccurrenceLift.accepts_lift
#print axioms closure_run_to_compiled
#print axioms compiled_closure_run_iff
#print axioms compiled_run_correct


/-- General ATL input syntax with executable coalition codes. Negation is
unrestricted; normalization is performed by the compiler front end. -/
inductive Input (P C : Type)
  | top : Input P C
  | bot : Input P C
  | prop : P → Input P C
  | neg : Input P C → Input P C
  | or : Input P C → Input P C → Input P C
  | ax : C → Input P C → Input P C
  | ag : C → Input P C → Input P C
  | au : C → Input P C → Input P C → Input P C

def inputMeaning {P C Agt : Type} (coal : C → Agt → Prop) :
    Input P C → ATLForm P Agt
  | .top => .top
  | .bot => .bot
  | .prop p => .prop p
  | .neg f => .neg (inputMeaning coal f)
  | .or f g => .or (inputMeaning coal f) (inputMeaning coal g)
  | .ax A f => .ax (coal A) (inputMeaning coal f)
  | .ag A f => .ag (coal A) (inputMeaning coal f)
  | .au A f g => .au (coal A) (inputMeaning coal f) (inputMeaning coal g)

def normalizeInput {P C : Type} : Input P C → Bool → Syntax P C
  | .top, b => .truth (!b)
  | .bot, b => .truth b
  | .prop p, b => .lit b p
  | .neg f, b => normalizeInput f (!b)
  | .or f g, b =>
      if b then .conj (normalizeInput f true) (normalizeInput g true)
      else .disj (normalizeInput f false) (normalizeInput g false)
  | .ax A f, b => .next b A (normalizeInput f false)
  | .ag A f, b => .globally b A (normalizeInput f false)
  | .au A f g, b => .until b A (normalizeInput f false) (normalizeInput g false)

/-- Exact agreement with the normalizer whose ATL semantics is already proved. -/
theorem normalizeInput_meaning {P C Agt : Type} (coal : C → Agt → Prop)
    (f : Input P C) (b : Bool) :
    syntaxMeaning coal (normalizeInput f b) = normalize (inputMeaning coal f) b := by
  induction f generalizing b with
  | top => rfl
  | bot => rfl
  | prop p => rfl
  | neg f ih => exact ih (!b)
  | or f g ihf ihg => cases b <;> simp [normalizeInput, inputMeaning, normalize, syntaxMeaning, ihf, ihg]
  | ax A f ih => simp only [normalizeInput, inputMeaning, normalize, syntaxMeaning, ih]
  | ag A f ih => simp only [normalizeInput, inputMeaning, normalize, syntaxMeaning, ih]
  | au A f g ihf ihg =>
      simp only [normalizeInput, inputMeaning, normalize, syntaxMeaning, ihf, ihg]

def inputNodeCount {P C : Type} : Input P C → Nat
  | .top | .bot | .prop _ => 1
  | .neg f | .ax _ f | .ag _ f => 1 + inputNodeCount f
  | .or f g | .au _ f g => 1 + inputNodeCount f + inputNodeCount g

theorem inputMeaning_size {P C Agt : Type} (coal : C → Agt → Prop) (f : Input P C) :
    inputSize (inputMeaning coal f) = inputNodeCount f := by
  induction f <;> simp_all [inputMeaning, inputSize, inputNodeCount]

theorem syntaxMeaning_size {P C Agt : Type} (coal : C → Agt → Prop) (f : Syntax P C) :
    nodeCount (syntaxMeaning coal f) = syntaxSize f := by
  induction f <;> simp_all [syntaxMeaning, nodeCount, syntaxSize]

theorem normalizeInput_size {P C : Type} (f : Input P C) (b : Bool) :
    syntaxSize (normalizeInput f b) ≤ inputNodeCount f := by
  let coal : C → Unit → Prop := fun _ _ => False
  have h := normalize_size_le (inputMeaning coal f) b
  rw [← normalizeInput_meaning coal f b, syntaxMeaning_size, inputMeaning_size] at h
  exact h

def compileInput {P C : Type} (f : Input P C) : Program P C :=
  compileProgram (normalizeInput f false)

theorem input_run_correct {P C Agt S : Type} [Finite Agt]
    (coal : C → Agt → Prop) (flip : C → C)
    (hflip : ∀ A, coal (flip A) = complement (coal A))
    (f : Input P C) (G : CGS P Agt S) (s : S) :
    AcceptsCGSByRunFrom G (programACG coal flip (compileInput f))
      (programACG coal flip (compileInput f)).q0 s ↔
      models G s (inputMeaning coal f) := by
  change AcceptsCGSByRunFrom G (programACG coal flip (compileProgram (normalizeInput f false)))
      (programACG coal flip (compileProgram (normalizeInput f false))).q0 s ↔ _
  rw [compiled_run_correct coal flip hflip, normalizeInput_meaning, normalize_correct]
  rfl

/-- Output state count, including normalization; still not a runtime theorem. -/
theorem compileInput_linear_states {P C : Type} (f : Input P C) :
    2 * (compileInput f).store.next ≤ 4 * inputNodeCount f := by
  exact (build_linear_states (normalizeInput f false)).trans
    (Nat.mul_le_mul_left 4 (normalizeInput_size f false))

/-- Boolean membership codes. This interface is executable; it is not yet a
word-packed implementation or a constant-time cost claim. -/
abbrev CoalitionCode (Agt : Type) := Agt → Bool

def decodeCoal {Agt : Type} (A : CoalitionCode Agt) : Agt → Prop :=
  fun a => A a = true

def flipCoal {Agt : Type} (A : CoalitionCode Agt) : CoalitionCode Agt :=
  fun a => !(A a)

theorem flipCoal_correct {Agt : Type} (A : CoalitionCode Agt) :
    decodeCoal (flipCoal A) = complement (decodeCoal A) := by
  funext a
  cases h : A a <;> simp [decodeCoal, flipCoal, complement, h]

theorem coalitionCode_finite {Agt : Type} [Finite Agt] : Finite (CoalitionCode Agt) := by
  infer_instance

/-- Encode an abstract mathematical ATL formula, given a coalition encoder. -/
def encodeInput {P C Agt : Type} (enc : (Agt → Prop) → C) :
    ATLForm P Agt → Input P C
  | .top => .top
  | .bot => .bot
  | .prop p => .prop p
  | .neg f => .neg (encodeInput enc f)
  | .or f g => .or (encodeInput enc f) (encodeInput enc g)
  | .ax A f => .ax (enc A) (encodeInput enc f)
  | .ag A f => .ag (enc A) (encodeInput enc f)
  | .au A f g => .au (enc A) (encodeInput enc f) (encodeInput enc g)

theorem encodeInput_meaning {P C Agt : Type} (coal : C → Agt → Prop)
    (enc : (Agt → Prop) → C) (he : ∀ A, coal (enc A) = A) (f : ATLForm P Agt) :
    inputMeaning coal (encodeInput enc f) = f := by
  induction f <;> simp_all [inputMeaning, encodeInput]

open Classical in
/-- Logical representability of Prop-valued coalitions. This classical bridge
is not used to claim an executable decision procedure for arbitrary Prop. -/
noncomputable def encodeCoal {Agt : Type} (A : Agt → Prop) : CoalitionCode Agt :=
  fun a => decide (A a)

theorem encodeCoal_correct {Agt : Type} (A : Agt → Prop) :
    decodeCoal (encodeCoal A) = A := by
  classical
  funext a
  simp [decodeCoal, encodeCoal]

theorem boolean_input_run_correct {P Agt S : Type} [Finite Agt]
    (f : Input P (CoalitionCode Agt)) (G : CGS P Agt S) (s : S) :
    AcceptsCGSByRunFrom G (programACG decodeCoal flipCoal (compileInput f))
      (programACG decodeCoal flipCoal (compileInput f)).q0 s ↔
      models G s (inputMeaning decodeCoal f) :=
  input_run_correct decodeCoal flipCoal flipCoal_correct f G s

/-- Every mathematical ATL formula is represented faithfully by the coded
front end. Actual executable inputs supply coalition codes directly. -/
theorem atl_encoded_run_correct {P Agt S : Type} [Finite Agt]
    (f : ATLForm P Agt) (G : CGS P Agt S) (s : S) :
    AcceptsCGSByRunFrom G
      (programACG decodeCoal flipCoal (compileInput (encodeInput encodeCoal f)))
      (programACG decodeCoal flipCoal (compileInput (encodeInput encodeCoal f))).q0 s ↔
      models G s f := by
  rw [boolean_input_run_correct, encodeInput_meaning decodeCoal encodeCoal encodeCoal_correct]

#print axioms normalizeInput_meaning
#print axioms normalizeInput_size
#print axioms input_run_correct
#print axioms compileInput_linear_states
#print axioms flipCoal_correct
#print axioms coalitionCode_finite
#print axioms encodeInput_meaning
#print axioms encodeCoal_correct
#print axioms boolean_input_run_correct
#print axioms atl_encoded_run_correct

theorem boolean_input_accepts_iff {P Agt S : Type} [Finite Agt]
    (f : Input P (CoalitionCode Agt)) (G : CGS P Agt S) :
    AcceptsCGS G (programACG decodeCoal flipCoal (compileInput f)) ↔
      models G G.s0 (inputMeaning decodeCoal f) :=
  (acg_positional_iff_run_from G _ _ G.s0).trans (boolean_input_run_correct f G G.s0)

theorem atl_encoded_accepts_iff {P Agt S : Type} [Finite Agt]
    (f : ATLForm P Agt) (G : CGS P Agt S) :
    AcceptsCGS G
      (programACG decodeCoal flipCoal (compileInput (encodeInput encodeCoal f))) ↔
      models G G.s0 f :=
  (acg_positional_iff_run_from G _ _ G.s0).trans (atl_encoded_run_correct f G G.s0)

theorem encodeInput_size {P C Agt : Type} (enc : (Agt → Prop) → C) (f : ATLForm P Agt) :
    inputNodeCount (encodeInput enc f) = inputSize f := by
  induction f <;> simp_all [encodeInput, inputNodeCount, inputSize]

theorem atl_encoded_linear_states {P Agt : Type} (f : ATLForm P Agt) :
    2 * (compileInput (encodeInput encodeCoal f)).store.next ≤ 4 * inputSize f := by
  simpa only [encodeInput_size] using compileInput_linear_states (encodeInput encodeCoal f)

#print axioms boolean_input_accepts_iff
#print axioms atl_encoded_accepts_iff
#print axioms atl_encoded_linear_states


/-- Materialized symbolic output for one signed state. Coalition codes,
propositions and references are retained as data; letters are not enumerated. -/
structure Entry (P C : Type) where
  state : Ref
  transition : Schema P C Ref
  accepting : Bool

def emitEntry {P C : Type} (flip : C → C) (i : Nat) (b : Bool)
    (n : Node P C Ref) : Entry P C where
  state := ⟨i, b⟩
  transition := emit flip negRef ⟨i, b⟩ (signedNode b n)
  accepting := acceptingBit (signedNode b n)

/-- One traversal of the newest-first rows. next is the cached counter,
so allocation identifiers are recovered without computing list lengths
or looking up children. Each row emits both signs by cons. -/
def emitRows {P C : Type} (flip : C → C) :
    Nat → List (Node P C Ref) → List (Entry P C)
  | _, [] => []
  | next, n :: rows =>
      emitEntry flip (next - 1) false n ::
      emitEntry flip (next - 1) true n ::
      emitRows flip (next - 1) rows

def programTable {P C : Type} (flip : C → C) (p : Program P C) : List (Entry P C) :=
  emitRows flip p.store.next p.store.rows

theorem emitRows_length {P C : Type} (flip : C → C) (next : Nat)
    (rows : List (Node P C Ref)) : (emitRows flip next rows).length = 2 * rows.length := by
  induction rows generalizing next <;> simp_all [emitRows] <;> omega

theorem emitRows_contains {P C : Type} (flip : C → C)
    (rows : List (Node P C Ref)) (i : Nat) (n : Node P C Ref)
    (h : lookupRow rows i = some n) (b : Bool) :
    emitEntry flip i b n ∈ emitRows flip rows.length rows := by
  induction rows with
  | nil => simp [lookupRow] at h
  | cons m rows ih =>
      by_cases hi : i = rows.length
      · have he : m = n := by simpa [lookupRow, hi] using h
        subst n
        cases b <;> simp [emitRows, hi]
      · have ht : lookupRow rows i = some n := by simpa [lookupRow, hi] using h
        have hm := ih ht
        simp only [List.length_cons, emitRows, Nat.add_sub_cancel, List.mem_cons]
        exact Or.inr (Or.inr hm)

theorem emitRows_members {P C : Type} (flip : C → C)
    (rows : List (Node P C Ref)) (e : Entry P C)
    (h : e ∈ emitRows flip rows.length rows) :
    ∃ i n b, lookupRow rows i = some n ∧ e = emitEntry flip i b n := by
  induction rows with
  | nil => simp [emitRows] at h
  | cons m rows ih =>
      simp only [List.length_cons, emitRows, Nat.add_sub_cancel, List.mem_cons] at h
      rcases h with rfl | rfl | ht
      · exact ⟨rows.length, m, false, by simp [lookupRow], rfl⟩
      · exact ⟨rows.length, m, true, by simp [lookupRow], rfl⟩
      · obtain ⟨i, n, b, hn, he⟩ := ih ht
        have hb := lookupRow_bound rows i n hn
        have hi : i ≠ rows.length := by omega
        exact ⟨i, n, b, by simpa [lookupRow, hi] using hn, he⟩

/-- Every materialized record comes from the row assigned to its identifier. -/
theorem programTable_members {P C : Type} (flip : C → C) (p : Program P C)
    (e : Entry P C) (he : e ∈ programTable flip p) :
    ∃ i n b, lookupRow p.store.rows i = some n ∧ e = emitEntry flip i b n := by
  apply emitRows_members flip p.store.rows e
  simpa only [programTable, p.store.size_ok] using he

theorem programTable_contains {P C : Type} (flip : C → C) (p : Program P C)
    (q : ProgramState p) :
    emitEntry flip q.1.val q.2 (baseNode p.store q.1.val) ∈ programTable flip p := by
  have h := emitRows_contains flip p.store.rows q.1.val _
    (baseNode_lookup p.store q.1.val q.1.isLt) q.2
  simpa only [programTable, p.store.size_ok] using h

theorem programTable_record_correct {P C : Type} (flip : C → C)
    (p : Program P C) (q : ProgramState p) :
    ∃ e ∈ programTable flip p, e.state = stateRef q ∧
      e.transition = programSchema flip p q ∧ e.accepting = programAccepting p q :=
  ⟨emitEntry flip q.1.val q.2 (baseNode p.store q.1.val),
    programTable_contains flip p q, rfl, rfl, rfl⟩


/-- Every table entry has valid destinations and the specified transition
and acceptance condition, for every mathematical input letter. -/
theorem programTable_all_correct {P C Agt : Type} (coal : C → Agt → Prop)
    (flip : C → C) (hflip : ∀ A, coal (flip A) = complement (coal A))
    (p : Program P C) (e : Entry P C) (he : e ∈ programTable flip p) (sigma : P → Prop) :
    e.state.index < p.store.next ∧ schemaBelow p.store.next e.transition ∧
      interpret coal (storeLabel coal p.store) sigma e.transition =
        deltaSpec (storeLabel coal p.store e.state) sigma ∧
      (e.accepting = true ↔ buchiSpec (storeLabel coal p.store e.state)) := by
  obtain ⟨i, n, b, hn, rfl⟩ := programTable_members flip p e he
  have hi : i < p.store.next := by
    have h := lookupRow_bound p.store.rows i n hn
    simpa only [p.store.size_ok] using h
  have hb := lookupRow_refsBelow p.store.rows p.wellFormed i n hn
  refine ⟨hi, ?_, ?_, ?_⟩
  · exact emit_below flip p.store.next ⟨i, b⟩ hi _
      (signedNode_refsBelow p.store.next b n (refsBelow_mono (Nat.le_of_lt hi) n hb))
  · exact store_emit_correct coal flip hflip p.store p.wellFormed ⟨i, b⟩ n hn sigma
  · exact store_accepting_correct coal p.store p.wellFormed ⟨i, b⟩ n hn


def tableSchemaSize {P C : Type} : List (Entry P C) → Nat
  | [] => 0
  | e :: es => schemaSize e.transition + tableSchemaSize es

theorem emitRows_schemaSize {P C : Type} (flip : C → C) (next : Nat)
    (rows : List (Node P C Ref)) :
    tableSchemaSize (emitRows flip next rows) ≤ 10 * rows.length := by
  induction rows generalizing next with
  | nil => simp [emitRows, tableSchemaSize]
  | cons n rows ih =>
      have h₀ := emit_size_le flip negRef (Ref.mk (next - 1) false) (signedNode false n)
      have h₁ := emit_size_le flip negRef (Ref.mk (next - 1) true) (signedNode true n)
      have ht := ih (next - 1)
      simp only [emitRows, tableSchemaSize, emitEntry, List.length_cons]
      omega

theorem programTable_length {P C : Type} (flip : C → C) (p : Program P C) :
    (programTable flip p).length = 2 * p.store.next := by
  simp only [programTable, emitRows_length, p.store.size_ok]

theorem compileInput_table_size {P C : Type} (flip : C → C) (f : Input P C) :
    (programTable flip (compileInput f)).length ≤ 4 * inputNodeCount f ∧
      tableSchemaSize (programTable flip (compileInput f)) ≤ 20 * inputNodeCount f := by
  have hn := compileInput_linear_states f
  constructor
  · simpa only [programTable_length] using hn
  · have h := emitRows_schemaSize flip (compileInput f).store.next (compileInput f).store.rows
    rw [(compileInput f).store.size_ok] at h
    change tableSchemaSize (programTable flip (compileInput f)) ≤ _ at h
    omega

#print axioms emitRows_length
#print axioms emitRows_contains
#print axioms emitRows_members
#print axioms programTable_record_correct
#print axioms programTable_all_correct
#print axioms emitRows_schemaSize
#print axioms programTable_length
#print axioms compileInput_table_size


/-! Abstract compilation cost model.
A unit is one bounded record operation: a syntax-constructor visit,
allocation of one pair, inspection of an output-list constructor, or
emission of one constant-size signed entry. Coalition complement is
charged separately by flipCost. Input symbols and codes are handles,
and index arithmetic uses word operations. Proof fields and mathematical
interpretation/run constructions are outside the executable algorithm.
These are abstract costs, not wall-clock timings or a Lean backend theorem. -/

def flipWork {P C : Type} (flipCost : C → Nat) : Node P C Ref → Nat
  | .next true A _ | .globally true A _ | .until true A _ _ => flipCost A
  | _ => 0

theorem flipWork_le {P C : Type} (flipCost : C → Nat) (k : Nat)
    (hk : ∀ A, flipCost A ≤ k) (n : Node P C Ref) : flipWork flipCost n ≤ k := by
  cases n with
  | truth b => exact Nat.zero_le _
  | lit b p => exact Nat.zero_le _
  | conj f g => exact Nat.zero_le _
  | disj f g => exact Nat.zero_le _
  | next b A f => cases b <;> simp [flipWork, hk]
  | globally b A f => cases b <;> simp [flipWork, hk]
  | «until» b A f g => cases b <;> simp [flipWork, hk]

def normalizeTimed {P C : Type} : Input P C → Bool → Syntax P C × Nat
  | .top, b => (.truth (!b), 1)
  | .bot, b => (.truth b, 1)
  | .prop p, b => (.lit b p, 1)
  | .neg f, b =>
      let x := normalizeTimed f (!b)
      (x.1, x.2 + 1)
  | .or f g, b =>
      let x := normalizeTimed f b
      let y := normalizeTimed g b
      (if b then .conj x.1 y.1 else .disj x.1 y.1, x.2 + y.2 + 1)
  | .ax A f, b =>
      let x := normalizeTimed f false
      (.next b A x.1, x.2 + 1)
  | .ag A f, b =>
      let x := normalizeTimed f false
      (.globally b A x.1, x.2 + 1)
  | .au A f g, b =>
      let x := normalizeTimed f false
      let y := normalizeTimed g false
      (.until b A x.1 y.1, x.2 + y.2 + 1)

theorem normalizeTimed_value {P C : Type} (f : Input P C) (b : Bool) :
    (normalizeTimed f b).1 = normalizeInput f b := by
  induction f generalizing b <;> cases b <;> simp_all [normalizeTimed, normalizeInput]

theorem normalizeTimed_cost {P C : Type} (f : Input P C) (b : Bool) :
    (normalizeTimed f b).2 = inputNodeCount f := by
  induction f generalizing b <;> cases b <;> simp_all [normalizeTimed, inputNodeCount] <;> omega

/-- Each constructor visit costs one; each allocated pair costs one more. -/
def buildTimed {P C : Type} : Syntax P C → (s : Store P C) → Built P C s.next × Nat
  | .truth b, s => (pushNode s (.truth b) trivial, 2)
  | .lit b p, s => (pushNode s (.lit b p) trivial, 2)
  | .conj f g, s => by
      let tx := buildTimed f s
      let x := tx.1
      let ty := buildTimed g x.store
      let y := ty.1
      let z := pushNode y.store (.conj x.root y.root) ⟨Nat.lt_of_lt_of_le x.root_bound y.grows, y.root_bound⟩
      exact (rebase (Nat.le_trans x.grows y.grows) z,
        tx.2 + ty.2 + 2)
  | .disj f g, s => by
      let tx := buildTimed f s
      let x := tx.1
      let ty := buildTimed g x.store
      let y := ty.1
      let z := pushNode y.store (.disj x.root y.root) ⟨Nat.lt_of_lt_of_le x.root_bound y.grows, y.root_bound⟩
      exact (rebase (Nat.le_trans x.grows y.grows) z,
        tx.2 + ty.2 + 2)
  | .next b A f, s => by
      let tx := buildTimed f s
      let x := tx.1
      let z := pushNode x.store (.next b A x.root) x.root_bound
      exact (rebase x.grows z,
        tx.2 + 2)
  | .globally b A f, s => by
      let tx := buildTimed f s
      let x := tx.1
      let z := pushNode x.store (.globally b A x.root) x.root_bound
      exact (rebase x.grows (addAuxiliary z b A),
        tx.2 + 3)
  | .until b A f g, s => by
      let tx := buildTimed f s
      let x := tx.1
      let ty := buildTimed g x.store
      let y := ty.1
      let z := pushNode y.store (.until b A x.root y.root) ⟨Nat.lt_of_lt_of_le x.root_bound y.grows, y.root_bound⟩
      exact (rebase (Nat.le_trans x.grows y.grows) (addAuxiliary z b A),
        tx.2 + ty.2 + 3)

theorem buildTimed_value {P C : Type} (f : Syntax P C) (s : Store P C) :
    (buildTimed f s).1 = build f s := by
  induction f generalizing s with
  | truth b =>
      simp_all [buildTimed, build, rebase, pushNode, addAuxiliary]
  | lit b p =>
      simp_all [buildTimed, build, rebase, pushNode, addAuxiliary]
  | conj f g ihf ihg =>
      simp_all [buildTimed, build, rebase, pushNode, addAuxiliary]
      have hs : (buildTimed f s).1.store = (build f s).store :=
        congrArg (fun z : Built P C s.next => z.store) (ihf s)
      erw [hs] <;> simp
  | disj f g ihf ihg =>
      simp_all [buildTimed, build, rebase, pushNode, addAuxiliary]
      have hs : (buildTimed f s).1.store = (build f s).store :=
        congrArg (fun z : Built P C s.next => z.store) (ihf s)
      erw [hs] <;> simp
  | next b A f ihf =>
      simp_all [buildTimed, build, rebase, pushNode, addAuxiliary]
  | globally b A f ihf =>
      simp_all [buildTimed, build, rebase, pushNode, addAuxiliary]
  | «until» b A f g ihf ihg =>
      simp_all [buildTimed, build, rebase, pushNode, addAuxiliary]
      have hs : (buildTimed f s).1.store = (build f s).store :=
        congrArg (fun z : Built P C s.next => z.store) (ihf s)
      erw [hs] <;> simp

theorem buildTimed_cost {P C : Type} (f : Syntax P C) (s : Store P C) :
    (buildTimed f s).2 = 2 * syntaxSize f + temporalCount f := by
  induction f generalizing s <;>
    simp_all [buildTimed, syntaxSize, temporalCount] <;> omega

/-- One list inspection and two bounded emissions per nonempty row.
Only the actually used coalition complements incur flipCost. -/
def emitTimed {P C : Type} (flip : C → C) (flipCost : C → Nat) :
    Nat → List (Node P C Ref) → List (Entry P C) × Nat
  | _, [] => ([], 1)
  | next, n :: rows =>
      let t := emitTimed flip flipCost (next - 1) rows
      (emitEntry flip (next - 1) false n :: emitEntry flip (next - 1) true n :: t.1,
        t.2 + 3 + flipWork flipCost (signedNode false n) +
          flipWork flipCost (signedNode true n))

theorem emitTimed_value {P C : Type} (flip : C → C) (flipCost : C → Nat)
    (next : Nat) (rows : List (Node P C Ref)) :
    (emitTimed flip flipCost next rows).1 = emitRows flip next rows := by
  induction rows generalizing next <;> simp_all [emitTimed, emitRows]

theorem emitTimed_cost_le {P C : Type} (flip : C → C) (flipCost : C → Nat)
    (k : Nat) (hk : ∀ A, flipCost A ≤ k) (next : Nat)
    (rows : List (Node P C Ref)) :
    (emitTimed flip flipCost next rows).2 ≤ (3 + 2 * k) * rows.length + 1 := by
  induction rows generalizing next with
  | nil => simp [emitTimed]
  | cons n rows ih =>
      have ht := ih (next - 1)
      have h₀ := flipWork_le flipCost k hk (signedNode false n)
      have h₁ := flipWork_le flipCost k hk (signedNode true n)
      simp only [emitTimed, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- The instrumented pipeline computes each phase once, sharing its result.
The output retains the initial reference and the complete symbolic table.
One unit covers the fixed setup/final output record. -/
def compileTimed {P C : Type} (flip : C → C) (flipCost : C → Nat) (f : Input P C) :
    (Ref × List (Entry P C)) × Nat :=
  let n := normalizeTimed f false
  let b := buildTimed n.1 (emptyStore P C)
  let e := emitTimed flip flipCost b.1.store.next b.1.store.rows
  ((b.1.root, e.1), 1 + n.2 + b.2 + e.2)

theorem compileTimed_value {P C : Type} (flip : C → C) (flipCost : C → Nat)
    (f : Input P C) :
    (compileTimed flip flipCost f).1 =
      ((compileInput f).root, programTable flip (compileInput f)) := by
  simp only [compileTimed, normalizeTimed_value, buildTimed_value, emitTimed_value,
    compileInput, compileProgram, programTable]

theorem inputNodeCount_pos {P C : Type} (f : Input P C) : 1 ≤ inputNodeCount f := by
  cases f <;> simp [inputNodeCount] <;> omega

/-- A linear bound in the stated abstract record-operation model.
The constant depends on the uniform cost bound k for coalition complement. -/
theorem compileTimed_linear {P C : Type} (flip : C → C) (flipCost : C → Nat)
    (k : Nat) (hk : ∀ A, flipCost A ≤ k) (f : Input P C) :
    (compileTimed flip flipCost f).2 ≤ (12 + 4 * k) * inputNodeCount f := by
  have hn := normalizeInput_size f false
  have hp := temporalCount_le_size (normalizeInput f false)
  have hb := build_linear_states (normalizeInput f false)
  have he := emitTimed_cost_le flip flipCost k hk
    (build (normalizeInput f false) (emptyStore P C)).store.next
    (build (normalizeInput f false) (emptyStore P C)).store.rows
  rw [build_counter_exact] at he
  have hrows : (build (normalizeInput f false) (emptyStore P C)).store.next ≤
      2 * inputNodeCount f := by
    omega
  have hemul := Nat.mul_le_mul_left (3 + 2 * k) hrows
  have hpos := inputNodeCount_pos f
  simp only [compileTimed, normalizeTimed_cost, normalizeTimed_value,
    buildTimed_cost, buildTimed_value]
  simp only [Nat.add_mul, Nat.mul_assoc] at he hemul ⊢
  have ht : k * (2 * inputNodeCount f) = 2 * (k * inputNodeCount f) := by
    rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
  rw [ht] at hemul
  omega

#print axioms normalizeTimed_value
#print axioms normalizeTimed_cost
#print axioms buildTimed_value
#print axioms buildTimed_cost
#print axioms emitTimed_value
#print axioms emitTimed_cost_le
#print axioms compileTimed_value
#print axioms compileTimed_linear

end ATLExecutable
