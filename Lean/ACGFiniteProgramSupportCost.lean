import ACGFiniteSupportPreparationCost

/-!
Prepare programSupportList from the already compiled Program and a letter
callback. Lookup, bounded emission, evaluation, candidate construction and
minimality scans contribute to the counter. No completed transition/support
list is an input. The node lookup uses Store.next rather than recomputing list
length at every step; value equality with the original lookup is proved.

Prices for union/subset, letter/resolve and coalition complement are ABSTRACT
query charges. They are not bounds on a backend implementation. Fixed-size
constructor/Boolean/Nat operations use the stated unit-cost record model.
Compiling Program itself and supplying the CGS letter are outside this stage.
-/
namespace ACGFiniteProgramSupportCost

open ATLExecutable ACGExecutableTransition ACGMinimalSupports ACGFiniteEnumeration
open ACGFiniteSupportPreparationCost

variable {P CC R Q : Type}

structure Prices where
  union : Nat
  subset : Nat
  letter : Nat
  resolve : Nat
  flip : Nat

/-- Countdown lookup: remaining = length rows is the proved entry invariant.
The executable body does not call List.length. -/
def lookupTimed (i : Nat) : Nat → List (Node P CC Ref) → Option (Node P CC Ref) × Nat
  | _, [] => (none, 1)
  | 0, _ :: _ => (none, 1)
  | r + 1, x :: xs =>
      if i = r then (some x, 3)
      else
        let t := lookupTimed i r xs
        (t.1, t.2 + 4)

@[simp] theorem lookupTimed_value (i : Nat) (rows : List (Node P CC Ref)) :
    (lookupTimed i rows.length rows).1 = lookupRow rows i := by
  induction rows with
  | nil => rfl
  | cons x xs ih => by_cases h : i = xs.length <;> simp [lookupTimed, lookupRow, h, ih]

theorem lookupTimed_bound (i r : Nat) (rows : List (Node P CC Ref)) :
    (lookupTimed i r rows).2 ≤ 1 + 4 * rows.length := by
  induction rows generalizing r with
  | nil => simp [lookupTimed]
  | cons x xs ih =>
      cases r with
      | zero => simp [lookupTimed]
      | succ r =>
          have ht := ih r
          by_cases h : i = r <;>
            simp only [lookupTimed, h, if_true, if_false, List.length_cons,
              Nat.mul_add, Nat.mul_one] <;> omega

def programNodeTimed (p : Program P CC) (q : ProgramState p) : Node P CC Ref × Nat :=
  let n := lookupTimed q.1.val p.store.next p.store.rows
  (signedNode q.2 (n.1.getD (.truth false)), n.2 + 5)

@[simp] theorem programNodeTimed_value (p : Program P CC) (q : ProgramState p) :
    (programNodeTimed p q).1 = programNode p q := by
  simp only [programNodeTimed, ← p.store.size_ok, lookupTimed_value, programNode, baseNode]

theorem programNodeTimed_bound (p : Program P CC) (q : ProgramState p) :
    (programNodeTimed p q).2 ≤ 6 + 4 * p.store.next := by
  have h := lookupTimed_bound q.1.val p.store.next p.store.rows
  rw [p.store.size_ok] at h
  simp only [programNodeTimed]
  omega

/-- emit makes at most five schema nodes and at most one complement query.
The budget 12 includes reference negations and bounded constructor work. -/
def programSchemaTimed (kFlip : Nat) (flip : CC → CC)
    (p : Program P CC) (q : ProgramState p) : Schema P CC Ref × Nat :=
  let n := programNodeTimed p q
  (emit flip negRef (stateRef q) n.1, n.2 + 12 + kFlip)

@[simp] theorem programSchemaTimed_value (kFlip : Nat) (flip : CC → CC)
    (p : Program P CC) (q : ProgramState p) :
    (programSchemaTimed kFlip flip p q).1 = programSchema flip p q := by
  simp [programSchemaTimed, programSchema]

theorem programSchemaTimed_bound (kFlip : Nat) (flip : CC → CC)
    (p : Program P CC) (q : ProgramState p) :
    (programSchemaTimed kFlip flip p q).2 ≤ 18 + 4 * p.store.next + kFlip := by
  have h := programNodeTimed_bound p q
  simp only [programSchemaTimed]
  omega

/-- Structural evaluation; both recursive subtrees are evaluated once. -/
def evaluateTimed (kLetter kResolve : Nat) (resolve : R → Q) (letter : P → Bool) :
    Schema P CC R → PosBool (Atom CC Q) × Nat
  | .truth b => ((if b then .top else .bot), 2)
  | .test b a => ((if literalValue b (letter a) then .top else .bot), kLetter + 3)
  | .silent r => (.var (.silent (resolve r)), kResolve + 2)
  | .box r A => (.var (.box (resolve r) A), kResolve + 2)
  | .diamond r A => (.var (.diamond (resolve r) A), kResolve + 2)
  | .conj f g =>
      let a := evaluateTimed kLetter kResolve resolve letter f
      let b := evaluateTimed kLetter kResolve resolve letter g
      (.and a.1 b.1, a.2 + b.2 + 3)
  | .disj f g =>
      let a := evaluateTimed kLetter kResolve resolve letter f
      let b := evaluateTimed kLetter kResolve resolve letter g
      (.or a.1 b.1, a.2 + b.2 + 3)

@[simp] theorem evaluateTimed_value (kLetter kResolve : Nat) (resolve : R → Q)
    (letter : P → Bool) (d : Schema P CC R) :
    (evaluateTimed kLetter kResolve resolve letter d).1 = evaluate resolve letter d := by
  induction d <;> simp_all [evaluateTimed, evaluate]

theorem evaluateTimed_bound (kLetter kResolve : Nat) (resolve : R → Q)
    (letter : P → Bool) (d : Schema P CC R) :
    (evaluateTimed kLetter kResolve resolve letter d).2 ≤
      (kLetter + kResolve + 3) * schemaSize d := by
  induction d <;>
    simp_all only [evaluateTimed, schemaSize, Nat.mul_add, Nat.mul_one] <;> omega

/-- The compiler's local shape, not an assumption on arbitrary PosBool input. -/
theorem candidateBudget_emit_le [DecidableEq CC] [DecidableEq Q]
    (kUnion : Nat) (resolve : R → Q) (letter : P → Bool) (flip : CC → CC)
    (neg : R → R) (self : R) (d : Node P CC R) :
    candidateBudget kUnion (evaluate resolve letter (emit flip neg self d)) ≤ 37 + 2 * kUnion := by
  cases d with
  | truth b => cases b <;> simp [emit, evaluate, candidateBudget] <;> omega
  | lit b a =>
      cases b <;> cases h : letter a <;>
        simp [emit, evaluate, literalValue, h, candidateBudget] <;> omega
  | conj f g => simp [emit, evaluate, candidateBudget, candidateBound]; omega
  | disj f g => simp [emit, evaluate, candidateBudget, candidateBound]; omega
  | next b A f => cases b <;> simp [emit, evaluate, candidateBudget] <;> omega
  | globally b A f =>
      cases b <;> simp [emit, evaluate, candidateBudget, candidateBound] <;> omega
  | «until» b A f g =>
      cases b <;> simp [emit, evaluate, candidateBudget, candidateBound] <;> omega

theorem pruneBudget_mono (kSubset : Nat) {n m : Nat} (h : n ≤ m) :
    pruneBudget kSubset n ≤ pruneBudget kSubset m := by
  unfold pruneBudget
  exact Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * kSubset + 5) h) 5) h) 1

theorem supportBudget_emit_le [DecidableEq CC] [DecidableEq Q]
    (kUnion kSubset : Nat) (resolve : R → Q) (letter : P → Bool) (flip : CC → CC)
    (neg : R → R) (self : R) (d : Node P CC R) :
    supportBudget kUnion kSubset (evaluate resolve letter (emit flip neg self d)) ≤
      69 + 2 * kUnion + 8 * kSubset := by
  have hc := candidateBudget_emit_le kUnion resolve letter flip neg self d
  have hp := pruneBudget_mono kSubset (emit_shape_bounds resolve letter flip neg self d).1
  simp only [supportBudget, pruneBudget] at hp ⊢
  omega

section ProgramSupports
variable {Agt : Type} [Fintype Agt]

/-- All three results are shared: emitted schema, evaluated transition and
candidate/pruning output. No call to programSupportList in the algorithm. -/
def programSupportTimed (c : Prices) (p : Program P (CoalitionCode Agt))
    (q : ProgramState p) (letter : P → Bool) :
    List (Finset (ACGFiniteEnumeration.ExecAtom p)) × Nat :=
  let s := programSchemaTimed c.flip flipCoal p q
  let e := evaluateTimed c.letter c.resolve (resolveRef p) letter s.1
  let r := minimalSupportTimed c.union c.subset e.1
  (r.1, s.2 + e.2 + r.2 + 2)

@[simp] theorem programSupportTimed_value (c : Prices) (p : Program P (CoalitionCode Agt))
    (q : ProgramState p) (letter : P → Bool) :
    (programSupportTimed c p q letter).1 = programSupportList p q letter := by
  simp [programSupportTimed, programSupportList]

/-- Per-state preparation, with cached-store lookup charged. The local
candidate and pruning work is bounded independently of the whole formula size. -/
def programSupportBudget (c : Prices) (r : Nat) : Nat :=
  104 + 4 * r + c.flip + 5 * c.letter + 5 * c.resolve + 2 * c.union + 8 * c.subset

theorem programSupportTimed_bound (c : Prices) (p : Program P (CoalitionCode Agt))
    (q : ProgramState p) (letter : P → Bool) :
    (programSupportTimed c p q letter).2 ≤ programSupportBudget c p.store.next := by
  have hs := programSchemaTimed_bound c.flip flipCoal p q
  have he := evaluateTimed_bound c.letter c.resolve (resolveRef p) letter
    (programSchemaTimed c.flip flipCoal p q).1
  rw [programSchemaTimed_value] at he
  have he' := he.trans (Nat.mul_le_mul_left (c.letter + c.resolve + 3)
    (programSchema_size flipCoal p q))
  have hr := minimalSupportTimed_bound c.union c.subset
    (evaluateTimed c.letter c.resolve (resolveRef p) letter
      (programSchemaTimed c.flip flipCoal p q).1).1
  simp only [evaluateTimed_value, programSchemaTimed_value] at hr
  have hsmall := supportBudget_emit_le c.union c.subset (resolveRef p) letter
    flipCoal negRef (stateRef q) (programNode p q)
  change supportBudget c.union c.subset
    (evaluate (resolveRef p) letter (programSchema flipCoal p q)) ≤ _ at hsmall
  have hr' := hr.trans hsmall
  simp only [programSupportTimed, programSupportBudget, evaluateTimed_value,
    programSchemaTimed_value]
  omega

end ProgramSupports

#print axioms lookupTimed_value
#print axioms lookupTimed_bound
#print axioms programNodeTimed_value
#print axioms programNodeTimed_bound
#print axioms programSchemaTimed_value
#print axioms programSchemaTimed_bound
#print axioms evaluateTimed_value
#print axioms evaluateTimed_bound
#print axioms candidateBudget_emit_le
#print axioms pruneBudget_mono
#print axioms supportBudget_emit_le
#print axioms programSupportTimed_value
#print axioms programSupportTimed_bound

end ACGFiniteProgramSupportCost
