import ACGExecutableTransition

/-!
Executable finite move codes for the ACG × CGS arena.

For a Boolean coalition mask A, a coalition move stores exactly one zero-based
local move for each selected agent. Decoding targets the existing semantic
`CoalitionMove`; complementary codes target exactly the lambda used by
`combineMoves`. No alternative game semantics is introduced.

This module closes move enumeration and local outcome enumeration only. It does
not yet allocate the whole acceptance arena or call the Büchi solver.
-/
namespace ACGFiniteMoves

open ATLExecutable

variable {P Agt S : Type} (C : CGS P Agt S)

abbrev LocalMoveCode (a : Agt) (s : S) := Fin (C.num_moves a s)

def decodeLocal (a : Agt) (s : S) (m : LocalMoveCode C a s) :
    Move Agt S C.num_moves a s :=
  ⟨m.val + 1, Nat.succ_le_succ (Nat.zero_le _), by omega⟩

def encodeLocal (a : Agt) (s : S) (m : Move Agt S C.num_moves a s) :
    LocalMoveCode C a s :=
  ⟨m.val - 1, by
    have hp : 0 < m.val := lt_of_lt_of_le Nat.zero_lt_one m.property.1
    exact (Nat.sub_lt hp Nat.zero_lt_one).trans_le m.property.2⟩

@[simp] theorem decode_encode_local (a : Agt) (s : S)
    (m : Move Agt S C.num_moves a s) :
    decodeLocal C a s (encodeLocal C a s m) = m := by
  apply Subtype.ext
  change (m.val - 1) + 1 = m.val
  exact Nat.sub_add_cancel m.property.1

@[simp] theorem encode_decode_local (a : Agt) (s : S)
    (m : LocalMoveCode C a s) :
    encodeLocal C a s (decodeLocal C a s m) = m := by
  apply Fin.ext
  change (m.val + 1) - 1 = m.val
  omega

abbrev CoalitionMoveCode (A : CoalitionCode Agt) (s : S) :=
  ∀ a : {a : Agt // A a = true}, LocalMoveCode C a.1 s

def decodeCoalition (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s) : CoalitionMove C (decodeCoal A) s :=
  fun a ha => decodeLocal C a s (mu ⟨a, ha⟩)

def encodeCoalition (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMove C (decodeCoal A) s) : CoalitionMoveCode C A s :=
  fun a => encodeLocal C a.1 s (mu a.1 a.2)

@[simp] theorem decode_encode_coalition (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMove C (decodeCoal A) s) :
    decodeCoalition C A s (encodeCoalition C A s mu) = mu := by
  funext a ha
  exact decode_encode_local C a s (mu a ha)

@[simp] theorem encode_decode_coalition (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s) :
    encodeCoalition C A s (decodeCoalition C A s mu) = mu := by
  funext a
  exact encode_decode_local C a.1 s (mu a)

def coalitionMoveEquiv (A : CoalitionCode Agt) (s : S) :
    CoalitionMoveCode C A s ≃ CoalitionMove C (decodeCoal A) s where
  toFun := decodeCoalition C A s
  invFun := encodeCoalition C A s
  left_inv := encode_decode_coalition C A s
  right_inv := decode_encode_coalition C A s

/-- Decode a flipped-mask code at exactly the complement type consumed by
`combineMoves`. -/
def decodeComplement (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    CoalitionMove C (fun a => ¬ decodeCoal A a) s :=
  fun a ha => decodeLocal C a s (nu ⟨a, by
    cases hA : A a with
    | false => simp [flipCoal, hA]
    | true =>
        change ¬ A a = true at ha
        exact False.elim (ha hA)⟩)

def encodeComplement (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMove C (fun a => ¬ decodeCoal A a) s) :
    CoalitionMoveCode C (flipCoal A) s :=
  fun x => match x with
    | ⟨a, ha⟩ => encodeLocal C a s (nu a (by
        change ¬ A a = true
        intro h
        simp [flipCoal, h] at ha))

@[simp] theorem decode_encode_complement (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMove C (fun a => ¬ decodeCoal A a) s) :
    decodeComplement C A s (encodeComplement C A s nu) = nu := by
  funext a ha
  exact decode_encode_local C a s (nu a ha)

@[simp] theorem encode_decode_complement (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    encodeComplement C A s (decodeComplement C A s nu) = nu := by
  funext x
  rcases x with ⟨a, ha⟩
  exact encode_decode_local C a s (nu ⟨a, ha⟩)

instance coalitionMoveCodeFintype [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) : Fintype (CoalitionMoveCode C A s) := by
  unfold CoalitionMoveCode LocalMoveCode
  infer_instance

instance coalitionMoveCodeDecidableEq [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) : DecidableEq (CoalitionMoveCode C A s) := by
  infer_instance

def coalitionMoves [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) : Finset (CoalitionMoveCode C A s) := Finset.univ

@[simp] theorem mem_coalitionMoves [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) (mu : CoalitionMoveCode C A s) :
    mu ∈ coalitionMoves C A s := by simp [coalitionMoves]

theorem coalitionMoves_semantic_exact [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S) (mu : CoalitionMove C (decodeCoal A) s) :
    ∃! code, code ∈ coalitionMoves C A s ∧ decodeCoalition C A s code = mu := by
  refine ⟨encodeCoalition C A s mu,
    ⟨mem_coalitionMoves C A s _, decode_encode_coalition C A s mu⟩, ?_⟩
  intro code h
  calc
    code = encodeCoalition C A s (decodeCoalition C A s code) :=
      (encode_decode_coalition C A s code).symm
    _ = encodeCoalition C A s mu := congrArg (encodeCoalition C A s) h.2

theorem complementMoves_semantic_exact [Fintype Agt] [DecidableEq Agt]
    (A : CoalitionCode Agt) (s : S)
    (nu : CoalitionMove C (fun a => ¬ decodeCoal A a) s) :
    ∃! code, code ∈ coalitionMoves C (flipCoal A) s ∧ decodeComplement C A s code = nu := by
  refine ⟨encodeComplement C A s nu,
    ⟨mem_coalitionMoves C (flipCoal A) s _, decode_encode_complement C A s nu⟩, ?_⟩
  intro code h
  calc
    code = encodeComplement C A s (decodeComplement C A s code) :=
      (encode_decode_complement C A s code).symm
    _ = encodeComplement C A s nu := congrArg (encodeComplement C A s) h.2

def combineCodes (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s)
    (nu : CoalitionMoveCode C (flipCoal A) s) : JointDecision Agt S C.num_moves s :=
  fun a => if h : A a = true then
    decodeLocal C a s (mu ⟨a, h⟩)
  else
    decodeLocal C a s (nu ⟨a, by
      cases hA : A a with
      | false => simp [flipCoal, hA]
      | true => exact False.elim (h hA)⟩)

theorem combineCodes_eq_combineMoves (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    combineCodes C A s mu nu =
      combineMoves C (decodeCoal A) s
        (decodeCoalition C A s mu) (decodeComplement C A s nu) := by
  funext a
  by_cases h : A a = true
  · simp [combineCodes, combineMoves, decodeCoalition, decodeCoal, h]
  · cases hA : A a with
    | false => simp [combineCodes, combineMoves, decodeComplement, decodeCoal, flipCoal, hA]
    | true => exact False.elim (h hA)

def responseStates [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s : S) (mu : CoalitionMoveCode C A s) : Finset S :=
  (coalitionMoves C (flipCoal A) s).image fun nu => C.tau s (combineCodes C A s mu nu)

theorem mem_responseStates_iff [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s t : S) (mu : CoalitionMoveCode C A s) :
    t ∈ responseStates C A s mu ↔
      moveOutcome C (decodeCoal A) s (decodeCoalition C A s mu) t := by
  rw [moveOutcome_iff_complement]
  constructor
  · intro ht
    obtain ⟨nu, _, hnu⟩ := Finset.mem_image.mp ht
    refine ⟨decodeComplement C A s nu, ?_⟩
    rw [← combineCodes_eq_combineMoves C A s mu nu]
    exact hnu
  · rintro ⟨nu, hnu⟩
    let code := encodeComplement C A s nu
    apply Finset.mem_image.mpr
    refine ⟨code, mem_coalitionMoves C (flipCoal A) s code, ?_⟩
    rw [combineCodes_eq_combineMoves]
    have hd : decodeComplement C A s code = nu := by
      simpa only [code] using decode_encode_complement C A s nu
    rw [hd]
    exact hnu

def diamondResponseStates [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s : S) (nu : CoalitionMoveCode C (flipCoal A) s) : Finset S :=
  (coalitionMoves C A s).image fun mu => C.tau s (combineCodes C A s mu nu)

theorem mem_diamondResponseStates_iff [Fintype Agt] [DecidableEq Agt] [DecidableEq S]
    (A : CoalitionCode Agt) (s t : S) (nu : CoalitionMoveCode C (flipCoal A) s) :
    t ∈ diamondResponseStates C A s nu ↔
      moveOutcome C (fun a => ¬ decodeCoal A a) s (decodeComplement C A s nu) t := by
  have hsem :
      moveOutcome C (fun a => ¬ decodeCoal A a) s (decodeComplement C A s nu) t ↔
        ∃ mu : CoalitionMove C (decodeCoal A) s,
          C.tau s (combineMoves C (decodeCoal A) s mu (decodeComplement C A s nu)) = t := by
    constructor
    · rintro ⟨d, hd, ht⟩
      refine ⟨restrictJoint C s d (decodeCoal A), ?_⟩
      rw [← hd, combine_restrictions C (decodeCoal A) s d]
      exact ht
    · rintro ⟨mu, ht⟩
      exact ⟨combineMoves C (decodeCoal A) s mu (decodeComplement C A s nu),
        restrict_combine_right C (decodeCoal A) s mu (decodeComplement C A s nu), ht⟩
  rw [hsem]
  constructor
  · intro ht
    obtain ⟨mu, _, hmu⟩ := Finset.mem_image.mp ht
    refine ⟨decodeCoalition C A s mu, ?_⟩
    rw [← combineCodes_eq_combineMoves C A s mu nu]
    exact hmu
  · rintro ⟨mu, hmu⟩
    let code := encodeCoalition C A s mu
    apply Finset.mem_image.mpr
    refine ⟨code, mem_coalitionMoves C A s code, ?_⟩
    rw [combineCodes_eq_combineMoves]
    have hd : decodeCoalition C A s code = mu := by
      simpa only [code] using decode_encode_coalition C A s mu
    rw [hd]
    exact hmu

namespace Regression

inductive Ag | left | right deriving DecidableEq, Repr
inductive St | s0 | s1 deriving DecidableEq, Repr

instance : Fintype Ag where
  elems := {.left, .right}
  complete := by intro a; cases a <;> simp

def moves : Ag → St → Nat := fun _ _ => 2

def tiny : CGS Unit Ag St where
  s0 := .s0
  labeling := fun _ _ => False
  num_moves := moves
  num_moves_pos := by intro a s; cases a <;> cases s <;> decide
  tau := fun _ d => if (d .left).val = (d .right).val then .s0 else .s1

def coalLeft : CoalitionCode Ag := fun a => match a with | .left => true | .right => false

example : (coalitionMoves tiny coalLeft .s0).card = 2 := by decide
example : (coalitionMoves tiny (flipCoal coalLeft) .s0).card = 2 := by decide

end Regression

#print axioms decode_encode_local
#print axioms encode_decode_local
#print axioms decode_encode_coalition
#print axioms encode_decode_coalition
#print axioms decode_encode_complement
#print axioms encode_decode_complement
#print axioms coalitionMoves_semantic_exact
#print axioms complementMoves_semantic_exact
#print axioms combineCodes_eq_combineMoves
#print axioms mem_responseStates_iff
#print axioms mem_diamondResponseStates_iff

end ACGFiniteMoves
