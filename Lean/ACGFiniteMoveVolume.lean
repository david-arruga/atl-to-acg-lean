import ACGFiniteEnumeration

/-!
Move-volume accounting for the finite CGS representation.

The thesis uses `d_s` for the number of complete joint decisions at a CGS state
`s` and `T = sum_s d_s`. The executable arena, however, stores coalition and
complementary move codes separately. This module bridges those two views.

No new semantic assumption is introduced. The existing `CGS.num_moves_pos`
field supplies a legal zero-based default code for every local move set.
-/
namespace ACGFiniteMoveVolume

open ATLExecutable ACGFiniteMoves ACGFiniteEnumeration

variable {P Agt S : Type} (C : CGS P Agt S)

/-- Zero-based executable code for one complete joint decision at `s`. -/
abbrev JointMoveCode (s : S) :=
  ∀ a : Agt, LocalMoveCode C a s

/-- Restrict a full joint code to a Boolean coalition. -/
def restrictCoalitionCode (A : CoalitionCode Agt) (s : S)
    (d : JointMoveCode C s) : CoalitionMoveCode C A s :=
  fun a => d a.1

/-- Restrict a full joint code to the Boolean complement of a coalition. -/
def restrictComplementCode (A : CoalitionCode Agt) (s : S)
    (d : JointMoveCode C s) : CoalitionMoveCode C (flipCoal A) s :=
  fun a => d a.1

/-- Merge a coalition code and a complementary code into one complete joint
code. The Boolean split is the same one used by `combineCodes`, but no semantic
`Move` decoding is needed here. -/
def mergeMoveCodes (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s)
    (nu : CoalitionMoveCode C (flipCoal A) s) : JointMoveCode C s :=
  fun a => if h : A a = true then
    mu ⟨a, h⟩
  else
    nu ⟨a, by
      cases hA : A a with
      | false => simp [flipCoal, hA]
      | true => exact False.elim (h hA)⟩

@[simp] theorem restrict_merge_left (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    restrictCoalitionCode C A s (mergeMoveCodes C A s mu nu) = mu := by
  funext x
  simp [restrictCoalitionCode, mergeMoveCodes, x.property]

@[simp] theorem restrict_merge_right (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s)
    (nu : CoalitionMoveCode C (flipCoal A) s) :
    restrictComplementCode C A s (mergeMoveCodes C A s mu nu) = nu := by
  funext x
  rcases x with ⟨a, ha⟩
  cases hA : A a with
  | false => simp [restrictComplementCode, mergeMoveCodes, flipCoal, hA]
  | true => simp [flipCoal, hA] at ha

@[simp] theorem merge_restrict (A : CoalitionCode Agt) (s : S)
    (d : JointMoveCode C s) :
    mergeMoveCodes C A s (restrictCoalitionCode C A s d)
      (restrictComplementCode C A s d) = d := by
  funext a
  by_cases h : A a = true
  · simp [mergeMoveCodes, restrictCoalitionCode, h]
  · cases hA : A a with
    | false => simp [mergeMoveCodes, restrictComplementCode, flipCoal, hA]
    | true => exact False.elim (h hA)

/-- Coalition and complementary codes form exactly one full joint code. -/
def coalitionComplementEquiv (A : CoalitionCode Agt) (s : S) :
    (CoalitionMoveCode C A s × CoalitionMoveCode C (flipCoal A) s) ≃
      JointMoveCode C s where
  toFun x := mergeMoveCodes C A s x.1 x.2
  invFun d := (restrictCoalitionCode C A s d, restrictComplementCode C A s d)
  left_inv := by
    rintro ⟨mu, nu⟩
    apply Prod.ext
    · exact restrict_merge_left C A s mu nu
    · exact restrict_merge_right C A s mu nu
  right_inv := merge_restrict C A s

/-- `0` is a valid zero-based local code because every CGS local move set is
nonempty by the existing `num_moves_pos` field. -/
def defaultLocalCode (a : Agt) (s : S) : LocalMoveCode C a s :=
  ⟨0, lt_of_lt_of_le Nat.zero_lt_one (C.num_moves_pos a s)⟩

/-- A default complete joint code, obtained independently at every agent. -/
def defaultJointMoveCode (s : S) : JointMoveCode C s :=
  fun a => defaultLocalCode C a s

/-- Default executable code for every selected agent of a coalition. -/
def defaultCoalitionCode (A : CoalitionCode Agt) (s : S) :
    CoalitionMoveCode C A s :=
  fun a => defaultLocalCode C a.1 s

/-- Extend one coalition code to a complete joint code by using default moves
outside the coalition. -/
def extendCoalitionCode (A : CoalitionCode Agt) (s : S)
    (mu : CoalitionMoveCode C A s) : JointMoveCode C s :=
  mergeMoveCodes C A s mu (defaultCoalitionCode C (flipCoal A) s)

theorem extendCoalitionCode_injective (A : CoalitionCode Agt) (s : S) :
    Function.Injective (extendCoalitionCode C A s) := by
  intro mu nu h
  have h' := congrArg (restrictCoalitionCode C A s) h
  simpa [extendCoalitionCode] using h'

instance jointMoveCodeFintype [Fintype Agt] [DecidableEq Agt] (s : S) :
    Fintype (JointMoveCode C s) := by
  unfold JointMoveCode LocalMoveCode
  infer_instance

instance jointMoveCodeDecidableEq [Fintype Agt] [DecidableEq Agt] (s : S) :
    DecidableEq (JointMoveCode C s) := by
  infer_instance

variable [Fintype Agt] [DecidableEq Agt]

/-- Exact multiplicative factorization of the complete joint-move count. -/
theorem coalition_complement_card_mul_eq_joint
    (A : CoalitionCode Agt) (s : S) :
    Fintype.card (CoalitionMoveCode C A s) *
        Fintype.card (CoalitionMoveCode C (flipCoal A) s) =
      Fintype.card (JointMoveCode C s) := by
  have h := Fintype.card_congr (coalitionComplementEquiv C A s)
  simpa using h

/-- A coalition never has more encoded moves than the complete joint-move
space at the same state. -/
theorem coalition_card_le_joint (A : CoalitionCode Agt) (s : S) :
    Fintype.card (CoalitionMoveCode C A s) ≤
      Fintype.card (JointMoveCode C s) := by
  exact Fintype.card_le_of_injective (extendCoalitionCode C A s)
    (extendCoalitionCode_injective C A s)

/-- Thesis `d_s`: number of complete joint decisions at `s`. -/
def jointMoveCount (s : S) : Nat :=
  Fintype.card (JointMoveCode C s)

/-- Every state has at least one complete joint decision. This is derived from
`CGS.num_moves_pos`; no extra model assumption is introduced. -/
theorem one_le_jointMoveCount (s : S) : 1 ≤ jointMoveCount C s := by
  have hpos : 0 < Fintype.card (JointMoveCode C s) :=
    Fintype.card_pos_iff.mpr ⟨defaultJointMoveCode C s⟩
  exact Nat.succ_le_iff.mpr hpos

/-- Number of executable coalition moves for one Boolean coalition. -/
def coalitionMoveCount (A : CoalitionCode Agt) (s : S) : Nat :=
  Fintype.card (CoalitionMoveCode C A s)

@[simp] theorem coalitionMoveCount_pair (A : CoalitionCode Agt) (s : S) :
    coalitionMoveCount C A s * coalitionMoveCount C (flipCoal A) s =
      jointMoveCount C s := by
  exact coalition_complement_card_mul_eq_joint C A s

theorem coalitionMoveCount_le_joint (A : CoalitionCode Agt) (s : S) :
    coalitionMoveCount C A s ≤ jointMoveCount C s :=
  coalition_card_le_joint C A s

/-- An explicit complete/nodup move listing has exactly the Fintype cardinality
of its coalition move space. -/
theorem listing_moves_length [DecidableEq S]
    (E : Listing C) (A : CoalitionCode Agt) (s : S) :
    (E.moves A s).length = coalitionMoveCount C A s := by
  have hset : (E.moves A s).toFinset =
      (Finset.univ : Finset (CoalitionMoveCode C A s)) := by
    ext mu
    simp [E.moves_complete A s mu]
  calc
    (E.moves A s).length = (E.moves A s).toFinset.card := by
      exact (List.toFinset_card_of_nodup (E.moves_nodup A s)).symm
    _ = Fintype.card (CoalitionMoveCode C A s) := by simp [hset]
    _ = coalitionMoveCount C A s := rfl

/-- For the explicit `Listing`, a coalition-choice count times its complement
response count is exactly `d_s`. -/
theorem listing_moves_pair_eq_joint [DecidableEq S]
    (E : Listing C) (A : CoalitionCode Agt) (s : S) :
    (E.moves A s).length * (E.moves (flipCoal A) s).length =
      jointMoveCount C s := by
  rw [listing_moves_length C E A s,
    listing_moves_length C E (flipCoal A) s]
  exact coalitionMoveCount_pair C A s

/-- Thesis move volume `T`, expressed over the explicit duplicate-free complete
state listing used by the executable finite input. -/
def moveVolume [DecidableEq S] (E : Listing C) : Nat :=
  (E.states.map (jointMoveCount C)).sum

private theorem list_length_le_sum_map_of_one_le {X : Type}
    (xs : List X) (f : X → Nat) (h : ∀ x ∈ xs, 1 ≤ f x) :
    xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hx : 1 ≤ f x := h x (by simp)
      have hxs : ∀ y ∈ xs, 1 ≤ f y := by
        intro y hy
        exact h y (by simp [hy])
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Nat.add_le_add hx (ih hxs)

/-- The number of listed CGS states is at most the total joint-move volume `T`.
This is the finite form of the written observation `m ≤ T` when every local
move set is nonempty. -/
theorem states_length_le_moveVolume [DecidableEq S] (E : Listing C) :
    E.states.length ≤ moveVolume C E := by
  unfold moveVolume
  exact list_length_le_sum_map_of_one_le E.states (jointMoveCount C)
    (fun s _ => one_le_jointMoveCount C s)

#print axioms restrict_merge_left
#print axioms restrict_merge_right
#print axioms merge_restrict
#print axioms coalition_complement_card_mul_eq_joint
#print axioms coalition_card_le_joint
#print axioms one_le_jointMoveCount
#print axioms listing_moves_length
#print axioms listing_moves_pair_eq_joint
#print axioms states_length_le_moveVolume

end ACGFiniteMoveVolume
