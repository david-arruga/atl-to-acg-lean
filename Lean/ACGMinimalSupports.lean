import Automata
import Mathlib.Data.Finset.Card

/-!
Executable enumeration of ALL inclusion-minimal satisfying supports of a
positive Boolean transition. This is the support phase of the finite ACG arena,
not yet its vertex/edge enumeration or a proof of equivalence of whole games.

Only equality of atom codes is required for execution. We do not enumerate all
predicates over an atom universe or assume that universe finite. Candidate lists
follow the syntax; duplicate candidates and dominated supports are then removed.
The output-size bounds below are NOT runtime bounds for these Finset operations.
-/
namespace ACGMinimalSupports

variable {X : Type} [DecidableEq X]

/-- Atoms actually occurring in the transition, with duplicates removed. -/
def atoms : PosBool X → Finset X
  | .top | .bot => ∅
  | .var x => {x}
  | .and f g | .or f g => atoms f ∪ atoms g

/-- Syntactic disjunctive candidates. Conjunction takes all pairwise unions;
disjunction keeps BOTH alternatives, rather than selecting one witness. -/
def candidateList : PosBool X → List (Finset X)
  | .top => [∅]
  | .bot => []
  | .var x => [{x}]
  | .and f g => (candidateList f).flatMap fun H =>
      (candidateList g).map fun K => H ∪ K
  | .or f g => candidateList f ++ candidateList g

/-- Delete every candidate having a proper candidate subset. -/
def prune (F : Finset (Finset X)) : Finset (Finset X) :=
  F.filter fun H => ∀ K ∈ F, K ⊆ H → H ⊆ K

def minimalSupports (f : PosBool X) : Finset (Finset X) :=
  prune (candidateList f).toFinset

/-- Declarative minimality among ALL finite subsets, not just our candidates. -/
def IsMinimalSupport (f : PosBool X) (H : Finset X) : Prop :=
  evalPosBool (fun x => x ∈ H) f ∧
    ∀ K : Finset X, K ⊆ H → evalPosBool (fun x => x ∈ K) f → H ⊆ K

theorem candidateList_spec (f : PosBool X) (H : Finset X)
    (hH : H ∈ candidateList f) :
    H ⊆ atoms f ∧ evalPosBool (fun x => x ∈ H) f := by
  induction f generalizing H with
  | top =>
    simp only [candidateList, List.mem_singleton] at hH
    subst H
    exact ⟨Finset.Subset.refl _, True.intro⟩
  | bot => simp [candidateList] at hH
  | var x =>
    simp only [candidateList, List.mem_singleton] at hH
    subst H
    exact ⟨Finset.Subset.refl _, Finset.mem_singleton_self x⟩
  | and f g ihf ihg =>
    simp only [candidateList, List.mem_flatMap, List.mem_map] at hH
    obtain ⟨U, hU, V, hV, rfl⟩ := hH
    have hf := ihf U hU
    have hg := ihg V hV
    refine ⟨Finset.union_subset_union hf.1 hg.1, ?_⟩
    exact ⟨evalPosBool_mono (fun x hx => Finset.mem_union_left V hx) f hf.2,
      evalPosBool_mono (fun x hx => Finset.mem_union_right U hx) g hg.2⟩
  | or f g ihf ihg =>
    simp only [candidateList, List.mem_append] at hH
    rcases hH with hf | hg
    · have h := ihf H hf
      exact ⟨h.1.trans Finset.subset_union_left, Or.inl h.2⟩
    · have h := ihg H hg
      exact ⟨h.1.trans Finset.subset_union_right, Or.inr h.2⟩

/-- Any satisfying valuation, even an infinite predicate, contains a candidate. -/
theorem candidateList_complete (f : PosBool X) (Y : X → Prop)
    (hf : evalPosBool Y f) :
    ∃ H ∈ candidateList f, ∀ x ∈ H, Y x := by
  induction f with
  | top => exact ⟨∅, by simp [candidateList], by simp⟩
  | bot => exact False.elim hf
  | var x =>
    refine ⟨{x}, by simp [candidateList], ?_⟩
    intro y hy
    have he : y = x := Finset.mem_singleton.mp hy
    subst y
    exact hf
  | and f g ihf ihg =>
    obtain ⟨U, hU, hUY⟩ := ihf hf.1
    obtain ⟨V, hV, hVY⟩ := ihg hf.2
    refine ⟨U ∪ V, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨U, hU, List.mem_map.mpr ⟨V, hV, rfl⟩⟩
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (hUY x) (hVY x)
  | or f g ihf ihg =>
    rcases hf with hf | hg
    · obtain ⟨H, hH, hHY⟩ := ihf hf
      exact ⟨H, List.mem_append.mpr (Or.inl hH), hHY⟩
    · obtain ⟨H, hH, hHY⟩ := ihg hg
      exact ⟨H, List.mem_append.mpr (Or.inr hH), hHY⟩

/-- Pruning never loses all witnesses below an input candidate. The proof uses
strict decrease of cardinality, not an assumption about a chosen minimum. -/
theorem prune_covers (F : Finset (Finset X)) (H : Finset X) (hH : H ∈ F) :
    ∃ K ∈ prune F, K ⊆ H := by
  classical
  have aux (k : Nat) : ∀ H : Finset X, H.card = k → H ∈ F →
      ∃ K ∈ prune F, K ⊆ H := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro H hk hHF
      by_cases hm : ∀ K ∈ F, K ⊆ H → H ⊆ K
      · exact ⟨H, Finset.mem_filter.mpr ⟨hHF, hm⟩, Finset.Subset.refl _⟩
      · push Not at hm
        obtain ⟨K, hKF, hKH, hnot⟩ := hm
        have hs : K ⊂ H := Finset.ssubset_iff_subset_ne.mpr
          ⟨hKH, fun he => hnot (by rw [he])⟩
        have hl : K.card < k := by
          simpa only [hk] using Finset.card_lt_card hs
        obtain ⟨L, hL, hLK⟩ := ih K.card hl K rfl hKF
        exact ⟨L, hL, hLK.trans hKH⟩
  exact aux H.card H rfl hH

/-- Exact output contract: all and only the minimal satisfying finite supports. -/
theorem mem_minimalSupports_iff (f : PosBool X) (H : Finset X) :
    H ∈ minimalSupports f ↔ IsMinimalSupport f H := by
  constructor
  · intro hH
    obtain ⟨hHF, hmin⟩ := Finset.mem_filter.mp hH
    have hs := candidateList_spec f H (List.mem_toFinset.mp hHF)
    refine ⟨hs.2, ?_⟩
    intro K hKH hKs
    obtain ⟨L, hL, hLK⟩ := candidateList_complete f (fun x => x ∈ K) hKs
    have hLK' : L ⊆ K := hLK
    exact (hmin L (List.mem_toFinset.mpr hL) (hLK'.trans hKH)).trans hLK'
  · intro hH
    obtain ⟨K, hK, hKH⟩ := candidateList_complete f (fun x => x ∈ H) hH.1
    have hHK := hH.2 K hKH (candidateList_spec f K hK).2
    have he : K = H := Finset.Subset.antisymm hKH hHK
    subst K
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hK, ?_⟩
    intro L hL hLH
    exact hH.2 L hLH (candidateList_spec f L (List.mem_toFinset.mp hL)).2

theorem minimalSupports_subset_atoms (f : PosBool X) (H : Finset X)
    (hH : H ∈ minimalSupports f) : H ⊆ atoms f :=
  (candidateList_spec f H (List.mem_toFinset.mp (Finset.mem_filter.mp hH).1)).1

/-- This matches the finite-arena definition using the occurring-atom set. -/
theorem minimalSupports_exact (f : PosBool X) (H : Finset X) :
    H ∈ minimalSupports f ↔ H ⊆ atoms f ∧ IsMinimalSupport f H := by
  constructor
  · intro h
    exact ⟨minimalSupports_subset_atoms f H h, (mem_minimalSupports_iff f H).mp h⟩
  · intro h
    exact (mem_minimalSupports_iff f H).mpr h.2

/-- Local semantic reduction. This is NOT yet a transport of strategies in an
infinite game: it supplies the minimal support inside the chosen valuation. -/
theorem eval_iff_minimalSupport (f : PosBool X) (Y : X → Prop) :
    evalPosBool Y f ↔ ∃ H ∈ minimalSupports f, ∀ x ∈ H, Y x := by
  constructor
  · intro hf
    obtain ⟨H, hH, hHY⟩ := candidateList_complete f Y hf
    obtain ⟨K, hK, hKH⟩ := prune_covers (candidateList f).toFinset H
      (List.mem_toFinset.mpr hH)
    exact ⟨K, hK, fun x hx => hHY x (hKH hx)⟩
  · rintro ⟨H, hH, hHY⟩
    exact evalPosBool_mono hHY f ((mem_minimalSupports_iff f H).mp hH).1

theorem minimalSupports_antichain (f : PosBool X) (H K : Finset X)
    (hH : H ∈ minimalSupports f) (hK : K ∈ minimalSupports f) (hKH : K ⊆ H) : H = K :=
  Finset.Subset.antisymm
    (((mem_minimalSupports_iff f H).mp hH).2 K hKH
      ((mem_minimalSupports_iff f K).mp hK).1) hKH

@[simp] theorem minimalSupports_top : minimalSupports (.top : PosBool X) = {∅} := by
  simp [minimalSupports, prune, candidateList]

@[simp] theorem minimalSupports_bot : minimalSupports (.bot : PosBool X) = ∅ := by
  simp [minimalSupports, prune, candidateList]

@[simp] theorem minimalSupports_var (x : X) : minimalSupports (.var x) = {{x}} := by
  simp [minimalSupports, prune, candidateList]

theorem empty_mem_iff (f : PosBool X) :
    ∅ ∈ minimalSupports f ↔ evalPosBool (fun _ => False) f := by
  rw [mem_minimalSupports_iff]
  simp [IsMinimalSupport]

theorem minimalSupports_nonempty_iff (f : PosBool X) :
    (minimalSupports f).Nonempty ↔ evalPosBool (fun _ => True) f := by
  constructor
  · rintro ⟨H, hH⟩
    exact (eval_iff_minimalSupport f _).mpr ⟨H, hH, fun _ _ => True.intro⟩
  · intro h
    obtain ⟨H, hH, _⟩ := (eval_iff_minimalSupport f _).mp h
    exact ⟨H, hH⟩

/-- An empty successful support excludes every nonempty minimal alternative. -/
theorem eq_singleton_empty_of_empty_mem (f : PosBool X)
    (he : ∅ ∈ minimalSupports f) : minimalSupports f = {∅} := by
  ext H
  constructor
  · intro hH
    exact Finset.mem_singleton.mpr
      (minimalSupports_antichain f H ∅ hH he (Finset.empty_subset _))
  · intro hH
    have h : H = ∅ := Finset.mem_singleton.mp hH
    simpa only [h] using he

/-- Candidate count before duplicate removal and pruning. -/
def candidateBound {X : Type} : PosBool X → Nat
  | .top | .var _ => 1
  | .bot => 0
  | .and f g => candidateBound f * candidateBound g
  | .or f g => candidateBound f + candidateBound g

/-- Upper bound on the number of distinct atoms in each generated support. -/
def supportBound {X : Type} : PosBool X → Nat
  | .top | .bot => 0
  | .var _ => 1
  | .and f g => supportBound f + supportBound g
  | .or f g => max (supportBound f) (supportBound g)

private theorem flatMap_length_uniform {A B : Type} (xs : List A) (f : A → List B)
    (k : Nat) (h : ∀ x, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih, h, Nat.succ_mul, Nat.add_comm]

theorem candidateList_length (f : PosBool X) :
    (candidateList f).length = candidateBound f := by
  induction f with
  | top => rfl
  | bot => rfl
  | var x => rfl
  | and f g ihf ihg =>
    change ((candidateList f).flatMap fun H =>
      (candidateList g).map fun K => H ∪ K).length = candidateBound f * candidateBound g
    rw [flatMap_length_uniform _ _ (candidateBound g) (fun _ => by simpa using ihg), ihf]
  | or f g ihf ihg => simp [candidateList, candidateBound, ihf, ihg]

theorem minimalSupports_card_le (f : PosBool X) :
    (minimalSupports f).card ≤ candidateBound f := by
  calc
    (minimalSupports f).card ≤ (candidateList f).toFinset.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (candidateList f).length := List.toFinset_card_le (candidateList f)
    _ = candidateBound f := candidateList_length f

theorem candidateList_support_card_le (f : PosBool X) (H : Finset X)
    (hH : H ∈ candidateList f) : H.card ≤ supportBound f := by
  induction f generalizing H with
  | top =>
    simp only [candidateList, List.mem_singleton] at hH
    subst H
    simp [supportBound]
  | bot => simp [candidateList] at hH
  | var x =>
    simp only [candidateList, List.mem_singleton] at hH
    subst H
    simp [supportBound]
  | and f g ihf ihg =>
    simp only [candidateList, List.mem_flatMap, List.mem_map] at hH
    obtain ⟨U, hU, V, hV, rfl⟩ := hH
    exact (Finset.card_union_le U V).trans (Nat.add_le_add (ihf U hU) (ihg V hV))
  | or f g ihf ihg =>
    simp only [candidateList, List.mem_append] at hH
    rcases hH with hf | hg
    · exact (ihf H hf).trans (Nat.le_max_left _ _)
    · exact (ihg H hg).trans (Nat.le_max_right _ _)

theorem minimalSupports_support_card_le (f : PosBool X) (H : Finset X)
    (hH : H ∈ minimalSupports f) : H.card ≤ supportBound f :=
  candidateList_support_card_le f H
    (List.mem_toFinset.mp (Finset.mem_filter.mp hH).1)

omit [DecidableEq X] in
/-- Evaluation commutes with atom interpretation, without injectivity. -/
theorem eval_map {Y : Type} (j : X → Y) (L : Y → Prop) (f : PosBool X) :
    evalPosBool L (mapPosBool j f) ↔ evalPosBool (fun x => L (j x)) f := by
  induction f <;> simp_all [mapPosBool, evalPosBool]

omit [DecidableEq X] in
/-- Minimality is preserved by an INJECTIVE code interpretation. Without
injectivity only local semantic coverage, not minimality of images, is promised. -/
theorem minimalSupport_image {Y : Type} [DecidableEq Y] (j : X → Y)
    (hj : Function.Injective j) (f : PosBool X) (H : Finset X)
    (hH : IsMinimalSupport f H) : IsMinimalSupport (mapPosBool j f) (H.image j) := by
  classical
  constructor
  · apply (eval_map j (fun y => y ∈ H.image j) f).mpr
    exact evalPosBool_mono (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) f hH.1
  · intro K hKH hK
    let L := H.filter fun x => j x ∈ K
    have hL : ∀ x, j x ∈ K → x ∈ L := by
      intro x hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp (hKH hx)
      have he : z = x := hj hzx
      subst z
      exact Finset.mem_filter.mpr ⟨hz, hx⟩
    have hLs : evalPosBool (fun x => x ∈ L) f :=
      evalPosBool_mono hL f ((eval_map j (fun y => y ∈ K) f).mp hK)
    have hHL := hH.2 L (Finset.filter_subset _ _) hLs
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (hHL hx)).2

-- Distinct alternatives, repeated atoms, absorption, and semantic terminals.
example : minimalSupports (.or (.var 0) (.var 1) : PosBool Nat) = {{0}, {1}} := by decide
example : minimalSupports (.and (.var 0) (.var 1) : PosBool Nat) = {{0, 1}} := by decide
example : minimalSupports (.and (.var 0) (.var 0) : PosBool Nat) = {{0}} := by decide
example : minimalSupports (.or (.var 0) (.var 0) : PosBool Nat) = {{0}} := by decide
example : minimalSupports (.or (.var 0) (.and (.var 0) (.var 1)) : PosBool Nat) = {{0}} := by decide
example : minimalSupports (.or .top (.var 0) : PosBool Nat) = {∅} := by decide
example : minimalSupports (.and .bot (.var 0) : PosBool Nat) = ∅ := by decide
example : minimalSupports (.and (.or (.var 0) (.var 1)) (.or (.var 0) (.var 2)) :
    PosBool Nat) = {{0}, {1, 2}} := by decide

#print axioms candidateList_spec
#print axioms candidateList_complete
#print axioms prune_covers
#print axioms mem_minimalSupports_iff
#print axioms minimalSupports_exact
#print axioms eval_iff_minimalSupport
#print axioms minimalSupports_antichain
#print axioms empty_mem_iff
#print axioms minimalSupports_nonempty_iff
#print axioms eq_singleton_empty_of_empty_mem
#print axioms candidateList_length
#print axioms minimalSupports_card_le
#print axioms minimalSupports_support_card_le
#print axioms minimalSupport_image
end ACGMinimalSupports
