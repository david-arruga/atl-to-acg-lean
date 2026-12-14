import Games
import Mathlib.Data.Finset.Card

/-!
# Attractors and Büchi elimination

The reference solver iterates attractor computations on shrinking subarenas. A progress
argument identifies a positional winning strategy for Accept on the retained region.
-/
namespace BuchiSolver

structure FiniteArena (n : Nat) where
  owner : Fin n → Bool
  succ : Fin n → Finset (Fin n)
  total : ∀ v, (succ v).Nonempty

def FiniteArena.toArena {n : Nat} (G : FiniteArena n) : Arena (Fin n) where
  V_acc v := G.owner v = true
  V_rej v := G.owner v = false
  partition v := by cases h : G.owner v <;> simp [h]
  E v w := w ∈ G.succ v
  total v := G.total v

variable {n : Nat}

/-- All quantifiers use the current vertex set K. -/
def pre (G : FiniteArena n) (K : Finset (Fin n)) (player : Bool)
    (X : Finset (Fin n)) : Finset (Fin n) :=
  K.filter fun v => if G.owner v = player then
    ((G.succ v ∩ K) ∩ X).Nonempty else (G.succ v ∩ K) ⊆ X

theorem pre_subset (G : FiniteArena n) (K X : Finset (Fin n)) (i : Bool) :
    pre G K i X ⊆ K := Finset.filter_subset _ _

theorem pre_mono (G : FiniteArena n) (K X Y : Finset (Fin n)) (i : Bool)
    (h : X ⊆ Y) : pre G K i X ⊆ pre G K i Y := by
  intro v hv
  simp only [pre, Finset.mem_filter] at hv ⊢
  refine ⟨hv.1, ?_⟩
  by_cases ho : G.owner v = i
  · simp only [if_pos ho] at hv ⊢
    obtain ⟨w, hw⟩ := hv.2
    exact ⟨w, Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hw).1, h (Finset.mem_inter.mp hw).2⟩⟩
  · simp only [if_neg ho] at hv ⊢
    exact fun w hw => h (hv.2 hw)

def step (G : FiniteArena n) (K : Finset (Fin n)) (i : Bool)
    (X : Finset (Fin n)) : Finset (Fin n) := X ∪ pre G K i X

theorem subset_step (G : FiniteArena n) (K X : Finset (Fin n)) (i : Bool) :
    X ⊆ step G K i X := Finset.subset_union_left

theorem step_subset (G : FiniteArena n) (K X : Finset (Fin n)) (i : Bool)
    (hX : X ⊆ K) : step G K i X ⊆ K :=
  Finset.union_subset hX (pre_subset G K X i)

theorem step_mono (G : FiniteArena n) (K X Y : Finset (Fin n)) (i : Bool)
    (h : X ⊆ Y) : step G K i X ⊆ step G K i Y :=
  Finset.union_subset_union h (pre_mono G K X Y i h)

theorem remaining_decreases (G : FiniteArena n) (K X : Finset (Fin n))
    (i : Bool) (hX : X ⊆ K) (hne : step G K i X ≠ X) :
    K.card - (step G K i X).card < K.card - X.card := by
  have hs : X ⊂ step G K i X :=
    (Finset.ssubset_iff_subset_ne).mpr
      ⟨subset_step G K X i, fun he => hne he.symm⟩
  have hlt := Finset.card_lt_card hs
  have hle := Finset.card_le_card (step_subset G K X i hX)
  omega

/-- The returned finite set carries containment, closure and leastness proofs.
The recursion is justified by the strictly decreasing number of missing vertices.
Proof fields are erased during execution. -/
def close (G : FiniteArena n) (K : Finset (Fin n)) (i : Bool)
    (X : Finset (Fin n)) (hX : X ⊆ K) :
    {Y : Finset (Fin n) // X ⊆ Y ∧ Y ⊆ K ∧ step G K i Y = Y ∧
      ∀ Z : Finset (Fin n), X ⊆ Z → step G K i Z = Z → Y ⊆ Z} :=
  if he : step G K i X = X then
    ⟨X, Finset.Subset.refl _, hX, he, fun _ h _ => h⟩
  else
    let r := close G K i (step G K i X) (step_subset G K X i hX)
    ⟨r.val, (subset_step G K X i).trans r.property.1,
      r.property.2.1, r.property.2.2.1, by
        intro Z hXZ hZ
        apply r.property.2.2.2 Z
        · simpa only [hZ] using step_mono G K X Z i hXZ
        · exact hZ⟩
termination_by K.card - X.card
decreasing_by exact remaining_decreases G K X i hX he

def attractor (G : FiniteArena n) (K : Finset (Fin n)) (i : Bool)
    (U : Finset (Fin n)) : Finset (Fin n) :=
  (close G K i (U ∩ K) Finset.inter_subset_right).val

theorem attractor_correct (G : FiniteArena n) (K U : Finset (Fin n)) (i : Bool)
    (hU : U ⊆ K) :
    U ⊆ attractor G K i U ∧ attractor G K i U ⊆ K ∧
    step G K i (attractor G K i U) = attractor G K i U ∧
    ∀ Z : Finset (Fin n), U ⊆ Z → step G K i Z = Z →
      attractor G K i U ⊆ Z := by
  have h := (close G K i (U ∩ K) Finset.inter_subset_right).property
  have hu : U ∩ K = U := Finset.inter_eq_left.mpr hU
  simpa only [attractor, hu] using h

/-- Closure under the predecessor operator of the active subarena. -/
theorem step_eq_iff (G : FiniteArena n) (K X : Finset (Fin n)) (i : Bool) :
    step G K i X = X ↔ pre G K i X ⊆ X := by
  simp only [step, Finset.union_eq_left]

/-- Totality in the current subarena; global totality alone does not imply it. -/
def TotalOn (G : FiniteArena n) (K : Finset (Fin n)) : Prop :=
  ∀ v ∈ K, ∃ w, w ∈ G.succ v ∧ w ∈ K

theorem totalOn_iff_subArena (G : FiniteArena n) (K : Finset (Fin n)) :
    TotalOn G K ↔ SubArena G.toArena (fun v => v ∈ K) := by
  constructor
  · intro h v hv
    obtain ⟨w, he, hk⟩ := h v hv
    exact ⟨w, hk, he⟩
  · intro h v hv
    obtain ⟨w, hk, he⟩ := h v hv
    exact ⟨w, he, hk⟩

theorem outside_owner_successor (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hU : U ⊆ K) (v w : Fin n) (hv : v ∈ K)
    (hout : v ∉ attractor G K i U) (ho : G.owner v = i)
    (he : w ∈ G.succ v) (hw : w ∈ K) : w ∉ attractor G K i U := by
  intro hwa
  have hc := (step_eq_iff G K (attractor G K i U) i).mp
    (attractor_correct G K U i hU).2.2.1
  apply hout (hc ?_)
  simp only [pre, Finset.mem_filter, if_pos ho]
  exact ⟨hv, ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨he, hw⟩, hwa⟩⟩⟩

theorem outside_opponent_successor (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hU : U ⊆ K) (v : Fin n) (hv : v ∈ K)
    (hout : v ∉ attractor G K i U) (ho : G.owner v ≠ i) :
    ∃ w, w ∈ G.succ v ∧ w ∈ K ∧ w ∉ attractor G K i U := by
  classical
  by_contra hnone
  have hall : G.succ v ∩ K ⊆ attractor G K i U := by
    intro w hw
    by_contra hwa
    exact hnone ⟨w, (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw).2, hwa⟩
  have hc := (step_eq_iff G K (attractor G K i U) i).mp
    (attractor_correct G K U i hU).2.2.1
  apply hout (hc ?_)
  simp only [pre, Finset.mem_filter, if_neg ho]
  exact ⟨hv, hall⟩

theorem complement_total (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hK : TotalOn G K) (hU : U ⊆ K) :
    TotalOn G (K \ attractor G K i U) := by
  intro v hv
  obtain ⟨hvK, hvA⟩ := Finset.mem_sdiff.mp hv
  by_cases ho : G.owner v = i
  · obtain ⟨w, he, hw⟩ := hK v hvK
    exact ⟨w, he, Finset.mem_sdiff.mpr
      ⟨hw, outside_owner_successor G K U i hU v w hvK hvA ho he hw⟩⟩
  · obtain ⟨w, he, hw, ha⟩ := outside_opponent_successor G K U i hU v hvK hvA ho
    exact ⟨w, he, Finset.mem_sdiff.mpr ⟨hw, ha⟩⟩

/-- One positional policy is legal on K and avoids the attractor at all
opponent-owned vertices outside it. Outside K its values are irrelevant. -/
theorem avoidance_policy (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hK : TotalOn G K) (hU : U ⊆ K) :
    ∃ tau : MemorylessStrategy (Fin n),
      (∀ v ∈ K, tau v ∈ G.succ v ∧ tau v ∈ K) ∧
      (∀ v ∈ K, G.owner v ≠ i → v ∉ attractor G K i U →
        tau v ∉ attractor G K i U) := by
  classical
  have choices (v : Fin n) : ∃ w, w ∈ G.succ v ∧ (v ∈ K → w ∈ K) ∧
      (v ∈ K → G.owner v ≠ i → v ∉ attractor G K i U →
        w ∉ attractor G K i U) := by
    by_cases hv : v ∈ K
    · by_cases hh : G.owner v ≠ i ∧ v ∉ attractor G K i U
      · obtain ⟨w, he, hw, ha⟩ := outside_opponent_successor G K U i hU v hv hh.2 hh.1
        exact ⟨w, he, fun _ => hw, fun _ _ _ => ha⟩
      · obtain ⟨w, he, hw⟩ := hK v hv
        exact ⟨w, he, fun _ => hw, fun _ ho ha => False.elim (hh ⟨ho, ha⟩)⟩
    · obtain ⟨w, he⟩ := G.total v
      exact ⟨w, he, fun hk => False.elim (hv hk),
        fun hk _ _ => False.elim (hv hk)⟩
  let tau : MemorylessStrategy (Fin n) := fun v => Classical.choose (choices v)
  have ht (v : Fin n) := Classical.choose_spec (choices v)
  exact ⟨tau, fun v hv => ⟨(ht v).1, (ht v).2.1 hv⟩,
    fun v hv ho ha => (ht v).2.2 hv ho ha⟩

/-- Every legal play staying in K and following the opponent's avoidance
policy stays outside the attractor and never visits U. No assumption on
the other player's choices beyond legality is used. -/
theorem avoidance_forever (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hK : TotalOn G K) (hU : U ⊆ K) :
    ∃ tau : MemorylessStrategy (Fin n),
      (∀ v ∈ K, tau v ∈ G.succ v ∧ tau v ∈ K) ∧
      ∀ rho : GamePlay (Fin n), validPlay G.toArena rho →
        (∀ t, rho t ∈ K) → rho 0 ∉ attractor G K i U →
        (∀ t, G.owner (rho t) ≠ i → rho (t + 1) = tau (rho t)) →
        ∀ t, rho t ∉ attractor G K i U ∧ rho t ∉ U := by
  obtain ⟨tau, hlegal, havoid⟩ := avoidance_policy G K U i hK hU
  refine ⟨tau, hlegal, ?_⟩
  intro rho hplay hinside hstart hfollow
  have hout (t : Nat) : rho t ∉ attractor G K i U := by
    induction t with
    | zero => exact hstart
    | succ t ih =>
      by_cases ho : G.owner (rho t) = i
      · exact outside_owner_successor G K U i hU (rho t) (rho (t+1))
          (hinside t) ih ho (hplay t) (hinside (t+1))
      · rw [hfollow t ho]
        exact havoid (rho t) (hinside t) ho ih
  intro t
  exact ⟨hout t, fun hu => hout t ((attractor_correct G K U i hU).1 hu)⟩

/- Finite approximation stages and least-entry ranks. -/
def stage (G : FiniteArena n) (K U : Finset (Fin n)) (i : Bool) :
    Nat → Finset (Fin n)
  | 0 => U ∩ K
  | t + 1 => step G K i (stage G K U i t)

theorem stage_mono (G : FiniteArena n) (K U : Finset (Fin n)) (i : Bool)
    {s t : Nat} (h : s ≤ t) : stage G K U i s ⊆ stage G K U i t := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step t h ih => exact ih.trans (subset_step G K (stage G K U i t) i)

theorem stage_subset_attractor (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hU : U ⊆ K) (t : Nat) :
    stage G K U i t ⊆ attractor G K i U := by
  induction t with
  | zero => exact Finset.inter_subset_left.trans (attractor_correct G K U i hU).1
  | succ t ih =>
    have h := step_mono G K (stage G K U i t) (attractor G K i U) i ih
    simpa only [stage, (attractor_correct G K U i hU).2.2.1] using h

noncomputable def entryRank (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (v : Fin n) : Nat := by
  classical
  exact if h : ∃ t, v ∈ stage G K U i t then Nat.find h else 0

theorem entryRank_spec (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (v : Fin n) (h : ∃ t, v ∈ stage G K U i t) :
    v ∈ stage G K U i (entryRank G K U i v) := by
  classical
  simp only [entryRank, dif_pos h]
  exact Nat.find_spec h

theorem entryRank_le (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (v : Fin n) (t : Nat) (h : v ∈ stage G K U i t) :
    entryRank G K U i v ≤ t := by
  classical
  have hex : ∃ t, v ∈ stage G K U i t := ⟨t, h⟩
  simp only [entryRank, dif_pos hex]
  exact Nat.find_min' hex h

/-- Leastness of the executable closure connects it to finite stages.
Finiteness supplies a common stage for every vertex having some stage. -/
theorem mem_attractor_iff_stage (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hU : U ⊆ K) (v : Fin n) :
    v ∈ attractor G K i U ↔ ∃ t, v ∈ stage G K U i t := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun w => ∃ t, w ∈ stage G K U i t
  let bound := Finset.univ.sup (entryRank G K U i)
  have hs (w : Fin n) : w ∈ S ↔ ∃ t, w ∈ stage G K U i t := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hbound : S ⊆ stage G K U i bound := by
    intro w hw
    have hr := entryRank_spec G K U i w ((hs w).mp hw)
    have hn : entryRank G K U i w ≤ bound := Finset.le_sup (Finset.mem_univ w)
    exact stage_mono G K U i hn hr
  have hu : U ⊆ S := by
    intro w hw
    exact (hs w).mpr ⟨0, Finset.mem_inter.mpr ⟨hw, hU hw⟩⟩
  have hc : pre G K i S ⊆ S := by
    intro w hw
    have hp := pre_mono G K S (stage G K U i bound) i hbound hw
    apply (hs w).mpr
    exact ⟨bound + 1, Finset.mem_union_right _ hp⟩
  constructor
  · intro hv
    exact (hs v).mp ((attractor_correct G K U i hU).2.2.2 S hu
      ((step_eq_iff G K S i).mpr hc) hv)
  · rintro ⟨t, ht⟩
    exact stage_subset_attractor G K U i hU t ht

/-- Every non-target attractor vertex has a lower-rank predecessor witness. -/
theorem ranked_predecessor (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hU : U ⊆ K) (v : Fin n)
    (hv : v ∈ attractor G K i U) (hnot : v ∉ U) :
    ∃ t, entryRank G K U i v = t + 1 ∧ v ∈ pre G K i (stage G K U i t) := by
  have hs := entryRank_spec G K U i v ((mem_attractor_iff_stage G K U i hU v).mp hv)
  cases hr : entryRank G K U i v with
  | zero =>
    rw [hr] at hs
    exact False.elim (hnot (Finset.mem_inter.mp hs).1)
  | succ t =>
    refine ⟨t, rfl, ?_⟩
    rw [hr] at hs
    rcases Finset.mem_union.mp hs with hold | hp
    · have hl := entryRank_le G K U i v t hold
      omega
    · exact hp

/-- Uniform positional choices with strict rank descent until the first target visit. -/
theorem reachability_policy (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hK : TotalOn G K) (hU : U ⊆ K) :
    ∃ sigma : MemorylessStrategy (Fin n),
      (∀ v ∈ K, sigma v ∈ G.succ v ∧ sigma v ∈ K) ∧
      (∀ v ∈ attractor G K i U, v ∉ U → G.owner v = i →
        sigma v ∈ attractor G K i U ∧
        entryRank G K U i (sigma v) < entryRank G K U i v) ∧
      (∀ v ∈ attractor G K i U, v ∉ U → G.owner v ≠ i →
        ∀ w ∈ G.succ v, w ∈ K → w ∈ attractor G K i U ∧
          entryRank G K U i w < entryRank G K U i v) := by
  classical
  have owned (v : Fin n) (hv : v ∈ attractor G K i U) (hu : v ∉ U)
      (ho : G.owner v = i) : ∃ w, w ∈ G.succ v ∧ w ∈ K ∧
        w ∈ attractor G K i U ∧ entryRank G K U i w < entryRank G K U i v := by
    obtain ⟨t, hr, hp⟩ := ranked_predecessor G K U i hU v hv hu
    simp only [pre, Finset.mem_filter, if_pos ho] at hp
    obtain ⟨w, hw⟩ := hp.2
    obtain ⟨hwlocal, hwstage⟩ := Finset.mem_inter.mp hw
    have hl := entryRank_le G K U i w t hwstage
    exact ⟨w, (Finset.mem_inter.mp hwlocal).1, (Finset.mem_inter.mp hwlocal).2,
      stage_subset_attractor G K U i hU t hwstage, by omega⟩
  have choices (v : Fin n) : ∃ w, w ∈ G.succ v ∧ (v ∈ K → w ∈ K) ∧
      (v ∈ attractor G K i U → v ∉ U → G.owner v = i →
        w ∈ attractor G K i U ∧ entryRank G K U i w < entryRank G K U i v) := by
    by_cases hh : v ∈ attractor G K i U ∧ v ∉ U ∧ G.owner v = i
    · obtain ⟨w, he, hk, ha, hr⟩ := owned v hh.1 hh.2.1 hh.2.2
      exact ⟨w, he, fun _ => hk, fun _ _ _ => ⟨ha, hr⟩⟩
    · by_cases hk : v ∈ K
      · obtain ⟨w, he, hw⟩ := hK v hk
        exact ⟨w, he, fun _ => hw, fun ha hu ho => False.elim (hh ⟨ha, hu, ho⟩)⟩
      · obtain ⟨w, he⟩ := G.total v
        exact ⟨w, he, fun h => False.elim (hk h),
          fun ha hu ho => False.elim (hh ⟨ha, hu, ho⟩)⟩
  let sigma : MemorylessStrategy (Fin n) := fun v => Classical.choose (choices v)
  have hc (v : Fin n) := Classical.choose_spec (choices v)
  refine ⟨sigma, (fun v hv => ⟨(hc v).1, (hc v).2.1 hv⟩),
    (fun v hv hu ho => (hc v).2.2 hv hu ho), ?_⟩
  intro v hv hu ho w he hk
  obtain ⟨t, hr, hp⟩ := ranked_predecessor G K U i hU v hv hu
  simp only [pre, Finset.mem_filter, if_neg ho] at hp
  have hwstage := hp.2 (Finset.mem_inter.mpr ⟨he, hk⟩)
  have hl := entryRank_le G K U i w t hwstage
  exact ⟨stage_subset_attractor G K U i hU t hwstage, by omega⟩

/-- Every compatible play in K hits U within its initial least-entry rank.
After that first visit, no assertion that U or the attractor is invariant is made. -/
theorem reaches_target (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (hK : TotalOn G K) (hU : U ⊆ K) :
    ∃ sigma : MemorylessStrategy (Fin n),
      (∀ v ∈ K, sigma v ∈ G.succ v ∧ sigma v ∈ K) ∧
      ∀ rho : GamePlay (Fin n), validPlay G.toArena rho →
        (∀ t, rho t ∈ K) → rho 0 ∈ attractor G K i U →
        (∀ t, G.owner (rho t) = i → rho (t + 1) = sigma (rho t)) →
        ∃ t, t ≤ entryRank G K U i (rho 0) ∧ rho t ∈ U := by
  classical
  obtain ⟨sigma, hlegal, hown, hopp⟩ := reachability_policy G K U i hK hU
  refine ⟨sigma, hlegal, ?_⟩
  intro rho hplay hinside hstart hfollow
  by_contra hfail
  have hbad (t : Nat) (ht : t ≤ entryRank G K U i (rho 0)) : rho t ∉ U :=
    fun hu => hfail ⟨t, ht, hu⟩
  have progress (t : Nat) (ht : t ≤ entryRank G K U i (rho 0) + 1) :
      rho t ∈ attractor G K i U ∧
      entryRank G K U i (rho t) + t ≤ entryRank G K U i (rho 0) := by
    revert ht
    induction t with
    | zero => intro ht; exact ⟨hstart, by omega⟩
    | succ t ih =>
      intro ht
      have prev := ih (by omega)
      have hu := hbad t (by omega)
      have next : rho (t+1) ∈ attractor G K i U ∧
          entryRank G K U i (rho (t+1)) < entryRank G K U i (rho t) := by
        by_cases ho : G.owner (rho t) = i
        · rw [hfollow t ho]
          exact hown (rho t) prev.1 hu ho
        · exact hopp (rho t) prev.1 hu ho (rho (t+1)) (hplay t) (hinside (t+1))
      exact ⟨next.1, by omega⟩
  have impossible := (progress (entryRank G K U i (rho 0) + 1) (by omega)).2
  omega

/- Büchi elimination: structural invariants and the retained winning region. -/

/-- Reject has no original edge leaving K. TotalOn alone is insufficient. -/
def RejectClosed (G : FiniteArena n) (K : Finset (Fin n)) : Prop :=
  ∀ v ∈ K, G.owner v = false → ∀ w ∈ G.succ v, w ∈ K

def deficient (G : FiniteArena n) (B K : Finset (Fin n)) : Finset (Fin n) :=
  K \ attractor G K true (B ∩ K)

def removal (G : FiniteArena n) (B K : Finset (Fin n)) : Finset (Fin n) :=
  attractor G K false (deficient G B K)

theorem deficient_subset (G : FiniteArena n) (B K : Finset (Fin n)) :
    deficient G B K ⊆ K := Finset.sdiff_subset

theorem removal_subset (G : FiniteArena n) (B K : Finset (Fin n)) :
    removal G B K ⊆ K :=
  (attractor_correct G K (deficient G B K) false (deficient_subset G B K)).2.1

theorem reduced_total (G : FiniteArena n) (B K : Finset (Fin n))
    (hK : TotalOn G K) : TotalOn G (K \ removal G B K) :=
  complement_total G K (deficient G B K) false hK (deficient_subset G B K)

theorem reduced_rejectClosed (G : FiniteArena n) (B K : Finset (Fin n))
    (hK : RejectClosed G K) : RejectClosed G (K \ removal G B K) := by
  intro v hv ho w he
  obtain ⟨hvK, hvR⟩ := Finset.mem_sdiff.mp hv
  have hw := hK v hvK ho w he
  exact Finset.mem_sdiff.mpr ⟨hw,
    outside_owner_successor G K (deficient G B K) false (deficient_subset G B K)
      v w hvK hvR ho he hw⟩

theorem reduction_decreases (G : FiniteArena n) (B K : Finset (Fin n))
    (hR : removal G B K ≠ ∅) : (K \ removal G B K).card < K.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.sdiff_subset, ?_⟩
  intro heq
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hR
  have hk := removal_subset G B K hv
  have hin : v ∈ K \ removal G B K := by rw [heq]; exact hk
  exact (Finset.mem_sdiff.mp hin).2 hv

theorem terminal_attractor (G : FiniteArena n) (B K : Finset (Fin n))
    (hR : removal G B K = ∅) : attractor G K true (B ∩ K) = K := by
  apply Finset.Subset.antisymm
  · exact (attractor_correct G K (B ∩ K) true Finset.inter_subset_right).2.1
  · intro v hv
    by_contra ha
    have hd : v ∈ deficient G B K := Finset.mem_sdiff.mpr ⟨hv, ha⟩
    have hr := (attractor_correct G K (deficient G B K) false
      (deficient_subset G B K)).1 hd
    change v ∈ removal G B K at hr
    rw [hR] at hr
    exact Finset.notMem_empty v hr

/-- Reference elimination, with certified structural invariants and termination.
The proof of Reject victory in removed layers is a separate obligation. -/
def eliminate (G : FiniteArena n) (B K : Finset (Fin n))
    (hK : TotalOn G K) (hC : RejectClosed G K) :
    {W : Finset (Fin n) // W ⊆ K ∧ TotalOn G W ∧ RejectClosed G W ∧
      attractor G W true (B ∩ W) = W} :=
  if hR : removal G B K = ∅ then
    ⟨K, Finset.Subset.refl _, hK, hC, terminal_attractor G B K hR⟩
  else
    let r := eliminate G B (K \ removal G B K)
      (reduced_total G B K hK) (reduced_rejectClosed G B K hC)
    ⟨r.val, r.property.1.trans Finset.sdiff_subset, r.property.2⟩
termination_by K.card
decreasing_by exact reduction_decreases G B K hR

theorem totalOn_univ (G : FiniteArena n) : TotalOn G Finset.univ := by
  intro v _
  obtain ⟨w, hw⟩ := G.total v
  exact ⟨w, hw, Finset.mem_univ w⟩

theorem rejectClosed_univ (G : FiniteArena n) : RejectClosed G Finset.univ :=
  fun _ _ _ w _ => Finset.mem_univ w

def retained (G : FiniteArena n) (B : Finset (Fin n)) : Finset (Fin n) :=
  (eliminate G B Finset.univ (totalOn_univ G) (rejectClosed_univ G)).val

theorem retained_invariants (G : FiniteArena n) (B : Finset (Fin n)) :
    TotalOn G (retained G B) ∧ RejectClosed G (retained G B) ∧
      attractor G (retained G B) true (B ∩ retained G B) = retained G B :=
  (eliminate G B Finset.univ (totalOn_univ G) (rejectClosed_univ G)).property.2

/-- A terminal region yields a progress certificate in the original arena.
RejectClosed removes the assumption that an adversary voluntarily stays in K. -/
noncomputable def terminalCertificate (G : FiniteArena n) (B K : Finset (Fin n))
    (hK : TotalOn G K) (hC : RejectClosed G K)
    (hA : attractor G K true (B ∩ K) = K) :
    BuchiProgress.Certificate G.toArena (fun v => v ∈ B) := by
  classical
  let sigma := Classical.choose (reachability_policy G K (B ∩ K) true hK
    Finset.inter_subset_right)
  have hs := Classical.choose_spec (reachability_policy G K (B ∩ K) true hK
    Finset.inter_subset_right)
  refine ⟨(fun v => v ∈ K), entryRank G K (B ∩ K) true, ?_, ?_⟩
  · intro v hv ho
    refine ⟨sigma v, (hs.1 v hv).1, (hs.1 v hv).2, ?_⟩
    intro hb
    have ha : v ∈ attractor G K true (B ∩ K) := by rw [hA]; exact hv
    exact (hs.2.1 v ha (fun hu => hb (Finset.mem_inter.mp hu).1) ho).2
  · intro v w hv ho he
    have hw := hC v hv ho w he
    refine ⟨hw, ?_⟩
    intro hb
    have ha : v ∈ attractor G K true (B ∩ K) := by rw [hA]; exact hv
    have howner : G.owner v ≠ true := by
      change G.owner v = false at ho
      intro ht
      rw [ho] at ht
      cases ht
    exact (hs.2.2 v ha (fun hu => hb (Finset.mem_inter.mp hu).1)
      howner w he hw).2

/-- One memoryless strategy wins globally from every retained vertex. -/
theorem retained_wins (G : FiniteArena n) (B : Finset (Fin n)) :
    ∃ sigma : MemorylessStrategy (Fin n), ∀ v ∈ retained G B,
      WinningStrategyAcc (buchiGame G.toArena (fun w => w ∈ B)) sigma v := by
  let h := retained_invariants G B
  let c := terminalCertificate G B (retained G B) h.1 h.2.1 h.2.2
  exact ⟨c.strategy, fun v hv => c.wins v hv⟩

theorem retained_subset_winning (G : FiniteArena n) (B : Finset (Fin n))
    (v : Fin n) (hv : v ∈ retained G B) :
    WinningRegionAcc (buchiGame G.toArena (fun w => w ∈ B)) v := by
  obtain ⟨sigma, hs⟩ := retained_wins G B
  exact ⟨sigma, hs v hv⟩

#print axioms reduced_rejectClosed
#print axioms reduction_decreases
#print axioms retained_invariants
#print axioms retained_wins
#print axioms retained_subset_winning

#print axioms mem_attractor_iff_stage
#print axioms reachability_policy
#print axioms reaches_target

#print axioms complement_total
#print axioms avoidance_forever
#print axioms attractor_correct
#print axioms remaining_decreases
end BuchiSolver
