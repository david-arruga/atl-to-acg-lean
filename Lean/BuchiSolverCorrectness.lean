import BuchiSolver

/-!
Correctness of the finite reference Büchi solver.

The existing solver proves that Accept wins on its retained region. This
module certifies the complementary region in the ORIGINAL arena. Earlier
removed layers have lower ranks; within a new layer Reject first attracts
to the deficient set and then avoids Büchi. No determinacy axiom is used.

The policies and ranks below are mathematical witnesses, not an executable
strategy extractor or a complexity analysis of the fixed-point algorithm.
-/
namespace BuchiSolver

variable {n : Nat}

/-- A nonincreasing natural rank which decreases at every Büchi visit
precludes infinitely many such visits. No uniform bound on play length
or finiteness of the underlying vertex type is assumed. -/
theorem not_buchi_of_reject_rank {V : Type} (F : V → Prop)
    (rho : GamePlay V) (r : V → Nat)
    (hle : ∀ t, r (rho (t + 1)) ≤ r (rho t))
    (hlt : ∀ t, F (rho t) → r (rho (t + 1)) < r (rho t)) :
    ¬ buchiCondition F rho := by
  classical
  have hmono (a b : Nat) (hab : a ≤ b) : r (rho b) ≤ r (rho a) := by
    induction hab with
    | refl => exact Nat.le_refl _
    | @step b hab ih => exact (hle b).trans ih
  have hex : ∃ m : Nat, ∃ t : Nat, r (rho t) = m := ⟨r (rho 0), 0, rfl⟩
  obtain ⟨t0, ht0⟩ := Nat.find_spec hex
  intro hb
  obtain ⟨t, ht, hF⟩ := hb t0
  have hlow : Nat.find hex ≤ r (rho (t + 1)) :=
    Nat.find_min' hex ⟨t + 1, rfl⟩
  have hupp := hmono t0 t ht
  have hdrop := hlt t hF
  omega

/-- A certificate of Reject victory OUTSIDE the current set K.
Accept's condition quantifies over every ORIGINAL successor. Reject's
condition gives a legal original successor. Ranks never increase, and
every visit to B strictly decreases the rank. -/
structure RejectCertificate (G : FiniteArena n) (B K : Finset (Fin n)) where
  rank : Fin n → Nat
  accept : ∀ v, v ∉ K → G.owner v = true → ∀ w ∈ G.succ v,
    w ∉ K ∧ rank w ≤ rank v ∧ (v ∈ B → rank w < rank v)
  reject : ∀ v, v ∉ K → G.owner v = false →
    ∃ w, w ∈ G.succ v ∧ w ∉ K ∧ rank w ≤ rank v ∧ (v ∈ B → rank w < rank v)

/-- A certificate supplies ONE globally legal positional strategy,
winning from every vertex outside K. -/
theorem RejectCertificate.wins (G : FiniteArena n) (B K : Finset (Fin n))
    (c : RejectCertificate G B K) :
    ∃ tau : MemorylessStrategy (Fin n), ∀ v, v ∉ K →
      WinningStrategyRej (buchiGame G.toArena (fun w => w ∈ B)) tau v := by
  classical
  have choices (v : Fin n) : ∃ w, w ∈ G.succ v ∧
      (v ∉ K → G.owner v = false →
        w ∉ K ∧ c.rank w ≤ c.rank v ∧ (v ∈ B → c.rank w < c.rank v)) := by
    by_cases hv : v ∉ K
    · by_cases ho : G.owner v = false
      · obtain ⟨w, he, hw, hle, hlt⟩ := c.reject v hv ho
        exact ⟨w, he, fun _ _ => ⟨hw, hle, hlt⟩⟩
      · obtain ⟨w, he⟩ := G.total v
        exact ⟨w, he, fun _ h => False.elim (ho h)⟩
    · obtain ⟨w, he⟩ := G.total v
      exact ⟨w, he, fun h _ => False.elim (hv h)⟩
  let tau : MemorylessStrategy (Fin n) := fun v => Classical.choose (choices v)
  have spec (v : Fin n) := Classical.choose_spec (choices v)
  refine ⟨tau, ?_⟩
  intro v hv
  constructor
  · intro w _
    exact (spec w).1
  · rintro rho ⟨hinit, hcons⟩
    have next (t : Nat) (hout : rho t ∉ K) :
        rho (t + 1) ∉ K ∧ c.rank (rho (t + 1)) ≤ c.rank (rho t) ∧
          (rho t ∈ B → c.rank (rho (t + 1)) < c.rank (rho t)) := by
      by_cases ho : G.owner (rho t) = false
      · rw [hcons.2 t ho]
        exact (spec (rho t)).2 hout ho
      · have ha : G.owner (rho t) = true := by
          cases h : G.owner (rho t) with
          | false => exact False.elim (ho h)
          | true => rfl
        exact c.accept (rho t) hout ha (rho (t + 1)) (hcons.1 t)
    have outside (t : Nat) : rho t ∉ K := by
      induction t with
      | zero => simpa only [hinit] using hv
      | succ t ih => exact (next t ih).1
    exact not_buchi_of_reject_rank (fun w => w ∈ B) rho c.rank
      (fun t => (next t (outside t)).2.1)
      (fun t => (next t (outside t)).2.2)

theorem deficient_not_buchi (G : FiniteArena n) (B K : Finset (Fin n))
    (v : Fin n) (hv : v ∈ deficient G B K) : v ∉ B := by
  obtain ⟨hk, ha⟩ := Finset.mem_sdiff.mp hv
  intro hb
  exact ha ((attractor_correct G K (B ∩ K) true Finset.inter_subset_right).1
    (Finset.mem_inter.mpr ⟨hb, hk⟩))

theorem deficient_in_removal (G : FiniteArena n) (B K : Finset (Fin n))
    (v : Fin n) (hv : v ∈ deficient G B K) : v ∈ removal G B K :=
  (attractor_correct G K (deficient G B K) false (deficient_subset G B K)).1 hv

theorem deficient_rank_zero (G : FiniteArena n) (B K : Finset (Fin n))
    (v : Fin n) (hv : v ∈ deficient G B K) :
    entryRank G K (deficient G B K) false v = 0 := by
  have h := entryRank_le G K (deficient G B K) false v 0
    (Finset.mem_inter.mpr ⟨hv, deficient_subset G B K hv⟩)
  omega

/-- Extend a losing certificate by ONE removal layer. A move leaving K
enters the old certified region with strictly smaller rank; such moves
are not excluded by a hypothesis that the adversary stays inside K. -/
theorem grow_reject_certificate (G : FiniteArena n) (B K : Finset (Fin n))
    (hK : TotalOn G K) (c : RejectCertificate G B K) :
    Nonempty (RejectCertificate G B (K \ removal G B K)) := by
  classical
  obtain ⟨sigma, hlegal, hreach, hother⟩ :=
    reachability_policy G K (deficient G B K) false hK (deficient_subset G B K)
  let M := Finset.univ.sup c.rank
  let localRank := entryRank G K (deficient G B K) false
  let r : Fin n → Nat := fun v => if v ∈ K then M + 1 + localRank v else c.rank v
  have rold (v : Fin n) (hv : v ∉ K) : r v = c.rank v := by
    simp only [r, if_neg hv]
  have rnew (v : Fin n) (hv : v ∈ K) : r v = M + 1 + localRank v := by
    simp only [r, if_pos hv]
  have outside_new (v : Fin n) (hv : v ∉ K) : v ∉ K \ removal G B K :=
    fun h => hv (Finset.mem_sdiff.mp h).1
  have removed_new (v : Fin n) (hv : v ∈ removal G B K) :
      v ∉ K \ removal G B K := fun h => (Finset.mem_sdiff.mp h).2 hv
  have exit_drop (v w : Fin n) (hv : v ∈ K) (hw : w ∉ K) : r w < r v := by
    rw [rold w hw, rnew v hv]
    have hm : c.rank w ≤ M := Finset.le_sup (Finset.mem_univ w)
    omega
  have old_step (v w : Fin n) (hv : v ∉ K)
      (h : w ∉ K ∧ c.rank w ≤ c.rank v ∧ (v ∈ B → c.rank w < c.rank v)) :
      w ∉ K \ removal G B K ∧ r w ≤ r v ∧ (v ∈ B → r w < r v) := by
    refine ⟨outside_new w h.1, ?_⟩
    rw [rold w h.1, rold v hv]
    exact h.2
  have exit_step (v w : Fin n) (hv : v ∈ K) (hw : w ∉ K) :
      w ∉ K \ removal G B K ∧ r w ≤ r v ∧ (v ∈ B → r w < r v) :=
    ⟨outside_new w hw, (exit_drop v w hv hw).le, fun _ => exit_drop v w hv hw⟩
  have descent_step (v w : Fin n) (hv : v ∈ K) (hw : w ∈ removal G B K)
      (hr : localRank w < localRank v) :
      w ∉ K \ removal G B K ∧ r w ≤ r v ∧ (v ∈ B → r w < r v) := by
    have hlt : r w < r v := by
      rw [rnew w (removal_subset G B K hw), rnew v hv]
      omega
    exact ⟨removed_new w hw, hlt.le, fun _ => hlt⟩
  have deficient_step (v w : Fin n) (hv : v ∈ deficient G B K)
      (hw : w ∈ deficient G B K) :
      w ∉ K \ removal G B K ∧ r w ≤ r v ∧ (v ∈ B → r w < r v) := by
    have hv0 : localRank v = 0 := deficient_rank_zero G B K v hv
    have hw0 : localRank w = 0 := deficient_rank_zero G B K w hw
    have hle : r w ≤ r v := by
      rw [rnew w (deficient_subset G B K hw), rnew v (deficient_subset G B K hv),
        hw0, hv0]
    exact ⟨removed_new w (deficient_in_removal G B K w hw), hle,
      fun hb => False.elim (deficient_not_buchi G B K v hv hb)⟩
  refine ⟨{ rank := r, accept := ?_, reject := ?_ }⟩
  · intro v hv ho w he
    by_cases hvK : v ∈ K
    · have hvR : v ∈ removal G B K := by
        by_contra hr
        exact hv (Finset.mem_sdiff.mpr ⟨hvK, hr⟩)
      by_cases hwK : w ∈ K
      · by_cases hvD : v ∈ deficient G B K
        · have hwD : w ∈ deficient G B K := Finset.mem_sdiff.mpr ⟨hwK,
            outside_owner_successor G K (B ∩ K) true Finset.inter_subset_right
              v w hvK (Finset.mem_sdiff.mp hvD).2 ho he hwK⟩
          exact deficient_step v w hvD hwD
        · have hne : G.owner v ≠ false := by
            intro hf
            rw [ho] at hf
            cases hf
          have hh := hother v hvR hvD hne w he hwK
          exact descent_step v w hvK hh.1 hh.2
      · exact exit_step v w hvK hwK
    · exact old_step v w hvK (c.accept v hvK ho w he)
  · intro v hv ho
    by_cases hvK : v ∈ K
    · have hvR : v ∈ removal G B K := by
        by_contra hr
        exact hv (Finset.mem_sdiff.mpr ⟨hvK, hr⟩)
      by_cases hvD : v ∈ deficient G B K
      · have hne : G.owner v ≠ true := by
          intro ht
          rw [ho] at ht
          cases ht
        obtain ⟨w, he, hwK, hwA⟩ :=
          outside_opponent_successor G K (B ∩ K) true Finset.inter_subset_right
            v hvK (Finset.mem_sdiff.mp hvD).2 hne
        have hwD : w ∈ deficient G B K := Finset.mem_sdiff.mpr ⟨hwK, hwA⟩
        exact ⟨w, he, deficient_step v w hvD hwD⟩
      · have hh := hreach v hvR hvD ho
        exact ⟨sigma v, (hlegal v hvK).1, descent_step v (sigma v) hvK hh.1 hh.2⟩
    · obtain ⟨w, he, hw, hle, hlt⟩ := c.reject v hvK ho
      exact ⟨w, he, old_step v w hvK ⟨hw, hle, hlt⟩⟩

/-- Follow the ACTUAL terminating elimination, accumulating certificates
for its removed layers. No new solver or assumed region equality is used. -/
theorem eliminate_reject_certificate (G : FiniteArena n) (B K : Finset (Fin n))
    (hK : TotalOn G K) (hC : RejectClosed G K) (c : RejectCertificate G B K) :
    Nonempty (RejectCertificate G B (eliminate G B K hK hC).val) := by
  classical
  by_cases hR : removal G B K = ∅
  · rw [eliminate, dif_pos hR]
    exact ⟨c⟩
  · rw [eliminate, dif_neg hR]
    obtain ⟨d⟩ := grow_reject_certificate G B K hK c
    exact eliminate_reject_certificate G B (K \ removal G B K)
      (reduced_total G B K hK) (reduced_rejectClosed G B K hC) d
termination_by K.card
decreasing_by exact reduction_decreases G B K hR

/-- The initially removed region is empty, so its certificate is vacuous.
After elimination it certifies exactly the complement of retained. -/
theorem retained_reject_certificate (G : FiniteArena n) (B : Finset (Fin n)) :
    Nonempty (RejectCertificate G B (retained G B)) := by
  let c : RejectCertificate G B Finset.univ := {
    rank := fun _ => 0
    accept := fun v hv => False.elim (hv (Finset.mem_univ v))
    reject := fun v hv => False.elim (hv (Finset.mem_univ v)) }
  exact eliminate_reject_certificate G B Finset.univ
    (totalOn_univ G) (rejectClosed_univ G) c

/-- ONE positional Reject strategy wins from all vertices discarded by the
reference solver, in the original arena rather than a restricted subarena. -/
theorem removed_wins (G : FiniteArena n) (B : Finset (Fin n)) :
    ∃ tau : MemorylessStrategy (Fin n), ∀ v, v ∉ retained G B →
      WinningStrategyRej (buchiGame G.toArena (fun w => w ∈ B)) tau v := by
  obtain ⟨c⟩ := retained_reject_certificate G B
  exact RejectCertificate.wins G B (retained G B) c

theorem retained_iff_winning (G : FiniteArena n) (B : Finset (Fin n))
    (v : Fin n) :
    v ∈ retained G B ↔ WinningRegionAcc (buchiGame G.toArena (fun w => w ∈ B)) v := by
  constructor
  · exact retained_subset_winning G B v
  · intro ha
    by_contra hv
    obtain ⟨tau, ht⟩ := removed_wins G B
    exact winningRegions_disjoint (buchiGame G.toArena (fun w => w ∈ B)) v
      ⟨ha, ⟨tau, ht v hv⟩⟩

theorem not_retained_iff_reject_winning (G : FiniteArena n) (B : Finset (Fin n))
    (v : Fin n) :
    v ∉ retained G B ↔ WinningRegionRej (buchiGame G.toArena (fun w => w ∈ B)) v := by
  constructor
  · intro hv
    obtain ⟨tau, ht⟩ := removed_wins G B
    exact ⟨tau, ht v hv⟩
  · intro hr hv
    exact winningRegions_disjoint (buchiGame G.toArena (fun w => w ∈ B)) v
      ⟨retained_subset_winning G B v hv, hr⟩

/-- Complete region correctness of the terminating finite reference solver. -/
theorem solver_correct (G : FiniteArena n) (B : Finset (Fin n)) (v : Fin n) :
    (v ∈ retained G B ↔ WinningRegionAcc (buchiGame G.toArena (fun w => w ∈ B)) v) ∧
    (v ∉ retained G B ↔ WinningRegionRej (buchiGame G.toArena (fun w => w ∈ B)) v) :=
  ⟨retained_iff_winning G B v, not_retained_iff_reject_winning G B v⟩

/-- Uniform positional determinacy is DERIVED for FiniteArena n and B,
including the empty arena. It is not assumed to prove the solver. -/
theorem finite_buchi_positional_determinacy (G : FiniteArena n)
    (B : Finset (Fin n)) : BuchiPositionalDeterminacy G.toArena (fun w => w ∈ B) := by
  obtain ⟨sigma, hs⟩ := retained_wins G B
  obtain ⟨tau, ht⟩ := removed_wins G B
  refine ⟨sigma, tau, ?_⟩
  intro v
  by_cases hv : v ∈ retained G B
  · exact Or.inl (hs v hv)
  · exact Or.inr (ht v hv)

#print axioms not_buchi_of_reject_rank
#print axioms RejectCertificate.wins
#print axioms deficient_rank_zero
#print axioms grow_reject_certificate
#print axioms eliminate_reject_certificate
#print axioms retained_reject_certificate
#print axioms removed_wins
#print axioms retained_iff_winning
#print axioms not_retained_iff_reject_winning
#print axioms solver_correct
#print axioms finite_buchi_positional_determinacy

end BuchiSolver
