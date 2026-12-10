import BuchiAttractorQueue

/-!
Functional refinement of the FIFO/counter attractor to the verified
fixed-point attractor. Processed vertices are ghost proof data: they
are NOT recomputed or stored by the executable loop.

TotalOn is the same total-subarena requirement as the thesis algorithm.
No time bound or correctness of the whole model-checker is asserted here.
-/
namespace BuchiSolver.Worklist

variable {n : Nat}

def remaining (G : FiniteArena n) (K P : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) := (G.succ v ∩ K) \ P

theorem remaining_insert (G : FiniteArena n) (K P : Finset (Fin n))
    (v w : Fin n) :
    remaining G K (insert w P) v = (remaining G K P v).erase w := by
  ext z
  simp [remaining, and_assoc, and_left_comm, and_comm]

theorem remaining_zero (G : FiniteArena n) (K P : Finset (Fin n))
    (v : Fin n) (hz : (remaining G K P v).card = 0) : G.succ v ∩ K ⊆ P := by
  have he := Finset.card_eq_zero.mp hz
  intro z hz
  by_contra hp
  have hm : z ∈ remaining G K P v := Finset.mem_sdiff.mpr ⟨hz, hp⟩
  rw [he] at hm
  exact Finset.notMem_empty z hm

/-- Full boundary invariant, between processing predecessor lists. -/
structure Inv (G : FiniteArena n) (K U : Finset (Fin n)) (i : Bool)
    (s : State n) (P : Finset (Fin n)) : Prop where
  inside : marked s ⊆ K
  target : U ⊆ marked s
  processed : P ⊆ marked s
  queue : ∀ v, v ∈ s.todo.view ↔ v ∈ marked s ∧ v ∉ P
  nodup : s.todo.view.Nodup
  counters : ∀ v ∈ K, s.left[v.val] = (remaining G K P v).card
  sound : marked s ⊆ attractor G K i U
  owned : ∀ v ∈ K, G.owner v = i → (G.succ v ∩ P).Nonempty → v ∈ marked s
  opponent : ∀ v ∈ K, G.owner v ≠ i → v ∉ marked s → 0 < s.left[v.val]

theorem initial_inv (G : FiniteArena n) (K U : Finset (Fin n)) (i : Bool)
    (d : Data n) (hd : d.Realizes G K) (hK : TotalOn G K) (hU : U ⊆ K) :
    Inv G K U i (initial d U) ∅ := by
  constructor
  · simpa only [marked_initial] using hU
  · simp only [marked_initial]; exact Finset.Subset.refl _
  · exact Finset.empty_subset _
  · intro v; simp [initial, Queue.view]
  · simpa [initial, Queue.view] using vertices_nodup U
  · intro v _; simpa [initial, remaining] using hd.degree v
  · simpa only [marked_initial] using (attractor_correct G K U i hU).1
  · intro v _ _ hh
    obtain ⟨w, hw⟩ := hh
    exact False.elim (Finset.notMem_empty w (Finset.mem_inter.mp hw).2)
  · intro v hv _ _
    change 0 < d.degree[v.val]
    rw [hd.degree v]
    obtain ⟨w, he, hk⟩ := hK v hv
    exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨he, hk⟩⟩

theorem countsAfter_spec (G : FiniteArena n) (K U P : Finset (Fin n))
    (i : Bool) (d : Data n) (hd : d.Realizes G K) (s : State n)
    (h : Inv G K U i s P) (w : Fin n) (hw : w ∈ K) (hwp : w ∉ P)
    (v : Fin n) (hv : v ∈ K) :
    (countsAfter d s w)[v.val] = (remaining G K (insert w P) v).card := by
  rw [countsAfter, decrementMany_get _ _ (hd.pred_nodup w) v, h.counters v hv,
    remaining_insert]
  have hp : v ∈ d.pred[w.val] ↔ w ∈ remaining G K P v := by
    rw [hd.pred_mem]
    simp [remaining, hv, hw, hwp]
  by_cases hm : w ∈ remaining G K P v
  · rw [if_pos (hp.mpr hm), Finset.card_erase_of_mem hm]
  · rw [if_neg (fun hh => hm (hp.mp hh)), Finset.erase_eq_of_notMem hm]

/-- Removing the FIFO head removes exactly one unprocessed marked vertex. -/
theorem tail_spec (G : FiniteArena n) (K U P : Finset (Fin n)) (i : Bool)
    (s : State n) (h : Inv G K U i s P) (w : Fin n) (tail : Queue (Fin n))
    (hq : s.todo.view = w :: tail.view) :
    w ∈ marked s ∧ w ∉ P ∧ tail.view.Nodup ∧
      (∀ v, v ∈ tail.view ↔ v ∈ marked s ∧ v ∉ insert w P) := by
  have hn : (w :: tail.view).Nodup := by rw [← hq]; exact h.nodup
  have hwq : w ∈ s.todo.view := by rw [hq]; exact List.mem_cons_self
  have hw := (h.queue w).mp hwq
  refine ⟨hw.1, hw.2, (List.nodup_cons.mp hn).2, ?_⟩
  intro v
  constructor
  · intro hv
    have hvm : v ∈ s.todo.view := by rw [hq]; exact List.mem_cons_of_mem _ hv
    have hvp := (h.queue v).mp hvm
    refine ⟨hvp.1, ?_⟩
    intro hvins
    rcases Finset.mem_insert.mp hvins with he | hp
    · subst v; exact (List.nodup_cons.mp hn).1 hv
    · exact hvp.2 hp
  · rintro ⟨hva, hvp⟩
    have hvold : v ∉ P := fun hp => hvp (Finset.mem_insert_of_mem hp)
    have hvq := (h.queue v).mpr ⟨hva, hvold⟩
    rw [hq] at hvq
    rcases List.mem_cons.mp hvq with he | ht
    · exact False.elim (hvp (Finset.mem_insert.mpr (Or.inl he)))
    · exact ht

private theorem nodup_append_of_separate {α : Type} (xs ys : List α)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hsep : ∀ v, v ∈ xs → v ∈ ys → False) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hx
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hh.1 hm
      · exact hsep x List.mem_cons_self hm
    · exact ih hh.2 (fun v hv => hsep v (List.mem_cons_of_mem _ hv))

/-- Preserve the invariant using ONLY the predecessor list of the popped vertex.
The semantic proof refers to processed P, not all currently marked vertices. -/
theorem advance_inv (G : FiniteArena n) (K U P : Finset (Fin n)) (i : Bool)
    (d : Data n) (hd : d.Realizes G K) (hU : U ⊆ K)
    (s : State n) (h : Inv G K U i s P) (w : Fin n) (tail : Queue (Fin n))
    (hq : s.todo.view = w :: tail.view) :
    Inv G K U i (advance d i s w tail) (insert w P) := by
  obtain ⟨hwa, hwp, htn, ht⟩ := tail_spec G K U P i s h w tail hq
  have hwK := h.inside hwa
  have hpold : insert w P ⊆ marked s := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hp
    · exact hwa
    · exact h.processed hp
  have hm (v : Fin n) : v ∈ marked (advance d i s w tail) ↔
      v ∈ marked s ∨ v ∈ fresh d i s w := by
    rw [advance_marked]
    simp only [Finset.mem_union, List.mem_toFinset]
  have hold : marked s ⊆ marked (advance d i s w tail) :=
    fun v hv => (hm v).mpr (Or.inl hv)
  have hadd {v : Fin n} (hv : v ∈ fresh d i s w) :
      v ∈ marked (advance d i s w tail) := (hm v).mpr (Or.inr hv)
  have hinfo {v : Fin n} (hv : v ∈ fresh d i s w) :
      v ∈ K ∧ v ∉ marked s ∧
        (G.owner v = i ∨ (countsAfter d s w)[v.val] = 0) := by
    have hf := (fresh_mem d i s w v).mp hv
    refine ⟨((hd.pred_mem v w).mp hf.1).1, hf.2.1, ?_⟩
    simpa only [hd.owner v] using hf.2.2
  have hc (v : Fin n) (hv : v ∈ K) := countsAfter_spec G K U P i d hd s h w hwK hwp v hv
  constructor
  · intro v hv
    rcases (hm v).mp hv with ho | hf
    · exact h.inside ho
    · exact (hinfo hf).1
  · exact h.target.trans hold
  · exact hpold.trans hold
  · intro v
    rw [advance_view, List.mem_append, hm]
    constructor
    · intro hv
      rcases hv with hv | hv
      · have hh := (ht v).mp hv
        exact ⟨Or.inl hh.1, hh.2⟩
      · refine ⟨Or.inr hv, ?_⟩
        intro hp
        exact (hinfo hv).2.1 (hpold hp)
    · rintro ⟨hv, hp⟩
      rcases hv with hv | hv
      · exact Or.inl ((ht v).mpr ⟨hv, hp⟩)
      · exact Or.inr hv
  · rw [advance_view]
    apply nodup_append_of_separate _ _ htn
      ((hd.pred_nodup w).filter _)
    intro v hv hf
    exact (hinfo hf).2.1 ((ht v).mp hv).1
  · intro v hv
    rw [advance_left]
    exact hc v hv
  · intro v hv
    rcases (hm v).mp hv with hv | hv
    · exact h.sound hv
    · have hf := hinfo hv
      have hedge := ((hd.pred_mem v w).mp ((fresh_mem d i s w v).mp hv).1).2.2
      have hclosed := (step_eq_iff G K (attractor G K i U) i).mp
        (attractor_correct G K U i hU).2.2.1
      apply hclosed
      simp only [pre, Finset.mem_filter]
      refine ⟨hf.1, ?_⟩
      by_cases ho : G.owner v = i
      · simp only [if_pos ho]
        exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hedge, hwK⟩, h.sound hwa⟩⟩
      · simp only [if_neg ho]
        have hz : (remaining G K (insert w P) v).card = 0 := by
          rw [← hc v hf.1]
          exact hf.2.2.resolve_left ho
        have hs := remaining_zero G K (insert w P) v hz
        exact fun z hz => h.sound (hpold (hs hz))
  · intro v hvK ho hh
    by_cases hva : v ∈ marked s
    · exact hold hva
    · obtain ⟨z, hz⟩ := hh
      have he := (Finset.mem_inter.mp hz).1
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with heq | hzp
      · subst z
        apply hadd
        apply (fresh_mem d i s w v).mpr
        exact ⟨(hd.pred_mem v w).mpr ⟨hvK, hwK, he⟩, hva,
          Or.inl ((hd.owner v).trans ho)⟩
      · exact hold (h.owned v hvK ho ⟨z, Finset.mem_inter.mpr ⟨he, hzp⟩⟩)
  · intro v hvK ho hva
    rw [advance_left]
    have hnotold : v ∉ marked s := fun hv => hva (hold hv)
    by_cases hvp : v ∈ d.pred[w.val]
    · by_contra hpos
      have hz : (countsAfter d s w)[v.val] = 0 := by omega
      exact hva (hadd ((fresh_mem d i s w v).mpr ⟨hvp, hnotold, Or.inr hz⟩))
    · rw [countsAfter, decrementMany_get _ _ (hd.pred_nodup w) v, if_neg hvp]
      exact h.opponent v hvK ho hnotold

/-- An empty queue means every marked vertex was processed. The invariant
then gives closure and leastness, hence equality with the reference. -/
theorem finished_correct (G : FiniteArena n) (K U P : Finset (Fin n)) (i : Bool)
    (hU : U ⊆ K) (s : State n) (h : Inv G K U i s P) (he : s.todo.view = []) :
    marked s = attractor G K i U := by
  have hap : marked s ⊆ P := by
    intro v hv
    by_contra hp
    have hq := (h.queue v).mpr ⟨hv, hp⟩
    rw [he] at hq
    cases hq
  have hclosed : pre G K i (marked s) ⊆ marked s := by
    intro v hv
    simp only [pre, Finset.mem_filter] at hv
    by_cases hva : v ∈ marked s
    · exact hva
    · by_cases ho : G.owner v = i
      · simp only [if_pos ho] at hv
        obtain ⟨w, hw⟩ := hv.2
        have hl := Finset.mem_inter.mp hw
        exact h.owned v hv.1 ho ⟨w, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hl.1).1, hap hl.2⟩⟩
      · simp only [if_neg ho] at hv
        have hs : G.succ v ∩ K ⊆ P := fun w hw => hap (hv.2 hw)
        have hz : s.left[v.val] = 0 := by
          rw [h.counters v hv.1]
          simp only [remaining, Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.card_empty]
        have hp := h.opponent v hv.1 ho hva
        omega
  apply Finset.Subset.antisymm h.sound
  exact (attractor_correct G K U i hU).2.2.2 (marked s) h.target
    ((step_eq_iff G K (marked s) i).mpr hclosed)

theorem processed_card_lt (P : Finset (Fin n)) (w : Fin n) (hw : w ∉ P) :
    P.card < n := by
  have hb : (insert w P).card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ (insert w P))
  have hc : (insert w P).card = P.card + 1 := by simp [hw]
  omega

/-- n minus the number already processed bounds ALL remaining dequeues.
In particular the zero-fuel branch cannot leave pending work on valid input. -/
theorem run_spec (G : FiniteArena n) (K U : Finset (Fin n)) (i : Bool)
    (d : Data n) (hd : d.Realizes G K) (hU : U ⊆ K) (fuel : Nat)
    (s : State n) (P : Finset (Fin n)) (h : Inv G K U i s P)
    (hf : n - P.card ≤ fuel) :
    (run d i fuel s).todo.view = [] ∧ marked (run d i fuel s) = attractor G K i U := by
  induction fuel generalizing s P with
  | zero =>
    have he : s.todo.view = [] := by
      cases hp : s.todo.pop with
      | none => exact Queue.pop_none s.todo hp
      | some pair =>
        rcases pair with ⟨w, tail⟩
        have hq := Queue.pop_some s.todo tail w hp
        have hx := (tail_spec G K U P i s h w tail hq).2.1
        have hc := processed_card_lt P w hx
        omega
    exact ⟨he, finished_correct G K U P i hU s h he⟩
  | succ fuel ih =>
    cases hp : s.todo.pop with
    | none =>
      have he := Queue.pop_none s.todo hp
      simpa only [run, hp] using
        And.intro he (finished_correct G K U P i hU s h he)
    | some pair =>
      rcases pair with ⟨w, tail⟩
      have hq := Queue.pop_some s.todo tail w hp
      have hx := (tail_spec G K U P i s h w tail hq).2.1
      have hc := processed_card_lt P w hx
      have hi := advance_inv G K U P i d hd hU s h w tail hq
      have hb : n - (insert w P).card ≤ fuel := by
        have he : (insert w P).card = P.card + 1 := by simp [hx]
        omega
      simpa only [run, hp] using ih (advance d i s w tail) (insert w P) hi hb

theorem attractorPrepared_correct (G : FiniteArena n) (K U : Finset (Fin n))
    (i : Bool) (d : Data n) (hd : d.Realizes G K) (hK : TotalOn G K) (hU : U ⊆ K) :
    attractorPrepared d i U = attractor G K i U := by
  exact (run_spec G K U i d hd hU n (initial d U) ∅
    (initial_inv G K U i d hd hK hU) (by simp)).2

/-- Functional equality for every current TOTAL subarena, including empty K.
Out-of-K targets are intersected away by both executable implementations. -/
theorem attractorQueue_correct (G : FiniteArena n) (K : Finset (Fin n))
    (i : Bool) (U : Finset (Fin n)) (hK : TotalOn G K) :
    attractorQueue G K i U = attractor G K i U := by
  unfold attractorQueue
  rw [attractorPrepared_correct G K (U ∩ K) i (prepare G K)
    (prepare_realizes G K) hK Finset.inter_subset_right]
  have he : (U ∩ K) ∩ K = U ∩ K := by
    ext v
    simp
  have hs : (⟨(U ∩ K) ∩ K, Finset.inter_subset_right⟩ :
      {X : Finset (Fin n) // X ⊆ K}) = ⟨U ∩ K, Finset.inter_subset_right⟩ :=
    Subtype.ext he
  exact congrArg (fun X : {X : Finset (Fin n) // X ⊆ K} =>
    (close G K i X.val X.property).val) hs

/-- Explicit no-truncation theorem for the effective adapter. -/
theorem attractorQueue_drains (G : FiniteArena n) (K : Finset (Fin n))
    (i : Bool) (U : Finset (Fin n)) (hK : TotalOn G K) :
    (run (prepare G K) i n (initial (prepare G K) (U ∩ K))).todo.view = [] :=
  (run_spec G K (U ∩ K) i (prepare G K) (prepare_realizes G K)
    Finset.inter_subset_right n (initial (prepare G K) (U ∩ K)) ∅
    (initial_inv G K (U ∩ K) i (prepare G K) (prepare_realizes G K) hK
      Finset.inter_subset_right) (by simp)).1

namespace Regression

def splitArena : FiniteArena 3 where
  owner := fun _ => false
  succ := fun v => if v = 0 then {1, 2} else {v}
  total v := by by_cases h : v = 0 <;> simp [h]

def chainArena : FiniteArena 3 where
  owner := fun _ => true
  succ := fun v => {if v = 0 then 1 else 2}
  total v := by simp

def emptyArena : FiniteArena 0 where
  owner := Fin.elim0
  succ := Fin.elim0
  total v := Fin.elim0 v

-- Opponent waits for BOTH successors; player needs only ONE.
example : attractorQueue splitArena Finset.univ true {1} = {1} := by decide
example : attractorQueue splitArena Finset.univ false {1} = {0, 1} := by decide
example : attractorQueue splitArena Finset.univ true {1, 2} = Finset.univ := by decide
-- The edge to 2 is outside the current K and must not keep the counter positive.
example : attractorQueue splitArena {0, 1} true {1} = {0, 1} := by decide
-- Targets outside K are ignored, not added to the result.
example : attractorQueue splitArena {0, 1} true {1, 2} = {0, 1} := by decide
example : attractorQueue chainArena Finset.univ true {2} = Finset.univ := by decide
example : attractorQueue splitArena Finset.univ true ∅ = ∅ := by decide
example : attractorQueue emptyArena ∅ true ∅ = ∅ := by decide

end Regression

#print axioms initial_inv
#print axioms countsAfter_spec
#print axioms advance_inv
#print axioms finished_correct
#print axioms run_spec
#print axioms attractorPrepared_correct
#print axioms attractorQueue_correct
#print axioms attractorQueue_drains
end BuchiSolver.Worklist
