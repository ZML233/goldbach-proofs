import Conjectures.TriangleLogSaving.Je05.Core0
import Conjectures.TriangleLogSaving.Je05.ED_Chk

namespace Je05
open Finset

/-- number of cells of partition `p` -/
def np (p : ℕ) : ℕ := ((range 173).filter (fun i => prt i = p)).card

lemma np0 : np 0 = 57 := by decide +kernel
lemma np1 : np 1 = 58 := by decide +kernel
lemma np2 : np 2 = 58 := by decide +kernel

lemma Aw_nat : ∀ i < 173, Aw i + 2 = np (prt i) := by decide +kernel

lemma Aw_eq {i : ℕ} (hi : i < 173) : (Aw i : ℝ) = (np (prt i) : ℝ) - 2 := by
  rw [← Aw_nat i hi]
  push_cast
  ring

/-- partition sum with a set `S` of exceptional cells, all other cells summing to `δ` -/
lemma part_minus (d : ℕ → ℝ) (δ : ℝ) {p : ℕ} (hp : p < 3) (S : Finset ℕ)
    (hS : S ⊆ (range 173).filter (fun i => prt i = p))
    (h : ∀ i < 173, prt i = p → i ∉ S → ∑ y ∈ cellT i, d y = δ) :
    ∑ i ∈ S, ∑ y ∈ cellT i, d y = ∑ y ∈ range 171, d y - ((np p : ℝ) - S.card) * δ := by
  have h1 := sum_sdiff hS (f := fun i => ∑ y ∈ cellT i, d y)
  rw [part_sum d hp] at h1
  have h2 : ∑ i ∈ (range 173).filter (fun i => prt i = p) \ S, ∑ y ∈ cellT i, d y =
      (((range 173).filter (fun i => prt i = p) \ S).card : ℝ) * δ := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_sdiff, mem_filter, mem_range] at hi
    exact h i hi.1.1 hi.1.2 hi.2
  rw [h2] at h1
  have h3 := card_sdiff_add_card_eq_card hS
  have h4 : (((range 173).filter (fun i => prt i = p) \ S).card : ℝ) + S.card = np p := by
    unfold np
    exact_mod_cast h3
  have h5 : (((range 173).filter (fun i => prt i = p) \ S).card : ℝ) = np p - S.card := by
    linarith
  rw [h5] at h1
  linarith

lemma np_ge (p : ℕ) (hp : p < 3) : (57 : ℝ) ≤ np p := by
  interval_cases p
  · rw [np0]; norm_num
  · rw [np1]; norm_num
  · rw [np2]; norm_num

/-- the special-cell expansion of `solve` -/
lemma solve_special (d : ℕ → ℝ) (δ : ℝ) {x : ℕ} (hx : x < 171) (T : Finset ℕ)
    (hT : T ⊆ range 173) (h : ∀ i < 173, i ∉ T → ∑ y ∈ cellT i, d y = δ) :
    (Delta : ℝ) * d x = δ * ∑ i ∈ range 173, (K x i : ℝ) +
      ∑ i ∈ T, (K x i : ℝ) * (∑ y ∈ cellT i, d y - δ) := by
  rw [solve d hx]
  have e1 : ∑ i ∈ range 173, (K x i : ℝ) * ∑ y ∈ cellT i, d y =
      ∑ i ∈ range 173, (δ * (K x i : ℝ) + (K x i : ℝ) * (∑ y ∈ cellT i, d y - δ)) :=
    sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ i ∈ T, (K x i : ℝ) * (∑ y ∈ cellT i, d y - δ) =
      ∑ i ∈ range 173, (K x i : ℝ) * (∑ y ∈ cellT i, d y - δ) := by
    apply sum_subset hT
    intro i hi hiT
    rw [h i (mem_range.1 hi) hiT, sub_self, mul_zero]
  rw [e1, sum_add_distrib, ← mul_sum, e2]

lemma third_part {q pa pb k : ℕ} (hq : q < 3) (hcase : (pa = 1 ∧ pb = 2 ∧ k = 0) ∨
    (pa = 0 ∧ pb = 2 ∧ k = 1) ∨ (pa = 0 ∧ pb = 1 ∧ k = 2)) (h1 : ¬ q = k) (h2 : ¬ q = pa) :
    q = pb := by omega

theorem core1_reduce (e : ℕ) (he : e < 173) (Bad : Finset ℕ) (hB : Bad ⊆ range 173) (heB : e ∉ Bad)
    (hpw : ∀ i ∈ Bad, ∀ j ∈ Bad, i ≠ j → (cellT i ∩ cellT j).Nonempty) (d : ℕ → ℝ) (δ : ℝ)
    (hδ : δ ≠ 0) (htot : ∑ x ∈ range 171, d x = 2*δ)
    (hc : ∀ i < 173, i ≠ e → i ∉ Bad → ∑ x ∈ cellT i, d x = δ) :
    ∃ pa pb k y : ℕ, ((pa = 1 ∧ pb = 2 ∧ k = 0) ∨ (pa = 0 ∧ pb = 2 ∧ k = 1) ∨
      (pa = 0 ∧ pb = 1 ∧ k = 2)) ∧ y < 171 ∧ prt e = k ∧
    ((∀ x < 171, (Delta:ℝ) * d x = δ * ((∑ i ∈ range 173, (K x i : ℝ)) -
        Aw (pt y pa) * K x (pt y pa) - Aw (pt y pb) * K x (pt y pb) - Aw e * K x e)) ∨
     (∃ z ∈ cl (pt y pa), meets (pt z k) (pt y pb) = true ∧ pt z k ≠ e ∧ ∃ τ : ℝ, ∀ x < 171,
        (Delta:ℝ) * d x = δ * ((∑ i ∈ range 173, (K x i : ℝ)) - Aw (pt y pa) * K x (pt y pa) -
          Aw (pt y pb) * K x (pt y pb) - Aw (pt z k) * K x (pt z k)) +
          τ * ((K x e : ℝ) - K x (pt z k)))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = prt e := ⟨_, rfl⟩
  -- a Bad cell in each partition other than `k`
  have hex : ∀ p < 3, p ≠ k → ∃ u ∈ Bad, prt u = p := by
    intro p hp hpk
    by_contra hno
    have h0 := part_minus d δ hp ∅ (empty_subset _) (fun i hi hpi _ => by
      apply hc i hi
      · intro hie; apply hpk; rw [← hpi, hie, hk]
      · intro hib; exact hno ⟨i, hib, hpi⟩)
    rw [sum_empty, htot, card_empty, Nat.cast_zero, sub_zero] at h0
    have := np_ge p hp
    have h2 : ((np p : ℝ) - 2) * δ = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact hδ h3
  -- the sum of a Bad cell in a partition `p ≠ k`
  have hbad : ∀ u ∈ Bad, prt u ≠ k → ∑ y ∈ cellT u, d y - δ = -((Aw u : ℝ) * δ) := by
    intro u hu hpu
    have hu' := mem_range.1 (hB hu)
    have h0 := part_minus d δ (prt_lt u) {u}
      (by intro i hi; rw [mem_singleton] at hi; subst hi; exact mem_filter.2 ⟨hB hu, rfl⟩)
      (fun i hi hpi hiu => by
        apply hc i hi
        · intro hie; apply hpu; rw [← hpi, hie, hk]
        · intro hib; exact hiu (mem_singleton.2 (bad_unique hB hpw hib hu hpi)))
    rw [sum_singleton, htot, card_singleton, Nat.cast_one] at h0
    rw [Aw_eq hu']
    linarith
  have hk3 : k < 3 := hk ▸ prt_lt e
  -- choose `pa < pb` the two other partitions
  obtain ⟨pa, pb, hcase⟩ : ∃ pa pb : ℕ, (pa = 1 ∧ pb = 2 ∧ k = 0) ∨ (pa = 0 ∧ pb = 2 ∧ k = 1) ∨
      (pa = 0 ∧ pb = 1 ∧ k = 2) := by
    interval_cases hkk : k
    · exact ⟨1, 2, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨0, 2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  have hpa : pa < 3 ∧ pa ≠ k := by omega
  have hpb : pb < 3 ∧ pb ≠ k := by omega
  have hpab : pa ≠ pb := by omega
  obtain ⟨ua, hua, hpua⟩ := hex pa hpa.1 hpa.2
  obtain ⟨ub, hub, hpub⟩ := hex pb hpb.1 hpb.2
  have hab : ua ≠ ub := by intro h; apply hpab; rw [← hpua, ← hpub, h]
  obtain ⟨y, hy⟩ := hpw ua hua ub hub hab
  rw [mem_inter] at hy
  have hua' := mem_range.1 (hB hua)
  have hub' := mem_range.1 (hB hub)
  have hy171 : y < 171 := mem_range.1 (cellT_sub hua' hy.1)
  have eua : pt y pa = ua := by rw [← hpua]; exact pt_eq_of_mem hua' hy.1
  have eub : pt y pb = ub := by rw [← hpub]; exact pt_eq_of_mem hub' hy.2
  refine ⟨pa, pb, k, y, hcase, hy171, hk.symm, ?_⟩
  rw [eua, eub]
  have hbua := hbad ua hua (by rw [hpua]; exact hpa.2)
  have hbub := hbad ub hub (by rw [hpub]; exact hpb.2)
  have hue : ua ≠ e := by intro h; apply hpa.2; rw [← hpua, h, hk]
  have hube : ub ≠ e := by intro h; apply hpb.2; rw [← hpub, h, hk]
  by_cases h3 : ∃ u ∈ Bad, prt u = k
  · -- a Bad cell `u3` in the partition of `e`
    obtain ⟨u3, hu3, hpu3⟩ := h3
    have hu3' := mem_range.1 (hB hu3)
    have hu3e : u3 ≠ e := fun h => heB (h ▸ hu3)
    obtain ⟨z, hz⟩ := hpw ua hua u3 hu3 (by intro h; apply hpa.2; rw [← hpua, h, hpu3])
    rw [mem_inter] at hz
    have ez : pt z k = u3 := by rw [← hpu3]; exact pt_eq_of_mem hu3' hz.2
    right
    refine ⟨z, mem_cellT.1 hz.1, ?_, by rw [ez]; exact hu3e, ?_⟩
    · obtain ⟨y', hy'⟩ := hpw u3 hu3 ub hub (by intro h; apply hpb.2; rw [← hpub, ← h, hpu3])
      rw [mem_inter] at hy'
      unfold meets
      rw [ez, List.any_eq_true]
      exact ⟨y', mem_cellT.1 hy'.1, List.contains_iff_mem.2 (mem_cellT.1 hy'.2)⟩
    · rw [ez]
      -- partition `k`: cells `e` and `u3` exceptional
      have h0 := part_minus d δ hk3 {e, u3}
        (by
          intro i hi
          rw [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact mem_filter.2 ⟨mem_range.2 he, hk.symm⟩
          · exact mem_filter.2 ⟨mem_range.2 hu3', hpu3⟩)
        (fun i hi hpi hiS => by
          rw [mem_insert, mem_singleton, not_or] at hiS
          apply hc i hi hiS.1
          intro hib; exact hiS.2 (bad_unique hB hpw hib hu3 (hpi.trans hpu3.symm)))
      rw [sum_pair (Ne.symm hu3e), htot, card_pair (Ne.symm hu3e)] at h0
      refine ⟨∑ y ∈ cellT e, d y - δ, fun x hx => ?_⟩
      have hT : ({ua, ub, e, u3} : Finset ℕ) ⊆ range 173 := by
        rw [insert_subset_iff, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_range.2 hua', mem_range.2 hub', mem_range.2 he, mem_range.2 hu3'⟩
      rw [solve_special d δ hx {ua, ub, e, u3} hT (fun i hi hiT => by
        simp only [mem_insert, mem_singleton, not_or] at hiT
        apply hc i hi hiT.2.2.1
        intro hib
        by_cases hpi : prt i = k
        · exact hiT.2.2.2 (bad_unique hB hpw hib hu3 (hpi.trans hpu3.symm))
        · by_cases hpia : prt i = pa
          · exact hiT.1 (bad_unique hB hpw hib hua (hpia.trans hpua.symm))
          · have hpib : prt i = pb := third_part (prt_lt i) hcase hpi hpia
            exact hiT.2.1 (bad_unique hB hpw hib hub (hpib.trans hpub.symm)))]
      have hu3a : u3 ≠ ua := by intro h; apply hpa.2; rw [← hpua, ← h, hpu3]
      have hu3b : u3 ≠ ub := by intro h; apply hpb.2; rw [← hpub, ← h, hpu3]
      rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hue, hu3a.symm⟩),
        sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hube, hu3b.symm⟩),
        sum_insert (by simp only [mem_singleton]; exact Ne.symm hu3e), sum_singleton]
      rw [hbua, hbub]
      have hAw : (Aw u3 : ℝ) = (np k : ℝ) - 2 := by rw [Aw_eq hu3', hpu3]
      have hu3s : ∑ y ∈ cellT u3, d y - δ = -((Aw u3 : ℝ) * δ) - (∑ y ∈ cellT e, d y - δ) := by
        rw [hAw]
        push_cast at h0
        linarith
      rw [hu3s]
      ring
  · -- no Bad cell in the partition of `e`
    left
    intro x hx
    have h0 := part_minus d δ hk3 {e}
      (by intro i hi; rw [mem_singleton] at hi; subst hi; exact mem_filter.2 ⟨mem_range.2 he, hk.symm⟩)
      (fun i hi hpi hie => by
        apply hc i hi (fun h => hie (mem_singleton.2 h))
        intro hib; exact h3 ⟨i, hib, hpi⟩)
    rw [sum_singleton, htot, card_singleton, Nat.cast_one] at h0
    have hbe : ∑ y ∈ cellT e, d y - δ = -((Aw e : ℝ) * δ) := by
      rw [Aw_eq he, ← hk]
      linarith
    have hT : ({ua, ub, e} : Finset ℕ) ⊆ range 173 := by
      rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_range.2 hua', mem_range.2 hub', mem_range.2 he⟩
    rw [solve_special d δ hx {ua, ub, e} hT (fun i hi hiT => by
      simp only [mem_insert, mem_singleton, not_or] at hiT
      apply hc i hi hiT.2.2
      intro hib
      by_cases hpi : prt i = k
      · exact h3 ⟨i, hib, hpi⟩
      · by_cases hpia : prt i = pa
        · exact hiT.1 (bad_unique hB hpw hib hua (hpia.trans hpua.symm))
        · have hpib : prt i = pb := third_part (prt_lt i) hcase hpi hpia
          exact hiT.2.1 (bad_unique hB hpw hib hub (hpib.trans hpub.symm)))]
    rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hue⟩),
      sum_insert (by simp only [mem_singleton]; exact hube), sum_singleton]
    rw [hbua, hbub, hbe]
    ring

end Je05
