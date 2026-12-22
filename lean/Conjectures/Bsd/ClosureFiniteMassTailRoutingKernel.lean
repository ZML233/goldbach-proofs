import Mathlib

namespace ClosureFiniteMassTailRoutingKernelProof

private lemma routing_by_card {Y : Type} [Fintype Y] (v : Y → ℕ) (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y) :
    ∀ (m : ℕ) (s : Finset ℕ), s.card = m →
      (∀ k ∈ s, (∑ n ∈ s with k ≤ n, p n) ≤ ∑ y with k ≤ v y, q y) →
      ∃ f : ℕ → Y → ℝ, (∀ n y, 0 ≤ f n y) ∧ (∀ n y, f n y ≠ 0 → n ≤ v y) ∧
        (∀ n ∈ s, ∑ y, f n y = p n) ∧ (∀ y, ∑ n ∈ s, f n y ≤ q y)
  | 0, s, hcard, _ => by
      have hs : s = ∅ := Finset.card_eq_zero.mp hcard
      subst hs
      refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => False.elim (h rfl), ?_, ?_⟩
      · intro n hn
        simp at hn
      · intro y
        simp [hq y]
  | m + 1, s, hcard, htail => by
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      let k : ℕ := s.min' hs_ne
      have hk_mem : k ∈ s := Finset.min'_mem s hs_ne
      have hk_le : ∀ n ∈ s, k ≤ n := fun n hn => Finset.min'_le s n hn
      let s' : Finset ℕ := s.erase k
      have hk_notMem : k ∉ s' := by simp [s']
      have hs_ins : insert k s' = s := Finset.insert_erase hk_mem
      have hs'_card : s'.card = m := by
        have h1 : (insert k s').card = s'.card + 1 := Finset.card_insert_of_notMem hk_notMem
        rw [hs_ins] at h1
        omega
      have htail' : ∀ j ∈ s', (∑ n ∈ s' with j ≤ n, p n) ≤ ∑ y with j ≤ v y, q y := by
        intro j hj
        have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
        have hj_ne : j ≠ k := Finset.ne_of_mem_erase hj
        have hk_lt_j : k < j := lt_of_le_of_ne (hk_le j hj_s) hj_ne.symm
        have hfilt : s'.filter (fun n => j ≤ n) = s.filter (fun n => j ≤ n) := by
          ext n
          simp only [s', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hns⟩, hjn⟩
            exact ⟨hns, hjn⟩
          · rintro ⟨hns, hjn⟩
            exact ⟨⟨by omega, hns⟩, hjn⟩
        rw [hfilt]
        exact htail j hj_s
      rcases routing_by_card v p hp q hq m s' hs'_card htail' with
        ⟨f₀, hf₀_nonneg, hf₀_supp, hf₀_row, hf₀_col⟩
      let rem : Y → ℝ := fun y => if k ≤ v y then q y - ∑ n ∈ s', f₀ n y else 0
      let total : ℝ := ∑ y, rem y
      have hrem_nonneg : ∀ y, 0 ≤ rem y := by
        intro y
        dsimp only [rem]
        split_ifs with hky
        · exact sub_nonneg.mpr (hf₀_col y)
        · exact le_rfl
      have htotal_nonneg : 0 ≤ total := Finset.sum_nonneg fun y _ => hrem_nonneg y
      have hpk_le_total : p k ≤ total := by
        have hfilt_s : s.filter (fun n => k ≤ n) = s := by
          ext n
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact hk_le n
        have htail_k := htail k hk_mem
        rw [hfilt_s, ← hs_ins, Finset.sum_insert hk_notMem] at htail_k
        have hsum_s' : ∑ n ∈ s', p n = ∑ y with k ≤ v y, ∑ n ∈ s', f₀ n y := by
          have h1 : ∑ n ∈ s', p n = ∑ n ∈ s', ∑ y, f₀ n y :=
            Finset.sum_congr rfl fun n hn => (hf₀_row n hn).symm
          rw [h1, Finset.sum_comm]
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs with hky
          · rfl
          · symm
            refine Finset.sum_eq_zero fun n hn => ?_
            by_contra hne
            have hkn : k ≤ n := hk_le n (Finset.mem_of_mem_erase hn)
            have hnvy : n ≤ v y := hf₀_supp n y hne
            exact hky (le_trans hkn hnvy)
        have htotal_eq : total = (∑ y with k ≤ v y, q y) - ∑ y with k ≤ v y, ∑ n ∈ s', f₀ n y := by
          dsimp only [total, rem]
          rw [← Finset.sum_filter, Finset.sum_sub_distrib]
        linarith
      let row_k : Y → ℝ := fun y => if total = 0 then 0 else (p k / total) * rem y
      let f : ℕ → Y → ℝ := fun n y => if n = k then row_k y else f₀ n y
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · intro n y
        dsimp only [f, row_k]
        split_ifs with hnk ht0
        · exact le_rfl
        · exact mul_nonneg (div_nonneg (hp k) htotal_nonneg) (hrem_nonneg y)
        · exact hf₀_nonneg n y
      · intro n y hne
        dsimp only [f, row_k] at hne
        by_cases hnk : n = k
        · subst hnk
          simp only [↓reduceIte] at hne
          by_cases ht0 : total = 0
          · simp [ht0] at hne
          · simp only [ht0, ↓reduceIte] at hne
            have hrem_ne : rem y ≠ 0 := right_ne_zero_of_mul hne
            by_contra hnot
            have : rem y = 0 := by simp [rem, hnot]
            exact hrem_ne this
        · simp only [hnk, ↓reduceIte] at hne
          exact hf₀_supp n y hne
      · intro n hn
        rw [← hs_ins, Finset.mem_insert] at hn
        rcases hn with rfl | hns'
        · have hfk : (fun y => f k y) = row_k := by
            funext y
            simp [f]
          rw [hfk]
          dsimp only [row_k]
          by_cases ht0 : total = 0
          · have hpk0 : p k = 0 := le_antisymm (ht0 ▸ hpk_le_total) (hp k)
            simp [ht0, hpk0]
          · simp only [ht0, ↓reduceIte, ← Finset.mul_sum]
            exact div_mul_cancel₀ (p k) ht0
        · have hne : n ≠ k := Finset.ne_of_mem_erase hns'
          have hfn : (fun y => f n y) = fun y => f₀ n y := by
            funext y
            simp [f, hne]
          rw [hfn]
          exact hf₀_row n hns'
      · intro y
        rw [← hs_ins, Finset.sum_insert hk_notMem]
        have hfk : f k y = row_k y := by simp [f]
        have hsum_rest : ∑ n ∈ s', f n y = ∑ n ∈ s', f₀ n y := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hne : n ≠ k := Finset.ne_of_mem_erase hn
          simp [f, hne]
        rw [hfk, hsum_rest]
        have hrow_le : row_k y ≤ q y - ∑ n ∈ s', f₀ n y := by
          dsimp only [row_k]
          by_cases ht0 : total = 0
          · simp only [ht0, ↓reduceIte]
            exact sub_nonneg.mpr (hf₀_col y)
          · simp only [ht0, ↓reduceIte]
            have htotal_pos : 0 < total := lt_of_le_of_ne htotal_nonneg (Ne.symm ht0)
            have hdiv_le : p k / total ≤ 1 := (div_le_one htotal_pos).mpr hpk_le_total
            have h1 : (p k / total) * rem y ≤ 1 * rem y :=
              mul_le_mul_of_nonneg_right hdiv_le (hrem_nonneg y)
            have h2 : rem y ≤ q y - ∑ n ∈ s', f₀ n y := by
              dsimp only [rem]
              split_ifs with hky
              · exact le_rfl
              · exact sub_nonneg.mpr (hf₀_col y)
            linarith
        linarith

end ClosureFiniteMassTailRoutingKernelProof

open ClosureFiniteMassTailRoutingKernelProof in
theorem Conjectures.Bsd.ClosureFiniteMassTailRoutingKernel : (by classical exact ∀ {Y : Type} [Fintype Y] (v : Y → ℕ) (p : ℕ → ℝ), (∀ n, 0 ≤ p n) → ∀ (q : Y → ℝ), (∀ y, 0 ≤ q y) → ∀ (s : Finset ℕ), (∀ k ∈ s, (∑ n ∈ s with k ≤ n, p n) ≤ ∑ y with k ≤ v y, q y) → ∃ f : ℕ → Y → ℝ, (∀ n y, 0 ≤ f n y) ∧ (∀ n y, f n y ≠ 0 → n ≤ v y) ∧ (∀ n ∈ s, ∑ y, f n y = p n) ∧ (∀ y, ∑ n ∈ s, f n y ≤ q y)) := by
  intro Y _ v p hp q hq s htail
  exact routing_by_card v p hp q hq s.card s rfl htail
