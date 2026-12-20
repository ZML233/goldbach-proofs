import Mathlib

theorem Conjectures.Goldbach.Hpz48vCoupling : (by
  classical
  exact
    ∀ (T : Finset ℕ) (P N : ℕ → ℝ),
      (∀ i ∈ T, 0 ≤ P i ∧ 0 ≤ N i) →
      ∃ f : ℕ → ℕ → ℝ, (∀ i ∈ T, ∀ j ∈ T, 0 ≤ f i j) ∧
        (∀ i ∈ T, ∑ j ∈ T, f i j ≤ P i) ∧
        (∀ j ∈ T, ∑ i ∈ T, f i j ≤ N j) ∧
        2 * (∑ i ∈ T, ∑ j ∈ T, f i j) =
          (∑ i ∈ T, (P i + N i)) - |∑ i ∈ T, (P i - N i)|) := by
  classical
  intro T P N h
  let p := ∑ i ∈ T, P i
  let n := ∑ j ∈ T, N j
  let C := max p n
  have hp : 0 ≤ p := Finset.sum_nonneg (fun i hi => (h i hi).1)
  have hn : 0 ≤ n := Finset.sum_nonneg (fun i hi => (h i hi).2)
  have hpC : p ≤ C := le_max_left _ _
  have hnC : n ≤ C := le_max_right _ _
  by_cases hz : C = 0
  · have hp0 : p = 0 := le_antisymm (hpC.trans_eq hz) hp
    have hn0 : n = 0 := le_antisymm (hnC.trans_eq hz) hn
    refine ⟨fun _ _ => 0, fun _ _ _ _ => le_rfl, ?_, ?_, ?_⟩
    · intro i hi
      simpa only [Finset.sum_const_zero] using (h i hi).1
    · intro j hj
      simpa only [Finset.sum_const_zero] using (h j hj).2
    · simp only [Finset.sum_const_zero, mul_zero, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      change 0 = p+n-|p-n|
      rw [hp0, hn0]
      norm_num
  · have hC : 0 < C := lt_of_le_of_ne (hp.trans hpC) (Ne.symm hz)
    let f (i j : ℕ) := P i * N j / C
    have row (i : ℕ) : (∑ j ∈ T, f i j) = P i*n/C := by
      simp only [f, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, n]
    have col (j : ℕ) : (∑ i ∈ T, f i j) = p*N j/C := by
      simp only [f, div_eq_mul_inv, ← Finset.sum_mul, p]
    have mass : (∑ i ∈ T, ∑ j ∈ T, f i j) = p*n/C := by
      simp only [row, div_eq_mul_inv, ← Finset.sum_mul, p]
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj
      exact div_nonneg (mul_nonneg (h i hi).1 (h j hj).2) hC.le
    · intro i hi
      rw [row]
      exact (div_le_iff₀ hC).mpr (mul_le_mul_of_nonneg_left hnC (h i hi).1)
    · intro j hj
      rw [col]
      apply (div_le_iff₀ hC).mpr
      rw [mul_comm (N j) C]
      exact mul_le_mul_of_nonneg_right hpC (h j hj).2
    · rw [mass, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      change 2*(p*n/C) = p+n-|p-n|
      by_cases hpn : p ≤ n
      · have hc : C = n := max_eq_right hpn
        have hN : n ≠ 0 := ne_of_gt (hc ▸ hC)
        rw [hc, mul_div_cancel_right₀ _ hN, abs_of_nonpos (sub_nonpos.mpr hpn)]
        ring
      · have hnp : n ≤ p := le_of_not_ge hpn
        have hc : C = p := max_eq_left hnp
        have hP : p ≠ 0 := ne_of_gt (hc ▸ hC)
        rw [hc, mul_div_cancel_left₀ _ hP, abs_of_nonneg (sub_nonneg.mpr hnp)]
        ring
