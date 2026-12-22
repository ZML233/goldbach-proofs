import Mathlib

theorem Conjectures.Bsd.ClosureBsdSelectionPickWeights : (by classical exact ∀ {K γ κ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hκ : 0 < κ) (hsmall : (2 + 2 * K + 2 * K ^ 3) * κ ≤ γ / 2) {n m : ℝ} (hn : 0 < n) (hm : 0 < m) {R : Type} [Fintype R] {w W d c : R → ℝ} (sw : ∑ r, w r = m) (sd : ∑ r, d r ≤ K ^ 2 * m) (sc : ∑ r, c r ≤ κ * m) (sW : γ * n * m - 2 * κ * n * m ≤ ∑ r, W r) (hw : ∀ r, 0 ≤ w r) (hd : ∀ r, 0 ≤ d r) (hc : ∀ r, 0 ≤ c r) (hW : ∀ r, W r ≤ 2 * K * n * w r), ∃ r, 0 < w r ∧ (γ / 4) * n * w r ≤ W r ∧ d r ≤ κ⁻¹ * w r ∧ c r ≤ w r) := by
  classical
  intro K γ κ hK hγ hκ hsmall n m hn hm R _ w W d c sw sd sc sW hw hd hc hW
  by_contra hno
  push_neg at hno
  have hpoint : ∀ r : R, W r ≤ (γ / 4) * n * w r + 2 * K * κ * n * d r + 2 * K * n * c r := by
    intro r
    have hnn1 : 0 ≤ (γ / 4) * n * w r := by have := hw r; positivity
    have hnn2 : 0 ≤ 2 * K * κ * n * d r := by have := hd r; positivity
    have hnn3 : 0 ≤ 2 * K * n * c r := by have := hc r; positivity
    by_cases hwr : w r = 0
    · have hW0 : W r ≤ 0 := by simpa [hwr] using hW r
      linarith
    · have hwpos : 0 < w r := lt_of_le_of_ne (hw r) (Ne.symm hwr)
      by_cases hWlo : W r < (γ / 4) * n * w r
      · linarith
      · have hWge : (γ / 4) * n * w r ≤ W r := le_of_not_gt hWlo
        by_cases hdbig : κ⁻¹ * w r < d r
        · have hwd : w r ≤ κ * d r := by
            have := mul_le_mul_of_nonneg_left hdbig.le hκ.le
            have hne : κ ≠ 0 := hκ.ne'
            field_simp [hne] at this
            linarith
          have hWbd : W r ≤ 2 * K * κ * n * d r := by
            calc W r ≤ 2 * K * n * w r := hW r
              _ ≤ 2 * K * n * (κ * d r) := mul_le_mul_of_nonneg_left hwd (by positivity)
              _ = 2 * K * κ * n * d r := by ring
          linarith
        · have hdle : d r ≤ κ⁻¹ * w r := le_of_not_gt hdbig
          have hcbig : w r < c r := hno r hwpos hWge hdle
          have hWbd : W r ≤ 2 * K * n * c r :=
            (hW r).trans (mul_le_mul_of_nonneg_left hcbig.le (by positivity))
          linarith
  have hsum_le : ∑ r : R, W r ≤
      (γ / 4) * n * (∑ r : R, w r) + 2 * K * κ * n * (∑ r : R, d r) + 2 * K * n * (∑ r : R, c r) := by
    calc ∑ r : R, W r
        ≤ ∑ r : R, ((γ / 4) * n * w r + 2 * K * κ * n * d r + 2 * K * n * c r) :=
          Finset.sum_le_sum fun r _ => hpoint r
      _ = (γ / 4) * n * (∑ r : R, w r) + 2 * K * κ * n * (∑ r : R, d r) + 2 * K * n * (∑ r : R, c r) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sw] at hsum_le
  have hd_bd : 2 * K * κ * n * (∑ r : R, d r) ≤ 2 * K ^ 3 * κ * n * m := by
    calc 2 * K * κ * n * (∑ r : R, d r)
        ≤ 2 * K * κ * n * (K ^ 2 * m) := mul_le_mul_of_nonneg_left sd (by positivity)
      _ = 2 * K ^ 3 * κ * n * m := by ring
  have hc_bd : 2 * K * n * (∑ r : R, c r) ≤ 2 * K * κ * n * m := by
    calc 2 * K * n * (∑ r : R, c r)
        ≤ 2 * K * n * (κ * m) := mul_le_mul_of_nonneg_left sc (by positivity)
      _ = 2 * K * κ * n * m := by ring
  have hnm : 0 < n * m := mul_pos hn hm
  nlinarith
