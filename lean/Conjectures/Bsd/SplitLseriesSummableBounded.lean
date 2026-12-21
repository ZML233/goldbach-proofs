import Mathlib

theorem Conjectures.Bsd.SplitLseriesSummableBounded : (by classical exact ∀ (f : ℕ → ℂ) (m : ℝ) (s : ℂ), (∀ n, n ≠ 0 → ‖f n‖ ≤ m) → 1 < s.re → LSeriesSummable f s) := by
  intro f m s hb hs
  have h1 : Summable (fun n : ℕ => m / (n : ℝ) ^ s.re) :=
    (Real.summable_nat_rpow_inv.mpr hs).mul_left m |>.congr (fun n => by ring)
  apply Summable.of_norm_bounded h1
  intro n
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
    by_cases hm : 0 ≤ m
    · positivity
    · have : (0 : ℝ) ≤ m := le_trans (norm_nonneg (f 1)) (hb 1 one_ne_zero)
      linarith
  · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    exact div_le_div_of_nonneg_right (hb n hn) (by positivity)
