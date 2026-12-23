import Mathlib

theorem Conjectures.CenterManuscripts.EulerDenominatorBound : (by
  classical
  exact ∀ p a : ℝ, 2 ≤ p → |a| ≤ p^2 → |(-a / p^5 + 1 / p^9)| ≤ 2 / p^3 ∧ 2 / p^3 < 1) := by
  intro p a hp ha
  have hp0 : 0 < p := by linarith
  have h1 : 1 ≤ p := by linarith
  have h3 : 0 < p ^ 3 := by positivity
  have h5 : 0 < p ^ 5 := by positivity
  have h9 : 0 < p ^ 9 := by positivity
  have h39 : p ^ 3 ≤ p ^ 9 := by
    have e : p ^ 9 = p ^ 3 * p ^ 6 := by ring
    have h6 : 1 ≤ p ^ 6 := one_le_pow₀ h1
    rw [e]
    nlinarith
  constructor
  · have t1 : |(-a) / p ^ 5| ≤ 1 / p ^ 3 := by
      rw [abs_div, abs_neg, abs_of_pos h5, div_le_div_iff₀ h5 h3]
      calc |a| * p ^ 3 ≤ p ^ 2 * p ^ 3 := mul_le_mul_of_nonneg_right ha h3.le
        _ = 1 * p ^ 5 := by ring
    have t2 : |1 / p ^ 9| ≤ 1 / p ^ 3 := by
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le h3 h39
    calc |(-a) / p ^ 5 + 1 / p ^ 9| ≤ |(-a) / p ^ 5| + |1 / p ^ 9| := abs_add_le _ _
      _ ≤ 1 / p ^ 3 + 1 / p ^ 3 := add_le_add t1 t2
      _ = 2 / p ^ 3 := by ring
  · rw [div_lt_one h3]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by positivity : (0:ℝ) ≤ p ^ 2 + 2 * p + 4)]
