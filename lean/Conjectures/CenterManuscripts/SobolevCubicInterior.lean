import Mathlib

theorem Conjectures.CenterManuscripts.SobolevCubicInterior : (by
  classical
  exact ∀ x : ℝ, x^3 - 9/11*x = 0 → |x| < 1) := by
  intro x hx
  have hfactor : x * (x ^ 2 - 9 / 11) = 0 := by
    calc
      x * (x ^ 2 - 9 / 11) = x ^ 3 - 9 / 11 * x := by ring
      _ = 0 := hx
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hfactor with hzero | hsquare
  · rw [hzero]
    norm_num
  · have hsq : |x| ^ 2 = 9 / 11 := by
      rw [sq_abs]
      linarith
    have hlt : |x| ^ 2 < 1 := by
      rw [hsq]
      norm_num
    nlinarith [abs_nonneg x]
