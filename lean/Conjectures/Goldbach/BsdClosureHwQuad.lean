import Mathlib

theorem Conjectures.Goldbach.BsdClosureHwQuad : (by classical exact ∀ {p a : ℝ} {z : ℂ}, 1 < p → |a| ≤ p → ‖z‖ ≤ p⁻¹ → 1 - (a : ℂ) * z + p * z ^ 2 ≠ 0) := by
  intro p a z hp ha hz h
  have hp0 : 0 < p := by linarith
  have hre : 1 - a * z.re + p * (z.re ^ 2 - z.im ^ 2) = 0 := by
    have := congr_arg Complex.re h
    simp [sq, Complex.mul_re] at this
    nlinarith
  have him : z.im * (2 * p * z.re - a) = 0 := by
    have := congr_arg Complex.im h
    simp [sq, Complex.mul_im] at this
    nlinarith
  have hnorm_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq z
  have hpz : p * ‖z‖ ≤ 1 := by
    calc p * ‖z‖ ≤ p * p⁻¹ := mul_le_mul_of_nonneg_left hz hp0.le
      _ = 1 := mul_inv_cancel₀ hp0.ne'
  rcases mul_eq_zero.mp him with hzim | hre_eq
  · have hzr : |z.re| ≤ p⁻¹ := by
      calc |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        _ ≤ p⁻¹ := hz
    have hpzr : p * |z.re| ≤ 1 := by
      calc p * |z.re| ≤ p * p⁻¹ := mul_le_mul_of_nonneg_left hzr hp0.le
        _ = 1 := mul_inv_cancel₀ hp0.ne'
    have hre' : 1 - a * z.re + p * z.re ^ 2 = 0 := by
      rw [hzim] at hre
      linarith
    have haz : a * z.re ≤ p * |z.re| := by
      calc a * z.re ≤ |a * z.re| := le_abs_self _
        _ = |a| * |z.re| := abs_mul a z.re
        _ ≤ p * |z.re| := mul_le_mul_of_nonneg_right ha (abs_nonneg z.re)
    have hpos : 0 < 1 - p * |z.re| + p * z.re ^ 2 := by
      by_cases h0 : z.re = 0
      · simp [h0]
      · have hsq : 0 < p * z.re ^ 2 := by positivity
        linarith
    linarith
  · have ha_eq : a = 2 * p * z.re := by linarith
    have h1 : p * ‖z‖ ^ 2 = 1 := by
      rw [ha_eq] at hre
      nlinarith [hnorm_sq]
    have hpinv_lt : p⁻¹ < 1 := by nlinarith [mul_inv_cancel₀ hp0.ne']
    have h2 : p * ‖z‖ ^ 2 < 1 := by
      calc p * ‖z‖ ^ 2 = (p * ‖z‖) * ‖z‖ := by ring
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hpz (norm_nonneg z)
        _ = ‖z‖ := one_mul _
        _ ≤ p⁻¹ := hz
        _ < 1 := hpinv_lt
    linarith
