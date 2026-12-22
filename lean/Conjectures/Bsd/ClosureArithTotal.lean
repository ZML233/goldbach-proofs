import Mathlib

theorem Conjectures.Bsd.ClosureArithTotal : (by classical exact ∀ {U N D H r E l t : ℝ}, 1 ≤ U → 0 ≤ N → 0 ≤ D → D ≤ U * N → 1 ≤ H → 1 + r ≤ U → 0 ≤ l → 0 ≤ t → Real.log D ≤ U * (1 + t) → E ≤ Real.log D + l * U → D * (Real.log D + (H + r * H + E)) + N * E ≤ N * (1000 * U ^ 2 * (H + l + t))) := by
  intro U N D H r E l t hU hN hD hd hH hr hl ht hlog he
  have hu : 0 ≤ U := by linarith
  have hh : 0 ≤ H := by linarith
  have hs : 0 ≤ H + l + t := by positivity
  have h₁ : E ≤ U * (H + l + t) := by
    linarith [mul_le_mul_of_nonneg_left hH hu]
  have h₂ : Real.log D + (H + r * H + E) ≤ 3 * U * (H + l + t) := by
    linarith [mul_le_mul_of_nonneg_right hr hh, mul_le_mul_of_nonneg_left hH hu,
      mul_nonneg hu hl, mul_nonneg hu ht]
  calc
    _ ≤ U * N * (3 * U * (H + l + t)) + N * (U * (H + l + t)) :=
      by linarith only [mul_le_mul_of_nonneg_left h₂ hD, mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 3 * U * (H + l + t)), mul_le_mul_of_nonneg_left h₁ hN]
    _ = N * ((3 * U^2 + U) * (H + l + t)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hN
      apply mul_le_mul_of_nonneg_right _ hs
      nlinarith [sq_nonneg (U - 1)]
