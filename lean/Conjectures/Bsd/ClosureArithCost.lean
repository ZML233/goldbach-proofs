import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Bsd.ClosureArithCost : (by classical exact ∀ {U H r y j k a t : ℝ}, 1 ≤ U → 1 ≤ H → 1 + r ≤ U → 0 ≤ y → 0 ≤ j → 100 * (1 + k) ^ 2 ≤ a → j ≤ U * (1 + t) + k → 100 * (1 + j) ^ 2 + 2 * (r * H + r * y + (a + 1) + j) ≤ 1000 * U ^ 2 * (a + H + y + t ^ 2)) := by
  intro U H r y j k a t hU hH hr hy hj h100 hjt
  have hU1 : 1 ≤ U ^ 2 := by nlinarith
  have ha0 : 0 ≤ a := le_trans (mul_nonneg (by norm_num) (sq_nonneg (1 + k))) h100
  have hM0 : 0 ≤ U * (1 + t) + k := by linarith
  have hsq1 : (1 + j) ^ 2 ≤ (1 + U + U * t + k) ^ 2 := by nlinarith [hjt, hj]
  have hMnonneg : 0 ≤ 1 + U + U * t + k := by nlinarith [hjt, hj]
  have h3 : (1 + U + U * t + k) ^ 2 ≤ 3 * ((1 + k) ^ 2 + U ^ 2 + (U * t) ^ 2) := by
    nlinarith [sq_nonneg ((1 + k) - U), sq_nonneg (U - U * t), sq_nonneg (U * t - (1 + k))]
  have hfirst : 100 * (1 + j) ^ 2 ≤ 3 * a + 300 * U ^ 2 + 300 * U ^ 2 * t ^ 2 := by
    nlinarith [hsq1, h3, h100]
  have hsec : 2 * (r * H + r * y + (a + 1) + j) ≤ 2 * (U * (H + y) + a + 1 + j) := by
    have hHy : 0 ≤ H + y := by linarith
    have hle : r * (H + y) ≤ U * (H + y) := mul_le_mul_of_nonneg_right (by linarith) hHy
    nlinarith
  have hj2 : j ≤ (1 + j) ^ 2 := by nlinarith
  have hH0 : 0 ≤ H := by linarith
  have hU2 : U ≤ U ^ 2 := by nlinarith
  nlinarith [hfirst, hsec, h3, hj2, h100, ha0, hy, hj, hH0, hU1, hU2, sq_nonneg t]
