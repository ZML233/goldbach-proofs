import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace QuarterFifth.Arc19

/-- s = Y^(1/4), u = sqrt q, v = sqrt |β|. -/
theorem approxCost {s u v : ℝ} (hs : 0 < s)
    (hq : u^2 ≤ s^2) (hb : u^2*v^2*s^2 ≤ 2) :
    u*(s^2+s^4*v) ≤ 3*s^3 := by
  have h : u ≤ s := by nlinarith
  have h' : u*v*s ≤ 2 := by
    have he : (u*v*s)^2 ≤ 2 := by
      convert hb using 1
      ring
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg s),
    mul_le_mul_of_nonneg_right h' (show 0 ≤ s^3 by positivity)]

theorem outerMain {s q φ : ℝ} (hs : 0 < s) (hp : 0 < φ)
    (hq : s^2 < 8*q) (ht : q ≤ 2*φ^2) :
    2*s^4/φ ≤ 8*s^3 := by
  have h : s ≤ 4*φ := by nlinarith
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ s^3 by positivity)]

theorem separate {t q r : ℝ} (ht : 0 < t)
    (hq : 0 < q) (hr : 0 < r)
    (ha : 8*q ≤ t) (hb : 8*r ≤ t) :
    2/(q*t) + 2/(r*t) < 1/(q*r) := by
  rw [div_add_div _ _ (by positivity) (by positivity)]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_lt_mul_of_pos_right (show 2*r+2*q < t by linarith)
    (show 0 < q*r*t by positivity)]

theorem countCost {m D s L : ℝ} (hs : 0 < s) (hl : 0 < L)
    (h : m*(s^4/L)^2 ≤ D*(s^3*L^2)^2*(s^4/L)) :
    m ≤ D*s^2*L^5 := by
  apply le_of_mul_le_mul_right _ (show 0 < (s^4/L)^2 by positivity)
  apply h.trans
  exact le_of_eq (by field_simp)

#print axioms approxCost
#print axioms outerMain
#print axioms separate
#print axioms countCost
end QuarterFifth.Arc19

