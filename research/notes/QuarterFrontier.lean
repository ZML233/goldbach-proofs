import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace QuarterFifth.Recovery

/-- Conditions on the two exponents force the rough cofactor parameter above 2.4. -/
theorem frontier_rough_range {s q a : ℝ}
    (hs : s ≤ 0.176) (hq : q ≤ 0.2) (ha : a ≤ 0.2) :
    2.4 * s < 1 - s - q - a := by
  linarith

/-- A conditional obstruction to paying the pooled main term in isolation. -/
theorem frontier_floor {mass charge B : ℝ} (hB : 0 < B)
    (hm : 0.05873 * B ≤ mass)
    (hc : 0.55 * mass ≤ 0.5 * 0.57 * charge) :
    0.04968998 * B < charge - mass := by
  linarith

theorem frontier_shortfall {mass charge B relief : ℝ} (hB : 0 < B)
    (hm : 0.05873 * B ≤ mass)
    (hc : 0.55 * mass ≤ 0.5 * 0.57 * charge)
    (hpay : charge - mass - relief ≤ 0.04968998 * B) :
    0.00491 * B < relief := by
  linarith

theorem frontier_budget {high joint rest B : ℝ}
    (hh : high ≤ 0.015149 * B) (hj : joint ≤ 0.032554 * B)
    (hr : rest ≤ 0.00198698 * B) :
    high + joint + rest ≤ 0.04968998 * B := by
  linarith

/-- Even granting the whole high even layer as matching mass. -/
theorem frontier_joint_floor {odd even charge B : ℝ} (hB : 0 < B)
    (ho : 0.05873 * B ≤ odd) (he : even ≤ 0.002912 * B)
    (hc : 0.55 * odd - 0.57 * even ≤ 0.5 * 0.57 * charge) :
    0.05169 * B < charge - odd + even := by
  linarith

end QuarterFifth.Recovery
