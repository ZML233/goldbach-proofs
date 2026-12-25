import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuarterFifth.Composite21

theorem mass {i j d : ℝ} (hi : 0.075664712 ≤ i) (hj : j ≤ 0.03076)
    (hd : 0.9989*i - 1.0011*j ≤ d) : 0.044787 ≤ d := by
  linarith

theorem obstruction {d a b c₂ tail : ℝ}
    (hd : 0.044787 ≤ d) (ha : 1.6094 ≤ a) (hb : 0 ≤ b)
    (h₂ : d*a - 0.00003 ≤ c₂) (ht : d*b - 0.00003 ≤ tail) :
    0.07205 < c₂ ∧ 0.07202 < c₂ + tail ∧ ¬ c₂ + tail ≤ 0.04661 := by
  have h := mul_le_mul hd ha (by norm_num) (by linarith)
  have h' := mul_nonneg (show 0 ≤ d by linarith) hb
  constructor
  · linarith
  constructor <;> linarith

/-- Difference of two discrepancies at the same cutoff cancels all composites. -/
theorem centered {t p c d b g x : ℝ} (split : t = p + c)
    (err : x ≤ g - p + 0.00001) (model : g - d ≤ 0.000119)
    (gap : (c - d*b) - (t - d*(1+b)) ≤ 0.00723) : x < 0.00736699 := by
  linarith

#print axioms mass
#print axioms obstruction
#print axioms centered
end QuarterFifth.Composite21
