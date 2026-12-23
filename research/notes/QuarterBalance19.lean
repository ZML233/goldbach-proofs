import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuarterFifth.Balance19

/-- Cost exponents after Bessel and threshold division, using the two V18 bounds. -/
theorem powerFloor (t : ℝ) : (2:ℝ)/3 ≤ max (1-t) (2*t) := by
  rcases le_total t (1/3) with h | h
  · exact le_trans (by linarith : (2:ℝ)/3 ≤ 1-t) (le_max_left _ _)
  · exact le_trans (by linarith : (2:ℝ)/3 ≤ 2*t) (le_max_right _ _)

theorem logFloor (s : ℝ) : (23:ℝ)/3 ≤ max (9-s) (5+2*s) := by
  rcases le_total s (4/3) with h | h
  · exact le_trans (by linarith : (23:ℝ)/3 ≤ 9-s) (le_max_left _ _)
  · exact le_trans (by linarith : (23:ℝ)/3 ≤ 5+2*s) (le_max_right _ _)

theorem attain :
    max (1-(1:ℝ)/3) (2*(1/3)) = 2/3 ∧
    max (9-(4:ℝ)/3) (5+2*(4/3)) = 23/3 := by norm_num [max_def]

#print axioms powerFloor
#print axioms logFloor
#print axioms attain
end QuarterFifth.Balance19
