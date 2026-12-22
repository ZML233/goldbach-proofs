import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace ScaleKernel
def amp (z h x : ℝ) := h^(1/2:ℝ) * (min 1 (h*x) * (h*x)^(z-2))

def gain (z : ℝ) := 3/2 - z

lemma amp_scale {h x : ℝ} (z : ℝ) (hh : 0 < h) (hx : 0 < x) :
    min 1 (h*x) / x^2 * x^z = h^gain z * amp z h x := by
  unfold amp gain
  rw [Real.mul_rpow hh.le hx.le,← mul_assoc,← Real.rpow_add hh]
  have e : h^(3/2-z+1/2) * h^(z-2) = 1 := by
    rw [← Real.rpow_add hh,show (3:ℝ)/2-z+1/2+(z-2) = 0 by ring,Real.rpow_zero]
  rw [show h^(3/2-z+1/2)*(min 1 (h*x)*(h^(z-2)*x^(z-2))) =
    h^(3/2-z+1/2)*h^(z-2)*(min 1 (h*x)*x^(z-2)) by ring,e,one_mul,
    Real.rpow_sub hx,Real.rpow_two]
  ring

lemma rpow_bound {z u : ℝ} (hz : 0 < z) (hi : z < 3/2) (hu : 0 < u) :
    (1+u)^z - 1 ≤ 3 * u^(min 1 z) + 4 * u^z := by
  rcases le_total u 1 with h|h
  · have p := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+u by linarith) (show z ≤ 2 by linarith)
    rw [Real.rpow_two] at p
    have q := Real.rpow_le_rpow_of_exponent_ge hu h (min_le_left (1:ℝ) z)
    rw [Real.rpow_one] at q
    nlinarith [Real.rpow_pos_of_pos hu z]
  · have p := Real.rpow_le_rpow (show 0 ≤ 1+u by linarith) (show 1+u ≤ 2*u by linarith) hz.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu.le] at p
    have q := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (show z ≤ 2 by linarith)
    rw [Real.rpow_two] at q
    nlinarith [mul_le_mul_of_nonneg_right q (Real.rpow_nonneg hu.le z),
      Real.rpow_pos_of_pos hu (min 1 z)]

lemma term_bound {h k x y : ℝ} (z : ℝ) (hh : 0 < h) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    min 1 (h*x) * min 1 (k*y) / (x^2*y^2) * (4*x*y/(1+(x-y)^2))^z ≤
      (h*k)^gain z * 4^z *
        ((amp z h x)^2 + (amp z k y)^2) * (1+(x-y)^2)^(-z) := by
  have d : 0 < 1+(x-y)^2 := by positivity
  rw [Real.div_rpow (by positivity) d.le,Real.mul_rpow (by positivity) hy.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx.le,Real.rpow_neg d.le]
  calc
    _ = (4:ℝ)^z *
        ((min 1 (h*x) / x^2 * x^z) * (min 1 (k*y) / y^2 * y^z)) *
        ((1+(x-y)^2)^z)⁻¹ := by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv];ring
    _ ≤ _ := by
      rw [amp_scale z hh hx,amp_scale z hk hy,Real.mul_rpow hh.le hk.le]
      have p : amp z h x * amp z k y ≤ amp z h x ^ 2 + amp z k y ^ 2 := by
        nlinarith [sq_nonneg (amp z h x - amp z k y),sq_nonneg (amp z h x),sq_nonneg (amp z k y)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (4:ℝ)^z * (h^gain z * amp z h x * (k^gain z*amp z k y)) =
        h^gain z * k^gain z * 4^z * (amp z h x * amp z k y) by ring]
      exact mul_le_mul_of_nonneg_left p (by positivity)
end ScaleKernel
