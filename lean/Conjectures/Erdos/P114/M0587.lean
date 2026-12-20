import Conjectures.Erdos.P114.M0246
import Conjectures.Erdos.P114.M0010
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.Erdos.P114.M0582
import Conjectures.Erdos.P114.M0112
import Mathlib.Analysis.Real.Pi.Bounds
section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace EHP
theorem sine_root_beta_kernel (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    ((1 - Real.cos t)/2)^((3 : ℝ)/4-1) *
      (1-(1-Real.cos t)/2)^((3 : ℝ)/4-1) * (Real.sin t/2) =
        Real.sqrt (Real.sin t) / Real.sqrt 2 := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hu : 0 ≤ (1 - Real.cos t)/2 := by linarith [Real.cos_le_one t]
  have hv : 0 ≤ 1-(1-Real.cos t)/2 := by linarith [Real.neg_one_le_cos t]
  have hp : (1 - Real.cos t)/2 * (1-(1-Real.cos t)/2) = (Real.sin t/2)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  norm_num only
  rw [← Real.mul_rpow hu hv, hp, ← Real.rpow_natCast_mul (by positivity) 2]
  norm_num only
  have he : (Real.sin t/2)^(-(1/2 : ℝ)) * (Real.sin t/2) =
      (Real.sin t/2)^((1 : ℝ)/2) := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.sin t/2)]
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [he, ← Real.sqrt_eq_rpow, Real.sqrt_div hs.le]
theorem sineRootIntegral_eq_diagonal_beta :
    sineRootIntegral = Real.sqrt 2 * realBetaIntegral (3/4) (3/4) := by
  let f : ℝ → ℝ := fun t => (1 - Real.cos t)/2
  let g : ℝ → ℝ := fun u => u^((3 : ℝ)/4-1)*(1-u)^((3 : ℝ)/4-1)
  have hf : ContinuousOn f (uIcc 0 Real.pi) := by fun_prop
  have hd (t : ℝ) : HasDerivAt f (Real.sin t/2) t := by
    convert ((Real.hasDerivAt_cos t).const_sub 1).div_const 2 using 1; simp
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := g) hf (fun t _ => hd t) (fun t ht => by
      have ht' : t ∈ Ioo (0 : ℝ) Real.pi := by
        simpa only [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] using ht
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1.le ht'.2.le) (by norm_num))
  have ha : f 0 = 0 := by simp [f]
  have hb : f Real.pi = 1 := by simp [f]
  rw [ha, hb] at he
  change (∫ t in (0 : ℝ)..Real.pi, g (f t) * (Real.sin t/2)) =
    realBetaIntegral (3/4) (3/4) at he
  have hkernel : (∫ t in (0 : ℝ)..Real.pi, g (f t) * (Real.sin t/2)) =
      sineRootIntegral / Real.sqrt 2 := by
    rw [sineRootIntegral, ← intervalIntegral.integral_div]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact sine_root_beta_kernel t ht
  rw [hkernel] at he
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  exact (div_eq_iff h2).mp he |>.trans (mul_comm _ _)
end EHP
end
end
section
noncomputable section
open Polynomial
open scoped BigOperators
namespace EHP
theorem equalPairConstant_eq_beta :
    equalPairConstant = (realBetaIntegral (3/4) (3/4))^2 / Real.pi := by
  rw [equalPairConstant, sineRootIntegral_eq_diagonal_beta, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
set_option maxHeartbeats 1000000 in
theorem root_energy_beta_lower : (847/500 : ℝ) ≤ realBetaIntegral (3/4) (3/4) := by
  have hsum : (14247/10000 : ℝ) ≤ betaHalfPartial (3/4) 12 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm,
      pochhammerCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1/2 : ℝ)^((3 : ℝ)/4))^4 = 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((1/2 : ℝ)^((3 : ℝ)/4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hpref : (44/37 : ℝ) ≤ 2 * (1/2 : ℝ)^((3 : ℝ)/4) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    rw [hpow]
    norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3/4) (by norm_num) (by norm_num) 12).1
  have hm := mul_le_mul hpref hsum (by norm_num : (0 : ℝ) ≤ 14247/10000) (by positivity)
  norm_num at hm
  linarith
theorem equalPairConstant_gt : (913/1000 : ℝ) < equalPairConstant := by
  rw [equalPairConstant_eq_beta, lt_div_iff₀ Real.pi_pos]
  have hb := root_energy_beta_lower
  have hp := Real.pi_lt_d4
  nlinarith
end EHP
end
end
