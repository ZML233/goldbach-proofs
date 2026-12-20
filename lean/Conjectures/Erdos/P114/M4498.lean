import Conjectures.Erdos.P114.M0638
import Conjectures.Erdos.P114.M0112
import Conjectures.Erdos.P114.M0639
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
noncomputable section
open Set MeasureTheory Polynomial
namespace EHP
private theorem sinh_cubic_lower (t : ℝ) (ht : 0≤t) : t+t^3/6≤Real.sinh t := by
  have h := Real.hasSum_sinh t
  have lower := h.summable.sum_le_tsum (Finset.range 2)
    (fun i _ => by positivity)
  rw [h.tsum_eq] at lower
  norm_num [Finset.sum_range_succ, Nat.factorial] at lower
  exact lower
theorem betaGapValue_pair_cubic_lower (x : ℝ) (hx : 0<x) (hx₁ : x<1) :
    8*Real.log 2+(2/3:ℝ)*(Real.log 2)^3*x^2 ≤ betaGapValue x+betaGapValue (-x) := by
  have H := sinh_cubic_lower (Real.log 2*x)
    (mul_nonneg (Real.log_nonneg (by norm_num)) hx.le)
  rw [Real.sinh_eq] at H
  have hm : 4*Real.log 2+(2/3:ℝ)*(Real.log 2)^3*x^2 ≤ 2/x*((2:ℝ)^x-(2:ℝ)^(-x)) := by
    rw [show 2/x*((2:ℝ)^x-(2:ℝ)^(-x))=2*((2:ℝ)^x-(2:ℝ)^(-x))/x by ring,
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_neg]
    apply (le_div_iff₀ hx).mpr
    nlinarith only [H]
  have hk := betaGapIntegral_pair_lower x hx hx₁
  calc
    _ ≤ 2/x*((2:ℝ)^x-(2:ℝ)^(-x)) +
        2*((2:ℝ)^x*betaGapIntegral (x/2)+(2:ℝ)^(-x)*betaGapIntegral (-x/2)) := by
      linarith only [hm,hk]
    _ = _ := by
      rw [betaGapValue_regularized x (by linarith) hx.ne',
        betaGapValue_regularized (-x) (by linarith) (neg_ne_zero.mpr hx.ne')]
      ring
theorem fifteen_universal_gap :
    mobiusUniversalBound 15 < (length (model 15)).toReal + 7371/10000 := by
  rw [length_model_toReal_eq_betaGapValue 15 (by decide)]
  have hU : mobiusUniversalBound 15 = 2*Real.pi-betaGapValue (-(15:ℝ)⁻¹) := by
    simp only [mobiusUniversalBound,betaGapValue,sub_eq_add_neg,Nat.cast_ofNat]
  rw [hU]
  have core := betaGapValue_pair_cubic_lower (15:ℝ)⁻¹ (by norm_num) (by norm_num)
  have hlog : (69/100:ℝ)≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤69/100) hlog 3
  push_cast
  norm_num at core hc ⊢
  linarith only [core,hc,Real.log_two_gt_d9,Real.pi_lt_d6]
theorem fifteen_universal_energy :
    mobiusUniversalBound 15/(2*Real.pi)-1≤9/2 := by
  have hs : (58/25:ℝ)≤betaHalfPartial (7/15) 2 := by
    norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]
  have hpow : (2*(1/2:ℝ)^(7/15:ℝ))^15=256 := by
    rw [mul_pow,←Real.rpow_natCast ((1/2:ℝ)^(7/15:ℝ)) 15,
      ←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2)]
    norm_num [Real.rpow_natCast]
  have hroot : (36/25:ℝ)≤2*(1/2:ℝ)^(7/15:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=15) (by decide) (by positivity)
    rw [hpow]
    norm_num
  have lower := (realBetaIntegral_diagonal_bounds (7/15) (by norm_num) (by norm_num) 2).1
  have hb : (10/3:ℝ)≤realBetaIntegral (7/15) (7/15) := by
    have hh := (mul_le_mul hroot hs (by norm_num : (0:ℝ)≤58/25) (by positivity)).trans lower
    linarith only [hh]
  rw [mobius_energy_eq_beta 15 (by decide)]
  norm_num only [Nat.cast_ofNat,show (1-(15:ℝ)⁻¹)/2=7/15 by norm_num]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<10/3) hb)).mpr
  linarith only [hb]
end EHP
