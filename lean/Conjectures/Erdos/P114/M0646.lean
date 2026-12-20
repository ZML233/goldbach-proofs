import Conjectures.Erdos.P114.M0112
import Conjectures.Erdos.P114.M0639
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
open Polynomial
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 1200000 in
private theorem nonic_beta_lower :
    (36850769/10000000 : ℝ) ≤ realBetaIntegral (4/9) (4/9) := by
  have hp : (2*(1/2 : ℝ)^(4/9 : ℝ))^9 = 32 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(4/9 : ℝ)) 9,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : (114823/78125 : ℝ) ≤ 2*(1/2 : ℝ)^(4/9 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by positivity)
    rw [hp]
    norm_num
  have hpart : (25073081/10000000 : ℝ) ≤ betaHalfPartial (4/9) 20 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hh := (mul_le_mul hfac hpart (by norm_num) (by positivity)).trans
    (realBetaIntegral_diagonal_bounds (4/9) (by norm_num) (by norm_num) 20).1
  linarith only [hh]
set_option maxHeartbeats 1200000 in
private theorem nonic_beta_upper :
    realBetaIntegral (5/9) (5/9) ≤ (13528989/5000000 : ℝ) := by
  have hp : (2*(1/2 : ℝ)^(5/9 : ℝ))^9 = 16 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(5/9 : ℝ)) 9,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : 2*(1/2 : ℝ)^(5/9 : ℝ) ≤ (13607901/10000000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by norm_num)
    rw [hp]
    norm_num
  have hpart : betaHalfPartial (5/9) 20 + 2*(1/2 : ℝ)^20/(5/9) ≤
      (994201/500000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hnon : 0 ≤ betaHalfPartial (5/9) 20 + 2*(1/2 : ℝ)^20/(5/9) := add_nonneg (Finset.sum_nonneg (fun k _ =>
      betaHalfTerm_nonneg (5/9) (by norm_num) (by norm_num) k)) (by positivity)
  have hh := (realBetaIntegral_diagonal_bounds (5/9) (by norm_num) (by norm_num) 20).2.trans
    (mul_le_mul hfac hpart hnon (by norm_num))
  linarith only [hh]
theorem nonic_universal_energy :
    mobiusUniversalBound 9/(2*Real.pi)-1 ≤ 2443/1000 := by
  rw [mobius_energy_eq_beta 9 (by decide)]
  norm_num only [Nat.cast_ofNat, show (1-(9:ℝ)⁻¹)/2 = 4/9 by norm_num]
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ)<36850769/10000000)
    nonic_beta_lower).trans (by norm_num)
theorem nonic_universal_gap :
    mobiusUniversalBound 9 < (length (model 9)).toReal + 7295/10000 := by
  have ha := realBetaIntegral_pos (5/9) (5/9) (by norm_num) (by norm_num)
  rw [mobiusUniversalBound_beta 9 (by decide),length_model_beta_diagonal 9 (by decide)]
  norm_num only [Nat.cast_ofNat,show (1-(9:ℝ)⁻¹)/2 = 4/9 by norm_num,
    show (1+(9:ℝ)⁻¹)/2 = 5/9 by norm_num]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Real.pi*9)
    (by norm_num : (0:ℝ)<36850769/10000000) nonic_beta_lower
  have hc := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Real.pi*9) ha nonic_beta_upper
  linarith only [hb,hc,Real.pi_lt_d6]
end EHP
