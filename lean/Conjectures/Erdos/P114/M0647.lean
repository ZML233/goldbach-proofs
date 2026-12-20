import Conjectures.Erdos.P114.M0112
import Conjectures.Erdos.P114.M0639
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
open Polynomial
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 1200000 in
private theorem octic_beta_lower :
    (376253741/100000000 : ℝ) ≤ realBetaIntegral (7/16) (7/16) := by
  have hp : (2*(1/2 : ℝ)^(7/16 : ℝ))^16 = 512 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(7/16 : ℝ)) 16,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : (73841307/50000000 : ℝ) ≤ 2*(1/2 : ℝ)^(7/16 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=16) (by decide) (by positivity)
    rw [hp]
    norm_num
  have hpart : (254771859/100000000 : ℝ) ≤ betaHalfPartial (7/16) 20 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hh := (mul_le_mul hfac hpart (by norm_num) (by positivity)).trans
    (realBetaIntegral_diagonal_bounds (7/16) (by norm_num) (by norm_num) 20).1
  linarith only [hh]
set_option maxHeartbeats 1200000 in
private theorem octic_beta_upper :
    realBetaIntegral (9/16) (9/16) ≤ (132868357/50000000 : ℝ) := by
  have hp : (2*(1/2 : ℝ)^(9/16 : ℝ))^16 = 128 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(9/16 : ℝ)) 16,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : 2*(1/2 : ℝ)^(9/16 : ℝ) ≤ (27085111/20000000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=16) (by decide) (by norm_num)
    rw [hp]
    norm_num
  have hpart : betaHalfPartial (9/16) 20 + 2*(1/2 : ℝ)^20/(9/16) ≤
      (196223463/100000000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hnon : 0 ≤ betaHalfPartial (9/16) 20 + 2*(1/2 : ℝ)^20/(9/16) := add_nonneg (Finset.sum_nonneg (fun k _ =>
      betaHalfTerm_nonneg (9/16) (by norm_num) (by norm_num) k)) (by positivity)
  have hh := (realBetaIntegral_diagonal_bounds (9/16) (by norm_num) (by norm_num) 20).2.trans
    (mul_le_mul hfac hpart hnon (by norm_num))
  linarith only [hh]
theorem octic_universal_energy :
    mobiusUniversalBound 8/(2*Real.pi)-1 ≤ 21263/10000 := by
  rw [mobius_energy_eq_beta 8 (by decide)]
  norm_num only [Nat.cast_ofNat, show (1-(8:ℝ)⁻¹)/2 = 7/16 by norm_num]
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ)<376253741/100000000)
    octic_beta_lower).trans (by norm_num)
theorem octic_universal_gap :
    mobiusUniversalBound 8 < (length (model 8)).toReal + 72713/100000 := by
  have ha := realBetaIntegral_pos (9/16) (9/16) (by norm_num) (by norm_num)
  rw [mobiusUniversalBound_beta 8 (by decide),length_model_beta_diagonal 8 (by decide)]
  norm_num only [Nat.cast_ofNat,show (1-(8:ℝ)⁻¹)/2 = 7/16 by norm_num,
    show (1+(8:ℝ)⁻¹)/2 = 9/16 by norm_num]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Real.pi*8)
    (by norm_num : (0:ℝ)<376253741/100000000) octic_beta_lower
  have hc := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Real.pi*8) ha octic_beta_upper
  linarith only [hb,hc,Real.pi_lt_d6]
end EHP
