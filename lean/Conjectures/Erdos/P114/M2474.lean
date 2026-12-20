import Conjectures.Erdos.P114.M0112
import Conjectures.Erdos.P114.M0631
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
open Polynomial
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 1000000 in
theorem quartic_beta_lower : (45853 / 10000 : ℝ) ≤ realBetaIntegral (3 / 8) (3 / 8) := by
  have hsum : (297323 / 100000 : ℝ) ≤ betaHalfPartial (3 / 8) 20 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (3 / 8 : ℝ)) ^ 8 = 32 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 8 : ℝ)) 8,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (154221 / 100000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (3 / 8 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    rw [hpow]
    norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3 / 8) (by norm_num) (by norm_num) 20).1
  have hm := mul_le_mul hpref hsum (by norm_num : (0 : ℝ) ≤ 297323 / 100000) (by positivity)
  norm_num at hm
  linarith
set_option maxHeartbeats 1000000 in
theorem quartic_beta_upper : realBetaIntegral (5 / 8) (5 / 8) ≤ (22704 / 10000 : ℝ) := by
  have hsum : betaHalfPartial (5 / 8) 20 + 2 * (1 / 2 : ℝ) ^ 20 / (5 / 8) ≤
      (175068 / 100000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (5 / 8 : ℝ)) ^ 8 = 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (5 / 8 : ℝ)) 8,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (5 / 8 : ℝ) ≤ (129684 / 100000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num)
    rw [hpow]
    norm_num
  have hb := (realBetaIntegral_diagonal_bounds (5 / 8) (by norm_num) (by norm_num) 20).2
  have hsnonneg : 0 ≤ betaHalfPartial (5 / 8) 20 + 2 * (1 / 2 : ℝ) ^ 20 / (5 / 8) := by
    apply add_nonneg
    · exact Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k
    · positivity
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num : (0 : ℝ) ≤ 129684 / 100000)
  norm_num at hm
  linarith
set_option maxHeartbeats 1000000 in
theorem quartic_universal_model_gap :
    mobiusUniversalBound 4 - (length (model 4)).toReal < (139 / 200 : ℝ) := by
  have hbpos := realBetaIntegral_pos (3 / 8) (3 / 8) (by norm_num) (by norm_num)
  have hapos := realBetaIntegral_pos (5 / 8) (5 / 8) (by norm_num) (by norm_num)
  rw [mobiusUniversalBound_beta 4 (by norm_num), length_model_beta_diagonal 4 (by norm_num)]
  norm_num only [Nat.cast_ofNat, invOf_eq_inv, show (1 - (4 : ℝ)⁻¹) / 2 = 3 / 8 by norm_num,
    show (1 + (4 : ℝ)⁻¹) / 2 = 5 / 8 by norm_num]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi * (4 : ℝ))
    (by norm_num : (0 : ℝ) < 45853 / 10000) quartic_beta_lower
  have ha := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi * (4 : ℝ))
    hapos quartic_beta_upper
  have hp := Real.pi_lt_d4
  norm_num at hb ha hp ⊢
  linarith
end EHP
