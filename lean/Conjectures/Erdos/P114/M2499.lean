import Conjectures.Erdos.P114.M2474
noncomputable section
open Polynomial
open scoped BigOperators
namespace EHP
theorem beta_half_from_diagonal (s : ℝ) (hs : 0 < s) :
    realBetaIntegral s (1/2) = (2:ℝ)^(2*s-1)*realBetaIntegral s s := by
  have hg1 := (Real.Gamma_pos_of_pos (show 0 < s+1/2 by linarith)).ne'
  have hg2 := (Real.Gamma_pos_of_pos (show 0 < s+s by linarith)).ne'
  have hdup := Real.Gamma_mul_Gamma_add_half s
  have hpow : (2:ℝ)^(2*s-1)*(2:ℝ)^(1-2*s) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    ring_nf
    norm_num
  rw [realBetaIntegral_eq_gamma s (1/2) hs (by norm_num),
    realBetaIntegral_eq_gamma s s hs hs, Real.Gamma_one_half_eq]
  apply (div_eq_iff hg1).mpr
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (eq_div_iff hg2).mpr
  calc
    Real.Gamma s * Real.sqrt Real.pi * Real.Gamma (s+s) =
        Real.Gamma s * (Real.Gamma s * Real.Gamma (s+1/2)) *
          (2:ℝ)^(2*s-1) := by
      rw [hdup]
      rw [show Real.Gamma (2*s) = Real.Gamma (s+s) by congr 1; ring]
      linear_combination -(Real.Gamma s * Real.sqrt Real.pi * Real.Gamma (s+s))*hpow
    _ = (2:ℝ)^(2*s-1) * (Real.Gamma s * Real.Gamma s) * Real.Gamma (s+1/2) := by ring
theorem quartic_curved_beta_bound : realBetaIntegral (1/8) (1/2) ≤ (19/2:ℝ) := by
  have hsum : betaHalfPartial (1/8) 16 + 2*(1/2:ℝ)^16/(1/8) ≤ (171/20:ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2:ℝ)^(1/8:ℝ) ≤ (11/10:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num)
    rw [← Real.rpow_natCast ((2:ℝ)^(1/8:ℝ)) 8, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hb := (realBetaIntegral_diagonal_bounds (1/8) (by norm_num) (by norm_num) 16).2
  rw [beta_half_from_diagonal (1/8) (by norm_num)]
  have hpre : (2:ℝ)^(2*(1/8:ℝ)-1)*(2*(1/2:ℝ)^(1/8:ℝ)) = (2:ℝ)^(1/8:ℝ) := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0:ℝ)≤2)]
    rw [← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    have hi : 2*(2:ℝ)^(-(1/8:ℝ)) = (2:ℝ)^(7/8:ℝ) := by
      calc
        _ = (2:ℝ)^(1:ℝ)*(2:ℝ)^(-(1/8:ℝ)) := by norm_num
        _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; norm_num
    rw [hi, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  have hh := mul_le_mul_of_nonneg_left hb
    (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (2*(1/8:ℝ)-1))
  rw [← mul_assoc, hpre] at hh
  have hnn : 0 ≤ betaHalfPartial (1/8) 16 + 2*(1/2:ℝ)^16/(1/8) := by
    unfold betaHalfPartial
    exact add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hfin := mul_le_mul hpow hsum hnn (by norm_num : (0:ℝ)≤11/10)
  linarith
theorem quartic_universal_energy_bound :
    mobiusUniversalBound 4/(2*Real.pi)-1 ≤ (7/8:ℝ) := by
  have hb := quartic_beta_lower
  have hp := Real.pi_pos
  have hbeta := realBetaIntegral_pos (3/8) (3/8) (by norm_num) (by norm_num)
  rw [mobiusUniversalBound_beta 4 (by norm_num)]
  norm_num only [Nat.cast_ofNat, show (1-(4:ℝ)⁻¹)/2 = 3/8 by norm_num]
  have he : (2*Real.pi+2*Real.pi*4/realBetaIntegral (3/8) (3/8))/(2*Real.pi)-1 =
      4/realBetaIntegral (3/8) (3/8) := by field_simp; ring
  rw [he]
  exact (div_le_iff₀ hbeta).mpr (by linarith)
theorem quartic_universal_rational_bound : mobiusUniversalBound 4 ≤ (2353/200:ℝ) := by
  have he := quartic_universal_energy_bound
  have hp := Real.pi_pos
  have he' : mobiusUniversalBound 4 ≤ (15/8:ℝ)*(2*Real.pi) := by
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mp
    linarith
  have hb := quartic_beta_lower
  rw [mobiusUniversalBound_beta 4 (by norm_num)]
  norm_num only [Nat.cast_ofNat, show (1-(4:ℝ)⁻¹)/2 = 3/8 by norm_num]
  have hd := div_le_div_of_nonneg_left (by positivity : 0≤2*Real.pi*4)
    (by norm_num : (0:ℝ)<45853/10000) hb
  linarith [Real.pi_lt_d4]
end EHP
