import Conjectures.Erdos.P114.M4498
noncomputable section
open Polynomial
namespace EHP
private theorem circle_gap_from_cubic (n : ℕ) (hn : 2≤n) (gap : ℝ)
    (hnum : 2*(3141593/1000000:ℝ) - 8*(693147180/1000000000:ℝ) -
      (2/3:ℝ)*(69314/100000:ℝ)^3*((n:ℝ)⁻¹)^2 ≤ gap) :
    mobiusUniversalBound n < (length (model n)).toReal+gap := by
  have hn' : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have hx : 0<(n:ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hx' : (n:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ hn'
  rw [length_model_toReal_eq_betaGapValue n hn]
  have hu : mobiusUniversalBound n=2*Real.pi-betaGapValue (-(n:ℝ)⁻¹) := by
    simp only [mobiusUniversalBound,betaGapValue,sub_eq_add_neg]
  rw [hu]
  have hc := betaGapValue_pair_cubic_lower (n:ℝ)⁻¹ hx hx'
  have hl : (69314/100000:ℝ)≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 3) (sq_nonneg ((n:ℝ)⁻¹))
  linarith only [hc,hnum,hb,Real.log_two_gt_d9,Real.pi_lt_d6]
private theorem energy_of_half_partial (n : ℕ) (hn : 2≤n) (s E r t : ℝ)
    (hs : 0<s) (hs' : s<1) (hsval : (1-(n:ℝ)⁻¹)/2=s) (hE : 0<E)
    (N : ℕ) (ht : 0≤t) (hr : r≤2*(1/2:ℝ)^s) (hpart : t≤betaHalfPartial s N)
    (hnum : (n:ℝ)/E≤r*t) : mobiusUniversalBound n/(2*Real.pi)-1 ≤ E := by
  have hb := ((mul_le_mul hr hpart ht (by positivity)).trans
    (realBetaIntegral_diagonal_bounds s hs hs' N).1)
  have h := hnum.trans hb
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  rw [mobius_energy_eq_beta n hn,hsval]
  apply (div_le_iff₀ ((div_pos hn' hE).trans_le h)).mpr
  simpa only [mul_comm] using (div_le_iff₀ hE).mp h
theorem eleven_universal_gap :
    mobiusUniversalBound 11 < (length (model 11)).toReal + 3681/5000 := by
  apply circle_gap_from_cubic 11 (by decide)
  norm_num
theorem eleven_universal_energy :
    mobiusUniversalBound 11/(2*Real.pi)-1 ≤ 77/25 := by
  apply energy_of_half_partial 11 (by decide) (5/11) (77/25) (36487/25000) (244781/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num)
  · have hpow : (2*(1/2:ℝ)^(5/11:ℝ))^11 = 64 := by
      rw [mul_pow,←Real.rpow_natCast ((1/2:ℝ)^(5/11:ℝ)) 11,
        ←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2)]
      norm_num [Real.rpow_natCast]
    apply le_of_pow_le_pow_left₀ (n:=11) (by decide) (by positivity)
    rw [hpow]
    norm_num
  · norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]
  · norm_num
theorem twelve_universal_gap :
    mobiusUniversalBound 12 < (length (model 12)).toReal + 1473/2000 := by
  apply circle_gap_from_cubic 12 (by decide)
  norm_num
theorem twelve_universal_energy :
    mobiusUniversalBound 12/(2*Real.pi)-1 ≤ 17/5 := by
  apply energy_of_half_partial 12 (by decide) (11/24) (17/5) (291/200) (2427/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num)
  · have hpow : (2*(1/2:ℝ)^(11/24:ℝ))^24 = 8192 := by
      rw [mul_pow,←Real.rpow_natCast ((1/2:ℝ)^(11/24:ℝ)) 24,
        ←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2)]
      norm_num [Real.rpow_natCast]
    apply le_of_pow_le_pow_left₀ (n:=24) (by decide) (by positivity)
    rw [hpow]
    norm_num
  · norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]
  · norm_num
theorem thirteen_universal_gap :
    mobiusUniversalBound 13 < (length (model 13)).toReal + 7367/10000 := by
  apply circle_gap_from_cubic 13 (by decide)
  norm_num
theorem thirteen_universal_energy :
    mobiusUniversalBound 13/(2*Real.pi)-1 ≤ 93/25 := by
  apply energy_of_half_partial 13 (by decide) (6/13) (93/25) (72621/50000) (120497/50000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num)
  · have hpow : (2*(1/2:ℝ)^(6/13:ℝ))^26 = 16384 := by
      rw [mul_pow,←Real.rpow_natCast ((1/2:ℝ)^(6/13:ℝ)) 26,
        ←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2)]
      norm_num [Real.rpow_natCast]
    apply le_of_pow_le_pow_left₀ (n:=26) (by decide) (by positivity)
    rw [hpow]
    norm_num
  · norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]
  · norm_num
theorem fourteen_universal_gap :
    mobiusUniversalBound 14 < (length (model 14)).toReal + 737/1000 := by
  apply circle_gap_from_cubic 14 (by decide)
  norm_num
theorem fourteen_universal_energy :
    mobiusUniversalBound 14/(2*Real.pi)-1 ≤ 81/20 := by
  apply energy_of_half_partial 14 (by decide) (13/28) (81/20) (28993/20000) (7472/3125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4 (by norm_num)
  · have hpow : (2*(1/2:ℝ)^(13/28:ℝ))^28 = 32768 := by
      rw [mul_pow,←Real.rpow_natCast ((1/2:ℝ)^(13/28:ℝ)) 28,
        ←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2)]
      norm_num [Real.rpow_natCast]
    apply le_of_pow_le_pow_left₀ (n:=28) (by decide) (by positivity)
    rw [hpow]
    norm_num
  · norm_num [betaHalfPartial,Finset.sum_range_succ,betaHalfTerm,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]
  · norm_num
end EHP
