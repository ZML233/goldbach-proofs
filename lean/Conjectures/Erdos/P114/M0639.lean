import Conjectures.Erdos.P114.M0091
import Conjectures.Erdos.P114.M0631
noncomputable section
open Set MeasureTheory
namespace EHP
theorem realBetaIntegral_half_regularized (y : ℝ) (hy : 0<y) :
    realBetaIntegral y (1/2) = 1/y + 2*betaGapIntegral y := by
  have hc : realBetaIntegral (y+1) (1/2) = realBetaIntegral (1/2) (1+y) := by
    rw [realBetaIntegral_eq_gamma _ _ (by linarith) (by norm_num),
      realBetaIntegral_eq_gamma _ _ (by norm_num) (by linarith),
      show y+1+(1/2:ℝ) = 1/2+(1+y) by ring,
      show y+1=1+y by ring]
    ring
  have hr := realBetaIntegral_add_one_left y (1/2) hy (by norm_num)
  rw [hc,beta_half_square_integral,div_mul_eq_mul_div] at hr
  have hmul := (eq_div_iff (show y+1/2≠0 by linarith)).mp hr
  have he : y*realBetaIntegral y (1/2) = 1+2*y*betaGapIntegral y := by
    rw [← betaGap_integral_identity y (by linarith)]
    linarith only [hmul]
  apply mul_left_cancel₀ hy.ne'
  rw [he]
  field_simp
theorem short_arc_beta_bound (y : ℝ) (hy : 0<y) :
    realBetaIntegral y (1/2) ≤ 1/y + 2*Real.log 2 := by
  have hK : betaGapIntegral y ≤ betaGapIntegral 0 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (betaGap_quotient_integrable y (by linarith)) (betaGap_quotient_integrable 0 (by norm_num))
    intro u hu
    have hden : 0<1+u := by linarith [hu.1]
    have hbase : 0≤1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) hden]
    rw [Real.rpow_zero]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_one hbase (by linarith [sq_nonneg u]) hy.le) hden.le
  rw [betaGapIntegral_zero] at hK
  rw [realBetaIntegral_half_regularized y hy]
  linarith
theorem pi_le_beta_diagonal (b : ℝ) (hb : 0<b) (hb₁ : b≤1/2) :
    Real.pi ≤ realBetaIntegral b b := by
  have hbase : realBetaIntegral (1/2) (1/2) = Real.pi := by
    rw [realBetaIntegral_eq_gamma _ _ (by norm_num) (by norm_num),
      show (1/2:ℝ)+1/2=1 by norm_num, Real.Gamma_one, div_one,
      Real.Gamma_one_half_eq, ← sq, Real.sq_sqrt Real.pi_pos.le]
  rw [← hbase]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (realBetaIntegral_convergent _ _ (by norm_num) (by norm_num))
    (realBetaIntegral_convergent _ _ hb hb)
  intro u hu
  have hn : 0<1-u := sub_pos.mpr hu.2
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge hn (by linarith [hu.1]) (by linarith))
    (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hu.1.le _)
theorem mobius_energy_eq_beta (n : ℕ) (hn : 2≤n) :
    mobiusUniversalBound n/(2*Real.pi)-1 =
      (n:ℝ)/realBetaIntegral ((1-(n:ℝ)⁻¹)/2) ((1-(n:ℝ)⁻¹)/2) := by
  rw [mobiusUniversalBound_beta n hn]
  field_simp [Real.pi_ne_zero]
  ring
theorem mobius_energy_bounds (n : ℕ) (hn : 2≤n) :
    0 ≤ mobiusUniversalBound n/(2*Real.pi)-1 ∧
      mobiusUniversalBound n/(2*Real.pi)-1 ≤ (n:ℝ)/Real.pi := by
  have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hx := (inv_lt_one₀ (by linarith : 0<(n:ℝ))).mpr hnR
  have hx₀ := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)
  have hb := pi_le_beta_diagonal ((1-(n:ℝ)⁻¹)/2) (by linarith) (by linarith)
  rw [mobius_energy_eq_beta n hn]
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Real.pi_pos.le.trans hb),
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) Real.pi_pos hb⟩
theorem mobiusUniversalBound_le_two_pi_add (n : ℕ) (hn : 2≤n) :
    mobiusUniversalBound n ≤ 2*Real.pi + 2*n := by
  have he := (mobius_energy_bounds n hn).2
  have hu : mobiusUniversalBound n/(2*Real.pi) ≤ 1+(n:ℝ)/Real.pi := by linarith
  have h := (div_le_iff₀ Real.two_pi_pos).mp hu
  convert h using 1
  field_simp [Real.pi_ne_zero]
end EHP
