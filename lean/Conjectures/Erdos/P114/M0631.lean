import Conjectures.Erdos.P114.M0624
noncomputable section
namespace EHP
theorem negative_gamma_ratio_beta (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    -Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 - x) / 2) ((1 - x) / 2)) := by
  have hb : 0 < (1 - x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos hb).ne'
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  have hgn : Real.Gamma (-x) ≠ 0 := by
    have hp := Real.Gamma_pos_of_pos (show 0 < -x + 1 by linarith)
    rw [hrec] at hp
    exact (mul_ne_zero_iff.mp hp.ne').2
  rw [realBetaIntegral_eq_gamma _ _ hb hb,
    show (1 - x) / 2 + (1 - x) / 2 = -x + 1 by ring, hrec]
  field_simp
theorem positive_gamma_ratio_beta (x : ℝ) (hx : 0 < x) :
    Real.Gamma x / Real.Gamma ((1 + x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 + x) / 2) ((1 + x) / 2)) := by
  have ha : 0 < (1 + x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos ha).ne'
  have hgx := (Real.Gamma_pos_of_pos hx).ne'
  rw [realBetaIntegral_eq_gamma _ _ ha ha,
    show (1 + x) / 2 + (1 + x) / 2 = x + 1 by ring, Real.Gamma_add_one hx.ne']
  field_simp
theorem mobiusUniversalBound_beta (n : ℕ) (hn : 2 ≤ n) :
    mobiusUniversalBound n = 2 * Real.pi + 2 * Real.pi * (n : ℝ) /
      realBetaIntegral ((1 - (n : ℝ)⁻¹) / 2) ((1 - (n : ℝ)⁻¹) / 2) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hnR
  have H := negative_gamma_ratio_beta _ hx hx1
  unfold mobiusUniversalBound
  calc
    _ = 2 * Real.pi + 2 * Real.pi *
        (-Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2) := by ring
    _ = _ := by rw [H]; simp only [one_div, mul_inv_rev, inv_inv]; ring
theorem length_model_beta_diagonal (n : ℕ) (hn : 2 ≤ n) :
    length (model n) = ENNReal.ofReal (2 * Real.pi * (n : ℝ) /
      realBetaIntegral ((1 + (n : ℝ)⁻¹) / 2) ((1 + (n : ℝ)⁻¹) / 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : ((n : ℝ) + 1) / (2 * n) = (1 + (n : ℝ)⁻¹) / 2 := by field_simp
  rw [length_model_gamma n hn, ha]
  congr 1
  rw [mul_div_assoc, positive_gamma_ratio_beta _ (inv_pos.mpr hnR)]
  simp only [one_div, mul_inv_rev, inv_inv]
  ring
end EHP
