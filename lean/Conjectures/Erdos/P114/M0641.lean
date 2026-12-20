import Conjectures.Erdos.P114.M0032
import Conjectures.Erdos.P114.M0633
import Conjectures.Erdos.P114.M0630
noncomputable section
open Complex Polynomial Set MeasureTheory Filter
open scoped ENNReal
namespace EHP
theorem averaged_moved_real_target_length_le (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ θ : ℝ, (F (circleMap 0 r θ)).Monic ∧ (F (circleMap 0 r θ)).natDegree = n)
    (K : Set ℂ) (hK : ∀ w ∈ K, w.im = 0) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc 0 (2 * Real.pi),
        μH[1] ((F (circleMap 0 r θ)).eval ⁻¹' (mobius (circleMap 0 r θ) '' K))) ≤
      ENNReal.ofReal (mobiusUniversalBound n * (1 / (2 * r)) ^ ((n : ℝ)⁻¹) /
        (1 - (n : ℝ)⁻¹)) := by
  let x : ℝ := (n : ℝ)⁻¹
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by
    dsimp only [x]
    exact (inv_lt_one₀ (by linarith)).mpr (by linarith)
  let C : ℝ := mobiusUniversalBound n * (1 / (2 * r)) ^ x
  have hC : 0 ≤ C := mul_nonneg (mobiusUniversalBound_nonneg n hn) (by positivity)
  have hpoint : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
      μH[1] ((F (circleMap 0 r θ)).eval ⁻¹' (mobius (circleMap 0 r θ) '' K)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (singularAngularKernel x θ) := by
    filter_upwards [ae_restrict_of_ae ae_sin_ne_zero] with θ hθ
    have him : (circleMap 0 r θ).im = r * Real.sin θ := by
      simp [circleMap, Complex.mul_im, Complex.exp_mul_I,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    have him0 : (circleMap 0 r θ).im ≠ 0 := by rw [him]; exact mul_ne_zero hr.ne' hθ
    have H := inverse_moved_real_target_length_le (F (circleMap 0 r θ))
      (hF θ).1 (by rw [(hF θ).2]; exact hn) (circleMap 0 r θ) him0 K hK
    rw [(hF θ).2, him, abs_mul, abs_of_pos hr] at H
    have he : (1 / (2 * (r * |Real.sin θ|))) ^ x =
        (1 / (2 * r)) ^ x * |Real.sin θ| ^ (-x) := by
      rw [show 1 / (2 * (r * |Real.sin θ|)) =
          (1 / (2 * r)) * |Real.sin θ|⁻¹ by simp only [div_eq_mul_inv, mul_inv_rev]; ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
    change μH[1] ((F (circleMap 0 r θ)).eval ⁻¹' (mobius (circleMap 0 r θ) '' K)) ≤
      ENNReal.ofReal (mobiusUniversalBound n * (1 / (2 * (r * |Real.sin θ|))) ^ x) at H
    rw [he] at H
    simpa only [← ENNReal.ofReal_mul hC, C, singularAngularKernel, mul_assoc] using H
  calc
    _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (ENNReal.ofReal C *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (singularAngularKernel x θ)) := by
      gcongr
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae hpoint
    _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (ENNReal.ofReal C * ENNReal.ofReal (2 * Real.pi / (1 - x))) := by
      gcongr
      exact singularAngularKernel_lintegral_le x hx.le hx1
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
        ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
      congr 1
      change (2 * Real.pi)⁻¹ * (C * (2 * Real.pi / (1 - x))) = C / (1 - x)
      field_simp
end EHP
