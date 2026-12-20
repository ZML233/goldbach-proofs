import Conjectures.Erdos.P114.M0073
noncomputable section
open Complex
namespace EHP
theorem norm_imaginary_mobius_denominator_sq (τ r : ℝ) :
    ‖1 - (τ : ℂ) * I * (r : ℂ)‖ ^ 2 = 1 + τ ^ 2 * r ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im,
    mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring
theorem mobius_imaginary_real_im (τ r : ℝ) :
    (mobius ((τ : ℂ) * I) (r : ℂ)).im = τ * r ^ 2 / (1 + τ ^ 2 * r ^ 2) := by
  simp only [mobius, div_im, sub_re, sub_im, one_re, one_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, Complex.normSq_apply]
  ring
theorem norm_mobius_imaginary_real_le (τ r : ℝ) :
    ‖mobius ((τ : ℂ) * I) (r : ℂ)‖ ≤ |r| := by
  have hd : 1 ≤ ‖1 - (τ : ℂ) * I * (r : ℂ)‖ := by
    have hs := norm_imaginary_mobius_denominator_sq τ r
    nlinarith [norm_nonneg (1 - (τ : ℂ) * I * (r : ℂ)),
      mul_nonneg (sq_nonneg τ) (sq_nonneg r)]
  rw [mobius, norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_self (abs_nonneg r) hd
theorem mobius_imaginary_real_im_le (τ r : ℝ) (hτ : 0 ≤ τ) (hr : |r| ≤ 1) :
    (mobius ((τ : ℂ) * I) (r : ℂ)).im ≤ τ := by
  rw [mobius_imaginary_real_im]
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hd : 1 ≤ 1 + τ ^ 2 * r ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg τ) (sq_nonneg r)]
  exact (div_le_self (mul_nonneg hτ (sq_nonneg r)) hd).trans
    (by nlinarith)
theorem mobius_real_im_eq (β : ℂ) (r : ℝ) :
    (mobius β (r : ℂ)).im = β.im * ‖mobius β (r : ℂ)‖ ^ 2 := by
  simp only [mobius, Complex.sq_norm, normSq_div, normSq_ofReal, div_im,
    ofReal_re, ofReal_im, sub_im, one_im, mul_im]
  ring
theorem mobius_real_mem_circle (β : ℂ) (hβ : β.im ≠ 0) (r : ℝ) :
    mobius β (r : ℂ) ∈ Metric.sphere ((1 / (2 * β.im) : ℝ) * I)
      (1 / (2 * |β.im|)) := by
  let u := mobius β (r : ℂ)
  have hi : u.im = β.im * (u.re ^ 2 + u.im ^ 2) := by
    have H := mobius_real_im_eq β r
    rw [Complex.sq_norm] at H
    simpa only [Complex.normSq_apply, pow_two] using H
  rw [Metric.mem_sphere, dist_eq_norm]
  change ‖u - ((1 / (2 * β.im) : ℝ) : ℂ) * I‖ = 1 / (2 * |β.im|)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero]
  rw [div_pow, mul_pow, sq_abs]
  field_simp [hβ]
  linear_combination -4 * β.im * hi
end EHP
