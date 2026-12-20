import Conjectures.Erdos.P114.M0651
import Conjectures.Erdos.P114.M0120
import Conjectures.Erdos.P114.M0075
noncomputable section
open Polynomial Complex MeasureTheory Set Metric
open scoped Topology ENNReal NNReal Pointwise
namespace EHP
def shortArcNormalizedPolynomial (p : ℂ[X]) (σ : ℂ) : ℂ[X] :=
  affineNormalizedPolynomial p σ⁻¹ 0 + 1
theorem shortArcNormalizedPolynomial_eval (p : ℂ[X]) (σ z : ℂ) :
    (shortArcNormalizedPolynomial p σ).eval z = σ^p.natDegree*p.eval (σ⁻¹*z)+1 := by
  simp only [shortArcNormalizedPolynomial, eval_add, eval_one,
    affineNormalizedPolynomial_eval, inv_pow, inv_inv, add_zero]
theorem shortArcNormalizedPolynomial_natDegree (p : ℂ[X]) (σ : ℂ) (hσ : σ ≠ 0) :
    (shortArcNormalizedPolynomial p σ).natDegree = p.natDegree := by
  change (affineNormalizedPolynomial p σ⁻¹ 0 + C 1).natDegree = _
  rw [natDegree_add_C, affineNormalizedPolynomial_natDegree p _ _ (inv_ne_zero hσ)]
theorem short_arc_target_circle_iff (τ : ℝ) (hτ : 0 < τ) (w : ℂ) :
    ‖((2*τ:ℝ):ℂ)*I*w+1‖ = 1 ↔
      w ∈ sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)) := by
  rw [imaginary_moved_circle_equation τ hτ w]
  have he : ‖((2*τ:ℝ):ℂ)*I*w+1‖^2-1 = 4*τ*(τ*‖w‖^2-w.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re,
      mul_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1), one_pow]
  constructor
  · intro hh
    rw [hh, sub_self] at he
    have hv := (mul_eq_zero.mp he.symm).resolve_left (by positivity : (4*τ:ℝ) ≠ 0)
    linarith
  · intro hh
    rw [← hh, sub_self, mul_zero] at he
    linarith
theorem shortArcNormalizedPolynomial_lemniscate (p : ℂ[X]) (τ : ℝ) (hτ : 0 < τ)
    (σ : ℂ) (hpow : σ^p.natDegree = ((2*τ:ℝ):ℂ)*I) :
    lemniscate (shortArcNormalizedPolynomial p σ) =
      σ • (p.eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))) := by
  have hσ : σ ≠ 0 := by
    intro hz
    have hh := congrArg norm hpow
    by_cases hn : p.natDegree = 0
    · have hre := congrArg Complex.re hpow
      simp [hn] at hre
    · rw [hz, zero_pow hn, norm_zero, norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0<2*τ)] at hh
      linarith
  change _ = (fun z : ℂ => σ*z) '' _
  ext z
  constructor
  · intro hz
    refine ⟨σ⁻¹*z, ?_, by simp [hσ]⟩
    apply (short_arc_target_circle_iff τ hτ _).mp
    simpa only [mem_lemniscate, shortArcNormalizedPolynomial_eval, hpow] using hz
  · rintro ⟨w, hw, rfl⟩
    rw [mem_lemniscate, shortArcNormalizedPolynomial_eval, hpow,
      ← mul_assoc σ⁻¹ σ w, inv_mul_cancel₀ hσ, one_mul]
    exact (short_arc_target_circle_iff τ hτ _).mpr hw
theorem shortArcNormalizedPolynomial_length (p : ℂ[X]) (τ : ℝ) (hτ : 0 < τ)
    (σ : ℂ) (hσ : σ ≠ 0) (hpow : σ^p.natDegree = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial p σ) =
      ENNReal.ofReal ‖σ‖ * μH[1] (p.eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))) := by
  rw [length, shortArcNormalizedPolynomial_lemniscate p τ hτ σ hpow,
    Measure.hausdorffMeasure_smul₀ zero_le_one hσ, NNReal.rpow_one]
  change (‖σ‖₊:ℝ≥0∞)*_ = _
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
theorem shortArcNormalizedPolynomial_power (n : ℕ) (σ : ℂ) (hσ : σ ≠ 0) :
    shortArcNormalizedPolynomial (X^n : ℂ[X]) σ = X^n+1 := by
  unfold shortArcNormalizedPolynomial affineNormalizedPolynomial
  simp only [natDegree_X_pow, pow_comp, X_comp, map_zero, add_zero,
    mul_pow, ← map_pow, inv_pow, inv_inv]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero n hσ), map_one, one_mul]
theorem shortArcNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (σ : ℂ) (hσ : σ ≠ 0) :
    (shortArcNormalizedPolynomial p σ).Monic := by
  have hh := monic_sub_C_of_positive_degree (affineNormalizedPolynomial p σ⁻¹ 0)
    (affineNormalizedPolynomial_monic p hp _ _ (inv_ne_zero hσ))
    (by rw [affineNormalizedPolynomial_natDegree p _ _ (inv_ne_zero hσ)]; exact hn) (-1)
  simpa only [shortArcNormalizedPolynomial, map_neg, map_one, sub_neg_eq_add] using hh
theorem shortArcNormalizedPolynomial_strict_of_circle (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (τ : ℝ) (hτ : 0 < τ) (σ : ℂ) (hσ : σ ≠ 0)
    (hpow : σ^p.natDegree = ((2*τ:ℝ):ℂ)*I)
    (hstrict :
      (μH[1] (p.eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)))).toReal <
      (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)))).toReal) :
    length (shortArcNormalizedPolynomial p σ) < length (model p.natDegree) := by
  have hf := inverse_moved_real_length_finite p hp hn τ hτ univ
  rw [inverse_moved_real_length_eq_circle p (by omega) τ hτ] at hf
  have hm := inverse_moved_real_length_finite (X^p.natDegree : ℂ[X]) (monic_X_pow _)
    (by simpa using hn) τ hτ univ
  rw [inverse_moved_real_length_eq_circle _ (by simpa using (show 0<p.natDegree by omega)) τ hτ] at hm
  simp only [eval_pow, eval_X] at hm
  have hlt := (ENNReal.toReal_lt_toReal hf hm).mp hstrict
  have hlmodel : length (X^p.natDegree+1 : ℂ[X]) = length (model p.natDegree) := by
    simpa only [extremalPolynomial, map_zero, sub_zero, map_neg, map_one, sub_neg_eq_add] using
      length_extremalPolynomial p.natDegree (by omega) 0 (-1) (by simp)
  have hmnorm := shortArcNormalizedPolynomial_length (X^p.natDegree : ℂ[X]) τ hτ σ hσ
    (by simpa only [natDegree_X_pow] using hpow)
  rw [shortArcNormalizedPolynomial_power p.natDegree σ hσ, hlmodel] at hmnorm
  simp only [eval_pow, eval_X] at hmnorm
  rw [shortArcNormalizedPolynomial_length p τ hτ σ hσ hpow, hmnorm]
  simpa only [mul_comm] using ENNReal.mul_lt_mul_left
    (ne_of_gt (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hσ))) ENNReal.ofReal_ne_top hlt
end EHP
