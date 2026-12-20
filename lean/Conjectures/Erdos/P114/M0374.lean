import Conjectures.Erdos.P114.M0176
import Conjectures.Erdos.P114.M0345
import Conjectures.Erdos.P114.M0075
import Conjectures.Erdos.P114.M0100
section
noncomputable section
open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
theorem critical_circle_direction_norm (v : ℂ) (hv : ‖v‖ = 1) :
    ‖-I * conj v‖ = 1 := by simp only [norm_mul, norm_neg, norm_I, norm_conj, hv, one_mul]
theorem critical_circle_center (v : ℂ) : I * conj (-I * conj v) = -v := by
  simp only [map_mul, map_neg, conj_I, neg_neg, starRingEnd_self_apply,
    ← mul_assoc, I_mul_I, neg_one_mul]
theorem scaled_coefficients_eval (n : ℕ) (a : Fin n → ℂ) (s : ℝ) (hs : s ≠ 0) (z : ℂ) :
    (monicFromCoefficients n (scaledCoefficients n s a)).eval z =
      (s : ℂ) ^ n * (monicFromCoefficients n a).eval ((s : ℂ)⁻¹ * z) := by
  rw [monicFromCoefficients_scaled n s hs]
  simp only [eval_mul, eval_C, eval_comp, eval_X]
theorem scaled_coefficients_inverse_circle (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : 0 < s) (v : ℂ) (hv : ‖v‖ = 1) :
    (monicFromCoefficients n (scaledCoefficients n s a)).eval ⁻¹'
      circleThroughZero (-I * conj v) (s ^ n)⁻¹ =
        (s : ℂ) • lemniscate (monicFromCoefficients n a + C v) := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hsn : (s : ℂ) ^ n ≠ 0 := pow_ne_zero n hsc
  have ht : (s ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hs.ne')
  have hmem (z : ℂ) :
      (monicFromCoefficients n (scaledCoefficients n s a)).eval z ∈
        circleThroughZero (-I * conj v) (s ^ n)⁻¹ ↔
      (s : ℂ)⁻¹ * z ∈ lemniscate (monicFromCoefficients n a + C v) := by
    rw [circleThroughZero_norm_equivalence _ _ (critical_circle_direction_norm v hv) _ ht,
      scaled_coefficients_eval n a s hs.ne' z, critical_circle_center,
      ofReal_inv, ofReal_pow, ← mul_assoc, inv_mul_cancel₀ hsn, one_mul, sub_neg_eq_add]
    simp only [mem_lemniscate, eval_add, eval_C]
  change _ = (fun z : ℂ => (s : ℂ) * z) '' _
  ext z
  constructor
  · intro hz
    exact ⟨(s : ℂ)⁻¹ * z, (hmem z).mp hz,
      by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hsc, one_mul]⟩
  · rintro ⟨w, hw, rfl⟩
    apply (hmem _).mpr
    simpa only [← mul_assoc, inv_mul_cancel₀ hsc, one_mul] using hw
theorem scaled_coefficients_circle_length (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : 0 < s) (v : ℂ) (hv : ‖v‖ = 1) :
    μH[1] ((monicFromCoefficients n (scaledCoefficients n s a)).eval ⁻¹'
      circleThroughZero (-I * conj v) (s ^ n)⁻¹) =
        ENNReal.ofReal s * length (monicFromCoefficients n a + C v) := by
  rw [scaled_coefficients_inverse_circle n a s hs v hv,
    Measure.hausdorffMeasure_smul₀ zero_le_one (ofReal_ne_zero.mpr hs.ne')]
  simp only [NNReal.rpow_one]
  change (‖(s : ℂ)‖₊ : ℝ≥0∞) * length (monicFromCoefficients n a + C v) = _
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_real, Real.norm_eq_abs, abs_of_pos hs]
theorem scaled_power_circle_length (n : ℕ) (hn : 0 < n)
    (s : ℝ) (hs : 0 < s) (v : ℂ) (hv : ‖v‖ = 1) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero (-I * conj v) (s ^ n)⁻¹) =
      ENNReal.ofReal s * length (model n) := by
  have H := scaled_coefficients_circle_length n 0 s hs v hv
  have hz : scaledCoefficients n s (0 : Fin n → ℂ) = 0 := by
    ext j
    simp [scaledCoefficients]
  have hp : monicFromCoefficients n (0 : Fin n → ℂ) = X ^ n :=
    (monicFromCoefficients_eq_power_iff n 0).mpr rfl
  rw [hz, hp] at H
  have hl : length (X ^ n + C v) = length (model n) := by
    simpa only [extremalPolynomial, map_zero, sub_zero, map_neg, sub_neg_eq_add] using
      length_extremalPolynomial n hn 0 (-v) (by simpa only [norm_neg] using hv)
  simpa only [eval_pow, eval_X, hl] using H
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric
namespace EHP
theorem isCentered_sub_C (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hc : IsCentered p) (v : ℂ) : IsCentered (p - C v) := by
  simp only [IsCentered, natDegree_sub_C, coeff_sub, coeff_C,
    ite_eq_right (by omega : p.natDegree - 1 ≠ 0), sub_zero]
  exact hc
theorem scaled_coefficients_critical_iff (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : s ≠ 0) (ζ : ℂ) :
    IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ((s : ℂ) * ζ) ↔
      IsCriticalPoint (monicFromCoefficients n a) ζ := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  simp only [IsCriticalPoint, monicFromCoefficients_scaled n s hs, derivative_C_mul,
    derivative_comp, derivative_C_mul, derivative_X, mul_one, eval_mul, eval_C,
    eval_comp, eval_X, ← mul_assoc, inv_mul_cancel₀ hsc, one_mul, mul_eq_zero,
    pow_ne_zero n hsc, inv_ne_zero hsc, false_or, or_false]
theorem scaled_coefficients_preserves_critical_zero (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : s ≠ 0)
    (hz : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a)) :
    (0 : ℂ) ∈ criticalValues (monicFromCoefficients n (scaledCoefficients n s a)) := by
  obtain ⟨ζ, hζ, he⟩ := hz
  refine ⟨(s : ℂ) * ζ, (scaled_coefficients_critical_iff n a s hs ζ).mpr hζ, ?_⟩
  change (monicFromCoefficients n (scaledCoefficients n s a)).eval ((s : ℂ) * ζ) = 0
  change (monicFromCoefficients n a).eval ζ = 0 at he
  rw [scaled_coefficients_eval n a s hs, ← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr hs), one_mul, he, mul_zero]
theorem sub_critical_value_bound (p : ℂ[X]) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : v ∈ criticalValues p) (ζ : ℂ)
    (hζ : IsCriticalPoint (p - C v) ζ) :
    ‖(p - C v).eval ζ‖ ≤ diam (criticalValues p) := by
  have hcrit : IsCriticalPoint p ζ := by
    simpa only [IsCriticalPoint, derivative_sub, derivative_C, sub_zero] using hζ
  have H := dist_le_diam_of_mem (criticalValues_finite p hn).isCompact.isBounded
    (show p.eval ζ ∈ criticalValues p from ⟨ζ, hcrit, rfl⟩) hv
  simpa only [dist_eq_norm, eval_sub, eval_C] using H
theorem sub_critical_value_has_zero (p : ℂ[X]) (v : ℂ) (hv : v ∈ criticalValues p) :
    (0 : ℂ) ∈ criticalValues (p - C v) := by
  obtain ⟨ζ, hζ, rfl⟩ := hv
  refine ⟨ζ, ?_, by simp only [eval_sub, eval_C, sub_self]⟩
  simpa only [IsCriticalPoint, derivative_sub, derivative_C, sub_zero] using hζ
end EHP
end
end
