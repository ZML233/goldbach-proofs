import Mathlib
open MeasureTheory ProbabilityTheory Real Set

theorem Conjectures.Bsd.ClosureNormalizedGaussianIntegral : (by classical exact √(2 * Real.pi) * ∫ (x : ℝ), |x| ∂ProbabilityTheory.gaussianReal 0 1 = 2) := by
  have h : (∫ r : ℝ in Ioi 0, r * Real.exp (-(r^2)/2)) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    convert integral_mul_cexp_neg_mul_sq (b := 1/2) (by norm_num [Complex.div_re]) using 1
    · apply integral_congr_ae
      filter_upwards with x
      push_cast
      ring_nf
    · norm_num
  rw [integral_gaussianReal_eq_integral_smul (by norm_num), ← integral_const_mul]
  have ht := integral_comp_abs (f := fun x => x * Real.exp (-(x^2)/2))
  rw [h, mul_one] at ht
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  filter_upwards with x
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
  have hn : √(2 * Real.pi) ≠ 0 := by positivity
  field_simp
