import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
open ProbabilityTheory MeasureTheory Set
theorem Conjectures.Bsd.ClosureMillsTailUpper : (by classical exact ∀ {t : ℝ}, 0 < t → (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t) ≤ ProbabilityTheory.gaussianPDFReal 0 1 t / t) := by
  intro t ht
  let f := gaussianPDFReal 0 1
  have hfi : Integrable f := integrable_gaussianPDFReal _ _
  have hden (x : ℝ) : f x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2) * x^2) := by
    simp only [f, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    ring_nf
  have hi : Integrable (fun x : ℝ => x * f x) := by
    have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    simp_rw [hden, mul_left_comm _ (Real.sqrt (2*Real.pi))⁻¹]
    exact h
  have hd (x : ℝ) : HasDerivAt (fun z => -f z) (x * f x) x := by
    simp_rw [hden]
    have h := (((((hasDerivAt_id' x).pow 2).const_mul (-(1/2:ℝ))).exp).const_mul
      (Real.sqrt (2*Real.pi))⁻¹).neg
    convert h using 1
    simp only [Pi.pow_apply]
    ring
  have htend := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := t)
    (fun x _ => hd x) hi.integrableOn hfi.neg.integrableOn
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
    (fun x _ => hd x) hi.integrableOn htend
  rw [zero_sub, neg_neg] at hI
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
      integral_Ici_eq_integral_Ioi, le_div_iff₀ ht, ← integral_mul_const]
  exact (setIntegral_mono_on (hfi.mul_const t).integrableOn hi.integrableOn measurableSet_Ioi
    (fun x hx => by
      change f x * t ≤ x * f x
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_lt hx) (gaussianPDFReal_nonneg _ _ _))).trans hI.le
