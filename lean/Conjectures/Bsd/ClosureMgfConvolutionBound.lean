import Mathlib

theorem Conjectures.Bsd.ClosureMgfConvolutionBound : (
by classical exact ∀ {μ ν : MeasureTheory.Measure ℝ} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {a b t : ℝ}, (MeasureTheory.Integrable (fun x : ℝ => Real.exp (t * x)) μ ∧ ∫ x : ℝ, Real.exp (t * x) ∂μ ≤ Real.exp a) → (MeasureTheory.Integrable (fun x : ℝ => Real.exp (t * x)) ν ∧ ∫ x : ℝ, Real.exp (t * x) ∂ν ≤ Real.exp b) → MeasureTheory.Integrable (fun x : ℝ => Real.exp (t * x)) (MeasureTheory.Measure.conv μ ν) ∧ ∫ x : ℝ, Real.exp (t * x) ∂(MeasureTheory.Measure.conv μ ν) ≤ Real.exp (a + b)
) := by
  intro μ ν _ _ a b t hμ hν
  obtain ⟨hiμ, hbμ⟩ := hμ
  obtain ⟨hiν, hbν⟩ := hν
  have hsplit : ∀ x y : ℝ, Real.exp (t * (x + y)) = Real.exp (t * x) * Real.exp (t * y) := by
    intro x y; rw [← Real.exp_add]; ring_nf
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x))
      (MeasureTheory.Measure.conv μ ν) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hint : MeasureTheory.Integrable (fun x : ℝ => Real.exp (t * x))
      (MeasureTheory.Measure.conv μ ν) := by
    rw [MeasureTheory.integrable_conv_iff hmeas]
    constructor
    · refine Filter.Eventually.of_forall fun x => ?_
      simp only [hsplit]
      exact hiν.const_mul _
    · simp only [hsplit, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp only [MeasureTheory.integral_const_mul]
      exact hiμ.mul_const _
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.integral_conv hint]
  simp only [hsplit, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  have h1 : 0 ≤ ∫ x : ℝ, Real.exp (t * x) ∂μ :=
    MeasureTheory.integral_nonneg fun x => (Real.exp_pos _).le
  have h2 : 0 ≤ ∫ x : ℝ, Real.exp (t * x) ∂ν :=
    MeasureTheory.integral_nonneg fun x => (Real.exp_pos _).le
  rw [Real.exp_add]
  exact mul_le_mul hbμ hbν h2 (Real.exp_pos _).le
