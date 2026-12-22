import Mathlib

open MeasureTheory ProbabilityTheory in
theorem Conjectures.Bsd.ClosureTensorrateMeanwidthAbsSubLe : (by classical exact ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}, (∀ u ∈ Metric.sphere (0 : E) 1, |S.sup' hS (fun x => Inner.inner ℝ u x) - T.sup' hT (fun x => Inner.inner ℝ u x)| ≤ ε) → |Real.sqrt (2 * Real.pi) * ∫ u : E, S.sup' hS (fun x => Inner.inner ℝ u x) ∂ProbabilityTheory.stdGaussian E - Real.sqrt (2 * Real.pi) * ∫ u : E, T.sup' hT (fun x => Inner.inner ℝ u x) ∂ProbabilityTheory.stdGaussian E| ≤ (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂ProbabilityTheory.stdGaussian E) * ε) := by
  classical
  intro E _ _ _ _ _ S T hS hT ε h
  let μ := stdGaussian E
  let F := fun (s : Finset E) (hs : s.Nonempty) (u : E) =>
    s.sup' hs (fun x => inner ℝ u x)
  have int : Integrable (id : E → E) μ := IsGaussian.integrable_id
  have good (s : Finset E) (hs : s.Nonempty) : Integrable (F s hs) μ := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert x s _ ih =>
      have ix : Integrable (fun u : E => inner ℝ u x) μ := int.inner_const x
      rcases s.eq_empty_or_nonempty with rfl|h'
      · simpa [F] using ix
      simpa [F,Finset.sup'_insert h',Pi.sup_def] using ix.sup (ih h')
  have hom (s : Finset E) (hs : s.Nonempty) (u : E) :
      F s hs u = ‖u‖ * F s hs (‖u‖⁻¹ • u) := by
    unfold F
    rw [Finset.comp_sup'_eq_sup'_comp hs (fun z : ℝ => ‖u‖ * z)
      (fun x y => mul_max_of_nonneg x y (norm_nonneg u))]
    congr 1
    ext x
    simp only [Function.comp_apply,real_inner_smul_left]
    by_cases hu : u = 0
    · simp [hu]
    rw [← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),one_mul]
  have estimate (u : E) : |F S hS u - F T hT u| ≤ ‖u‖ * ε := by
    rw [hom,hom T,← mul_sub, abs_mul,abs_norm]
    by_cases hu : u = 0
    · simp [hu]
    refine mul_le_mul_of_nonneg_left (h _ ?_) (norm_nonneg _)
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc,
    ← integral_sub (good S hS) (good T hT),← integral_mul_const]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (integral_mono ((good S hS).sub (good T hT)).abs (int.norm.mul_const ε) estimate))
    (Real.sqrt_nonneg _)
