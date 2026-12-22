import Mathlib
open MeasureTheory Filter Set Metric
open scoped Topology NNReal

set_option maxHeartbeats 1800000 in
theorem Conjectures.Bsd.ClosureSupbsdOfAe : (by classical exact ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} {F : E → E} {c : E → ℝ}, LocallyLipschitzOn Ω F → ContinuousOn c Ω → (∀ [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure], ∀ᵐ x ∂μ, x ∈ interior Ω → LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap ≤ c x) → let Test : (E → ℝ) → Prop := fun φ => ContDiff ℝ 1 φ ∧ (∀ x, 0 ≤ φ x) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ interior Ω; let pairing : (E → ℝ) → (E → E) → (E → ℝ) → E → ℝ := fun φ F c x => fderiv ℝ φ x (F x) + φ x * c x; let DivBound : Prop := ContinuousOn F Ω ∧ ContinuousOn c Ω ∧ ∀ φ, Test φ → ∀ [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure], 0 ≤ ∫ x, pairing φ F c x ∂μ; DivBound) := by
  classical
  intro E _ _ _ Ω F c hF hc hae Test pairing DivBound
  refine ⟨hF.continuousOn,hc,?_⟩
  intro φ hφ _ _ μ _
  obtain ⟨hd,hpos,hk,ho⟩ := hφ
  by_cases hii : Integrable (pairing φ F c) μ
  swap
  · rw [integral_undef hii]
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨K,hK,hs,hi⟩ := exists_compact_between hk isOpen_interior ho
  obtain ⟨C,hC⟩ := (hF.mono (hi.trans interior_subset)).exists_lipschitzOnWith_of_compact hK
  obtain ⟨G,hG,hfg⟩ := hC.extend_finite_dimension
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hd (by simp)
  let ι := Fin (Module.finrank ℝ E)
  let b : Module.Basis ι ℝ E := Module.finBasis ℝ E
  let l (i : ι) := (b.coord i).toContinuousLinearMap
  let g (i : ι) := l i ∘ G
  let r (i : ι) := fun x => lineDeriv ℝ (g i) x (b i) * φ x
  let s (i : ι) := fun x => lineDeriv ℝ φ x (-(b i)) * g i x
  have lip (i : ι) := (l i).lipschitz.comp hG
  have ir (i : ι) : Integrable (r i) μ := by
    have h := (hd.continuous.integrable_of_hasCompactSupport (μ := μ) hk).smul_of_top_left
      ((lip i).memLp_lineDeriv (μ := μ) (b i))
    change Integrable (fun x => φ x * lineDeriv ℝ (g i) x (b i)) μ at h
    unfold r
    simp_rw [mul_comm _ (φ _)]
    exact h
  have is' (i : ι) : Integrable (s i) μ := by
    unfold s
    simp_rw [(hd.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
    let L : StrongDual ℝ E → ℝ := fun f => f (-b i)
    change Integrable (fun x => (L ∘ fderiv ℝ φ) x * g i x) μ
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).mul (lip i).continuous
    · exact ((hk.fderiv ℝ).comp_left (g := L) rfl).mul_right
  let u := fun x => ∑ i, (r i x - s i x)
  have iu : Integrable u μ := integrable_finsetSum _ fun i _ => (ir i).sub (is' i)
  have zero : (∫ x, u x ∂μ) = 0 := by
    unfold u
    rw [integral_finsetSum Finset.univ (f := fun i x => r i x - s i x) (fun i _ => (ir i).sub (is' i))]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_sub (ir i) (is' i),sub_eq_zero]
    exact (lip i).integral_lineDeriv_mul_eq hD hk _
  rw [← zero]
  apply integral_mono_ae iu hii
  filter_upwards [hae μ,hG.ae_differentiableAt (μ := μ)] with x hx hg
  have der := (hd.differentiable (by simp)).differentiableAt (x := x)
  have eq : u x = LinearMap.trace ℝ E (fderiv ℝ G x).toLinearMap * φ x +
      fderiv ℝ φ x (G x) := by
    have hr (i : ι) : lineDeriv ℝ (g i) x (b i) = b.repr (fderiv ℝ G x (b i)) i := by
      have e := (l i).hasFDerivAt.comp x hg.hasFDerivAt
      rw [show g i = l i ∘ G by rfl,e.differentiableAt.lineDeriv_eq_fderiv,e.fderiv]
      rfl
    have hb : fderiv ℝ φ x (G x) = ∑ i, g i x * fderiv ℝ φ x (b i) := by
      conv_lhs => rw [← b.sum_repr (G x)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul];rfl
    rw [hb,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold r s
    rw [hr,der.lineDeriv_eq_fderiv,map_neg,neg_mul,sub_neg_eq_add,mul_comm _ (g i x)]
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
    <;> rfl
  change u x ≤ fderiv ℝ φ x (F x) + φ x * c x
  rw [eq]
  by_cases h : x ∈ tsupport φ
  · have e : F =ᶠ[𝓝 x] G := Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp (hs h)) fun _ hy => hfg hy
    have hle := hx (ho h)
    rw [e.fderiv_eq] at hle
    rw [e.eq_of_nhds,add_comm,mul_comm _ (φ x)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (hpos x))
  · simp [fderiv_of_notMem_tsupport ℝ h,image_eq_zero_of_notMem_tsupport h]
