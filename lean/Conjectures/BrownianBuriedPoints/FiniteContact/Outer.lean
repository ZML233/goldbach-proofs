import Conjectures.BrownianBuriedPoints.FiniteContact.Paste

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules Excursions, Avoidance and FrozenTargets, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase
noncomputable section

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω × Ω → Ω}

lemma outer_mono {s t : Set Ω} (h : ∀ᵐ f ∂μ, f ∈ s → f ∈ t) :
    μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- Use a measurable envelope only for the final event. Every section still
dominates the outer measure of any set of successful continuations. -/
lemma outer_sections (h : MeasurePreserving G (μ.prod μ) μ) (E : Set Ω) :
    ∃ R : Ω → ℝ, Measurable R ∧ Integrable R μ ∧
    (∀ f, μ.real {g | G (f,g) ∈ E} ≤ R f) ∧ (∫ f, R f ∂μ) = μ.real E := by
  let S := G ⁻¹' toMeasurable μ E
  have hs : MeasurableSet S := (measurableSet_toMeasurable _ _).preimage h.measurable
  let R (f : Ω) := μ.real (Prod.mk f ⁻¹' S)
  have hm : Measurable R := (measurable_measure_prodMk_left (ν := μ) hs).ennreal_toReal
  refine ⟨R,hm,?_,fun f => measureReal_mono (fun _ hg => subset_toMeasurable μ E hg),?_⟩
  · refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun f => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ R f from measureReal_nonneg)]
    exact measureReal_le_one
  · have he : (μ.prod μ) S = μ E :=
      (h.measure_preimage (measurableSet_toMeasurable μ E).nullMeasurableSet).trans
        (measure_toMeasurable _)
    rw [Measure.real_def, ← he, Measure.prod_apply hs]
    exact integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)

lemma outer_single (h : MeasurePreserving G (μ.prod μ) μ) (E A : Set Ω) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ᵐ f ∂μ, f ∈ A → c ≤ μ.real {g | G (f,g) ∈ E}) :
    μ.real A * c ≤ μ.real E := by
  obtain ⟨R,hm,hi,hr,he⟩ := outer_sections h E
  let B := {f | c ≤ R f}
  have hb : MeasurableSet B := measurableSet_le measurable_const hm
  have hle : μ.real A ≤ μ.real B := outer_mono (hA.mono fun f hf ha => (hf ha).trans (hr f))
  refine (mul_le_mul_of_nonneg_right hle hc).trans ?_
  rw [← he, ← smul_eq_mul, ← integral_indicator_const c hb]
  refine integral_mono ((integrable_const c).indicator hb) hi fun f => ?_
  by_cases hf : f ∈ B
  · rw [indicator_of_mem hf]; exact hf
  · rw [indicator_of_notMem hf]; exact measureReal_nonneg.trans (hr f)

lemma outer_half (h : MeasurePreserving G (μ.prod μ) μ) (E U B : Set Ω)
    (hu : MeasurableSet U) (hhalf : μ.real U = 1/2)
    {d u v p : ℝ} (hvu : u ≤ v) (hb : p/2 ≤ μ.real B)
    (hstep : ∀ᵐ f ∂μ, (f ∈ U → u ≤ μ.real {g | G (f,g) ∈ E}) ∧
      (f ∉ U → d ≤ μ.real {g | G (f,g) ∈ E}) ∧
      (f ∈ B → f ∈ U ∧ v ≤ μ.real {g | G (f,g) ∈ E})) :
    d + (1-p)*u + p*v ≤ 2 * μ.real E := by
  obtain ⟨R,hm,hi,hr,he⟩ := outer_sections h E
  let A := U ∩ {f | v ≤ R f}
  have ha : MeasurableSet A := hu.inter (measurableSet_le measurable_const hm)
  have hba : μ.real B ≤ μ.real A := by
    refine outer_mono (hstep.mono fun f hf hfb => ?_)
    exact ⟨(hf.2.2 hfb).1, (hf.2.2 hfb).2.trans (hr f)⟩
  let s (f : Ω) := d + U.indicator (fun _ => u-d) f
  have hs : Integrable s μ :=
    (integrable_const d).add ((integrable_const (u-d)).indicator hu)
  have hle : (∫ f, s f + A.indicator (fun _ => v-u) f ∂μ) ≤ ∫ f, R f ∂μ := by
    refine integral_mono_ae (hs.add ((integrable_const _).indicator ha)) hi ?_
    filter_upwards [hstep] with f hf
    by_cases hfA : f ∈ A
    · simp only [s,indicator_of_mem hfA,indicator_of_mem hfA.1]
      linarith only [show v ≤ R f from hfA.2]
    · rw [indicator_of_notMem hfA,add_zero]
      unfold s
      by_cases hfU : f ∈ U
      · rw [indicator_of_mem hfU]
        linarith only [(hf.1 hfU).trans (hr f)]
      · rw [indicator_of_notMem hfU,add_zero]
        exact (hf.2.1 hfU).trans (hr f)
  rw [he,integral_add hs ((integrable_const _).indicator ha),integral_indicator_const _ ha] at hle
  unfold s at hle
  rw [integral_add (integrable_const d) ((integrable_const _).indicator hu),
    integral_const,integral_indicator_const _ hu,probReal_univ,hhalf] at hle
  simp only [smul_eq_mul] at hle
  linarith only [hle,mul_le_mul_of_nonneg_right (hb.trans hba) (sub_nonneg.mpr hvu)]

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
