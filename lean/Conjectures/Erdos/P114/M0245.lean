import Conjectures.Erdos.P114.M0223
import Conjectures.Erdos.P114.M0232
import Conjectures.Erdos.P114.M0229
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def normalProjection (θ : ℝ) (z : ℂ) : ℝ :=
  (Complex.exp (-(θ : ℂ) * Complex.I) * z).im
def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)
theorem projection_count_image (g : ℝ → ℂ) (S : Set ℝ) (hg : Set.InjOn g S) (θ h : ℝ) :
    curveIntersectionCount (g '' S) θ h = realFiberCount (normalProjection θ ∘ g) S h := by
  have heq : {z : ℂ | z ∈ g '' S ∧ normalProjection θ z = h} =
      g '' {x : ℝ | x ∈ S ∧ normalProjection θ (g x) = h} := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hz⟩
  unfold curveIntersectionCount realFiberCount
  have hsub : {x : ℝ | x ∈ S ∧ normalProjection θ (g x) = h} ⊆ S := fun _ hx => hx.1
  rw [heq, (hg.mono hsub).encard_image]
  rfl
theorem hasStrictDerivAt_im_comp_ofReal {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d (x : ℂ)) :
    HasStrictDerivAt (fun t : ℝ => (f t).im) d.im x := by
  have A : HasStrictFDerivAt ((↑) : ℝ → ℂ) Complex.ofRealCLM x :=
    Complex.ofRealCLM.hasStrictFDerivAt
  have B : HasStrictFDerivAt f
      ((ContinuousLinearMap.smulRight 1 d : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
      (Complex.ofRealCLM x) := hf.hasStrictFDerivAt.restrictScalars ℝ
  have C : HasStrictFDerivAt Complex.im Complex.imCLM (f (Complex.ofRealCLM x)) :=
    Complex.imCLM.hasStrictFDerivAt
  simpa using (C.comp x (B.comp x A)).hasStrictDerivAt
theorem projection_count_integral (f : ℂ → ℂ) (a b θ : ℝ)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' Set.Icc a b) θ h) =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal |normalProjection θ (deriv f t)| := by
  have hgi : Set.InjOn (fun t : ℝ => f t) (Set.Icc a b) := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  simp_rw [projection_count_image (fun t : ℝ => f t) (Set.Icc a b) hgi]
  apply real_area_formula _ _ _ measurableSet_Icc hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
theorem crofton_analytic_arc (f : ℂ → ℂ) (a b : ℝ)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' Set.Icc a b) θ h) =
        2 * μH[1] ((fun t : ℝ => f t) '' Set.Icc a b) := by
  have hm : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal |normalProjection x.1 (deriv f (x.2 : ℂ))|) := by
    have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
      (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
    unfold normalProjection
    fun_prop
  have hlength : μH[1] ((fun t : ℝ => f t) '' Set.Icc a b) =
      ∫⁻ t in Set.Icc a b, (‖deriv f t‖₊ : ℝ≥0∞) := by
    simpa only [one_mul] using length_image_ray_segment f 1 (by simp) a b
      (by simpa only [one_mul] using hinj)
      (by simpa only [one_mul] using ha)
      (by simpa only [one_mul] using hd)
  simp_rw [projection_count_integral f a b _ hinj ha]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [normalProjection, lintegral_absolute_normal_projection]
  rw [lintegral_const_mul' _ _ (by norm_num), hlength]
end EHP
