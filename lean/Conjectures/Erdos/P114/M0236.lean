import Conjectures.Erdos.P114.M0223
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def projectiveArgument (z : ℂ) : ℝ := Real.arctan (z.im / z.re)
theorem projectiveArgument_mem (z : ℂ) :
    projectiveArgument z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _
theorem projectiveArgument_fiber (z : ℂ) (hz : z ≠ 0) (φ : ℝ)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (z.re ≠ 0 ∧ projectiveArgument z = φ) ↔
      (Complex.exp (-(φ : ℂ) * Complex.I) * z).im = 0 := by
  have hc : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  have he : (Complex.exp (-(φ : ℂ) * Complex.I) * z).im =
      Real.cos φ * z.im - Real.sin φ * z.re := by
    simp [Complex.mul_im, Complex.exp_re, Complex.exp_im]
    ring
  rw [he]
  constructor
  · rintro ⟨hr, ha⟩
    have ht : z.im / z.re = Real.tan φ := by
      rw [← ha, projectiveArgument, Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos] at ht
    exact sub_eq_zero.mpr (by
      have := (div_eq_div_iff hr hc).mp ht
      nlinarith)
  · intro heq
    have hr : z.re ≠ 0 := by
      intro hr
      have hi : z.im = 0 := by
        have : Real.cos φ * z.im = 0 := by simpa [hr] using heq
        exact (mul_eq_zero.mp this).resolve_left hc
      exact hz (Complex.ext hr hi)
    refine ⟨hr, Real.arctan_eq_of_tan_eq ?_ hφ⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc hr]
    nlinarith
theorem projectiveArgument_hasStrictDerivAt {f : ℝ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d x) (hx : (f x).re ≠ 0) :
    HasStrictDerivAt (fun t => projectiveArgument (f t)) (d / f x).im x := by
  have hr : HasStrictDerivAt (fun t => (f t).re) d.re x := by
    simpa using! (Complex.reCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf)
  have hi : HasStrictDerivAt (fun t => (f t).im) d.im x := by
    simpa using! (Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf)
  have h := (Real.hasStrictDerivAt_arctan ((f x).im / (f x).re)).comp x (hi.div hr hx)
  convert h using 1
  · rfl
  · rw [Complex.div_im, Complex.normSq_apply]
    have hsq : (f x).re * (f x).re + (f x).im * (f x).im ≠ 0 := by
      nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (f x).im]
    field_simp
def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)
theorem targetAngleCount_eq_projective_fiber (f : ℝ → ℂ)
    (hnz : ∀ x, f x ≠ 0) (φ : ℝ)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    targetAngleCount f φ =
      realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0} φ := by
  apply congrArg (fun S : Set ℝ => (S.encard : ℝ≥0∞))
  ext x
  exact (projectiveArgument_fiber (f x) (hnz x) φ hφ).symm
theorem targetAngleCount_integral_chart (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), targetAngleCount f φ) =
      ∫⁻ x in {x | (f x).re ≠ 0}, ENNReal.ofReal |(d x / f x).im| := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).hasDerivAt.continuousAt)
  have hS : MeasurableSet {x | (f x).re ≠ 0} :=
    (isClosed_eq (Complex.continuous_re.comp hfc) continuous_const).measurableSet.compl
  have hdm : Measurable (fun x => (d x / f x).im) :=
    Complex.continuous_im.measurable.comp (hd.div hfc.measurable)
  have hder (x : ℝ) (hx : x ∈ {x | (f x).re ≠ 0}) :
      HasStrictDerivAt (fun t => projectiveArgument (f t)) (d x / f x).im x :=
    projectiveArgument_hasStrictDerivAt (hf x) hx
  have hsupp : Function.support
      (realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0}) ⊆
        Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro φ hφ
    by_contra hout
    apply hφ
    have he : {x : ℝ | (f x).re ≠ 0 ∧ projectiveArgument (f x) = φ} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hout (hx.2 ▸ projectiveArgument_mem (f x))
    simp only [realFiberCount, Set.mem_ofPred_eq, he, Set.encard_empty, ENat.toENNReal_zero]
  calc
    _ = ∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0} φ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      exact targetAngleCount_eq_projective_fiber f hnz
    _ = ∫⁻ φ, realFiberCount (fun x => projectiveArgument (f x))
        {x | (f x).re ≠ 0} φ := setLIntegral_eq_of_support_subset hsupp
    _ = _ := real_area_formula _ _ _ hS hdm hder
theorem targetAngleCount_integral (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) (hcut : volume {x | (f x).re = 0} = 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), targetAngleCount f φ) =
      ∫⁻ x : ℝ, ENNReal.ofReal |(d x / f x).im| := by
  have hae : ∀ᵐ x : ℝ, x ∈ {x | (f x).re ≠ 0} := by
    rw [ae_iff]
    simpa using hcut
  rw [targetAngleCount_integral_chart f d hf hd hnz,
    Measure.restrict_eq_self_of_ae_mem hae]
theorem targetAngleCount_aemeasurable_chart (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) :
    AEMeasurable (targetAngleCount f)
      (volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).hasDerivAt.continuousAt)
  have hS : MeasurableSet {x | (f x).re ≠ 0} :=
    (isClosed_eq (Complex.continuous_re.comp hfc) continuous_const).measurableSet.compl
  have hm := realFiberCount_aemeasurable
    (fun x => projectiveArgument (f x)) (fun x => (d x / f x).im)
    {x | (f x).re ≠ 0} hS (Complex.continuous_im.measurable.comp (hd.div hfc.measurable))
    (fun x hx => projectiveArgument_hasStrictDerivAt (hf x) hx)
  apply hm.restrict.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  exact (targetAngleCount_eq_projective_fiber f hnz φ hφ).symm
end EHP
