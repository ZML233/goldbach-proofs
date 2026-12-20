import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.RingTheory.Norm.Transitivity
noncomputable section
open MeasureTheory Set
open scoped Topology ENNReal
namespace EHP
theorem complex_real_derivative_det (d : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = ‖d‖^2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
theorem lintegral_complex_image (s : Set ℂ) (hs : MeasurableSet s)
    (f d : ℂ → ℂ) (hd : ∀ z ∈ s, HasDerivAt f (d z) z)
    (hinj : InjOn f s) (g : ℂ → ℝ≥0∞) :
    (∫⁻ z in f '' s, g z) = ∫⁻ z in s, ENNReal.ofReal (‖d z‖^2) * g (f z) := by
  have hr (z : ℂ) (hz : z ∈ s) : HasFDerivWithinAt f
      ((ContinuousLinearMap.toSpanSingleton ℂ (d z)).restrictScalars ℝ) s z :=
    ((hd z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hr hinj g
  simpa only [complex_real_derivative_det, abs_sq] using h
theorem lintegral_complex_rectangle (S T : Set ℝ) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in {z : ℂ | z.re ∈ S ∧ z.im ∈ T}, g z) =
      ∫⁻ x in S, ∫⁻ y in T, g ((x : ℂ) + (y : ℂ)*Complex.I) := by
  let e := Complex.measurableEquivRealProd.symm
  have he (v : ℝ × ℝ) : e v = (v.1 : ℂ) + (v.2 : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [e, Complex.measurableEquivRealProd_symm_apply]
  have hp := Complex.volume_preserving_equiv_real_prod.symm
    Complex.measurableEquivRealProd
  have hset : MeasurableSet {z : ℂ | z.re ∈ S ∧ z.im ∈ T} :=
    (hS.preimage Complex.measurable_re).inter (hT.preimage Complex.measurable_im)
  rw [← lintegral_indicator hset]
  rw [← hp.lintegral_comp (hg.indicator hset)]
  change (∫⁻ v : ℝ × ℝ, ({z : ℂ | z.re ∈ S ∧ z.im ∈ T}.indicator g) (e v)) = _
  have hi (v : ℝ × ℝ) :
      ({z : ℂ | z.re ∈ S ∧ z.im ∈ T}.indicator g) (e v) =
        (S ×ˢ T).indicator (fun v : ℝ × ℝ => g (e v)) v := by
    classical
    by_cases hx : v.1 ∈ S <;> by_cases hy : v.2 ∈ T <;>
      simp [Set.indicator, he, hx, hy]
  simp_rw [hi]
  rw [lintegral_indicator (hS.prod hT), Measure.volume_eq_prod,
    ← Measure.prod_restrict S T]
  have hm : Measurable (fun v : ℝ × ℝ => g (e v)) := hg.comp e.measurable
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [he]
end EHP
