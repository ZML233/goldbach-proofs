import Conjectures.Erdos.P114.M0475
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Isometry
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem lintegral_source_lines_eq_plane (f : ℂ → ℝ≥0∞) (hf : Measurable f) (θ : ℝ) :
    (∫⁻ h : ℝ, ∫⁻ x : ℝ,
      f (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) =
        ∫⁻ z : ℂ, f z := by
  let g : ℝ × ℝ → ℂ := fun v =>
    Complex.exp ((θ : ℂ) * Complex.I) * ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have he : g = (rotation (Circle.exp θ)) ∘ Complex.measurableEquivRealProd.symm := by
    funext v
    simp only [g, Function.comp_apply, rotation_apply, Circle.coe_exp,
      Complex.measurableEquivRealProd_symm_apply]
    congr 1
    apply Complex.ext <;> simp
  have hp : MeasurePreserving g (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) := by
    rw [he]
    exact (rotation (Circle.exp θ)).measurePreserving.comp
      (Complex.volume_preserving_equiv_real_prod.symm _)
  calc
    _ = ∫⁻ v : ℝ × ℝ, f (g v) ∂(volume.prod volume) :=
      (lintegral_prod_symm _ (hf.comp hg).aemeasurable).symm
    _ = ∫⁻ v : ℝ × ℝ, f (g v) := by rw [Measure.volume_eq_prod]
    _ = _ := hp.lintegral_comp hf
end EHP
