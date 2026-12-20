import Conjectures.Erdos.P114.M0220
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
noncomputable section
open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal
namespace EHP
theorem lintegral_unitCircle_Ioc (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, g ξ ∂(μH[1] : Measure ℂ) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [lintegral_unitCircle g hg, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  let G : Real.Angle → ℝ≥0∞ := fun θ => g (θ.toCircle : ℂ)
  have H₀ := AddCircle.lintegral_preimage (2 * Real.pi) 0 G
  have Hπ := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi) G
  have H := Hπ.trans H₀.symm
  simpa only [G, Real.Angle.toCircle_coe, Circle.coe_exp, circleMap, zero_add,
    Complex.ofReal_one, one_mul, show -Real.pi + 2 * Real.pi = Real.pi by ring] using! H
def unitCircleProbability : Measure ℂ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1)
theorem unitCircle_measure : μH[1] (sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  have H := lintegral_unitCircle_Ioc (fun _ => (1 : ℝ≥0∞)) measurable_const
  simpa only [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero] using H
instance unitCircleProbability_isProbabilityMeasure : IsProbabilityMeasure unitCircleProbability := by
  constructor
  rw [unitCircleProbability, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    unitCircle_measure, ENNReal.inv_mul_cancel
      (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top]
theorem lintegral_unitCircleProbability (g : ℂ → ℝ≥0∞) :
    ∫⁻ ξ, g ξ ∂unitCircleProbability = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ ξ in sphere (0 : ℂ) 1, g ξ ∂(μH[1] : Measure ℂ) := by
  rw [unitCircleProbability, lintegral_smul_measure, smul_eq_mul]
theorem lintegral_unitCircleProbability_angle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ξ, g ξ ∂unitCircleProbability = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) := by
  rw [lintegral_unitCircleProbability, lintegral_unitCircle_Ioc g hg]
theorem map_circleMap_angular_volume :
    Measure.map (circleMap (0 : ℂ) 1) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      (μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (continuous_circleMap 0 1).measurable]
  exact (lintegral_unitCircle_Ioc g hg).symm
theorem lintegral_unitCircle_Ioc_ae (g : ℂ → ℝ≥0∞)
    (hg : AEMeasurable g ((μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1))) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, g ξ ∂(μH[1] : Measure ℂ) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) := by
  rw [← map_circleMap_angular_volume] at hg ⊢
  exact lintegral_map' hg (continuous_circleMap 0 1).measurable.aemeasurable
theorem lintegral_unitCircleProbability_angle_ae (g : ℂ → ℝ≥0∞)
    (hg : AEMeasurable g ((μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1))) :
    ∫⁻ ξ, g ξ ∂unitCircleProbability = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) := by
  rw [lintegral_unitCircleProbability, lintegral_unitCircle_Ioc_ae g hg]
end EHP
