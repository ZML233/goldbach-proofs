import Conjectures.Erdos.P114.M0233
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
noncomputable section
open MeasureTheory Complex Metric Set Filter
open scoped ENNReal Topology
namespace EHP
instance unitCircleProbability_nullSingletonClass : NullSingletonClass unitCircleProbability := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  unfold unitCircleProbability
  constructor
  intro z
  simp only [smul_apply, measure_singleton, smul_zero]
theorem integral_unitCircleProbability_eq_circleAverage (g : ℂ → ℝ) (hg : Measurable g) :
    (∫ ξ, g ξ ∂unitCircleProbability) = Real.circleAverage g 0 1 := by
  rw [unitCircleProbability, integral_smul_measure, ← map_circleMap_angular_volume,
    integral_map (continuous_circleMap 0 1).measurable.aemeasurable hg.aestronglyMeasurable]
  simp only [Real.circleAverage, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
theorem integrable_unitCircleProbability_of_circleIntegrable (g : ℂ → ℝ)
    (hg : Measurable g) (hi : CircleIntegrable g 0 1) :
    Integrable g unitCircleProbability := by
  unfold unitCircleProbability
  apply Integrable.smul_measure
  · rw [← map_circleMap_angular_volume]
    apply (integrable_map_measure hg.aestronglyMeasurable
      (continuous_circleMap 0 1).measurable.aemeasurable).mpr
    exact hi.1
  · exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos))
theorem unit_mobius_denominator_norm (v ξ : ℂ) (hv : ‖v‖ = 1) :
    ‖1 - ξ * v‖ = ‖ξ - v⁻¹‖ := by
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
  have he : (ξ - v⁻¹) * v = -(1 - ξ * v) := by
    rw [sub_mul, inv_mul_cancel₀ hv0]
    ring
  calc
    _ = ‖(ξ - v⁻¹) * v‖ := by rw [he, norm_neg]
    _ = _ := by rw [norm_mul, hv, mul_one]
theorem integrable_unit_mobius_log (v : ℂ) (hv : ‖v‖ = 1) :
    Integrable (fun ξ : ℂ => Real.log ‖1 - ξ * v‖) unitCircleProbability := by
  simp_rw [unit_mobius_denominator_norm v _ hv]
  exact integrable_unitCircleProbability_of_circleIntegrable _
    (Real.measurable_log.comp (continuous_id.sub continuous_const).norm.measurable)
    (circleIntegrable_log_norm_sub_const 1)
theorem integral_unit_mobius_log (v : ℂ) (hv : ‖v‖ = 1) :
    (∫ ξ : ℂ, Real.log ‖1 - ξ * v‖ ∂unitCircleProbability) = 0 := by
  simp_rw [unit_mobius_denominator_norm v _ hv]
  have hm : Measurable (fun ξ : ℂ => Real.log ‖ξ - v⁻¹‖) :=
    Real.measurable_log.comp (continuous_id.sub continuous_const).norm.measurable
  rw [integral_unitCircleProbability_eq_circleAverage _ hm]
  exact circleAverage_log_norm_sub_const₁ (by rw [norm_inv, hv, inv_one])
theorem one_le_lintegral_exp_of_integral_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ)
    (hg : Integrable g μ) (hmean : (∫ x, g x ∂μ) = 0) :
    1 ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ := by
  by_cases hi : Integrable (fun x => Real.exp (g x)) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => (Real.exp_pos _).le)]
    have H := integral_mono (hg.add (integrable_const (1 : ℝ))) hi
      (fun x => Real.add_one_le_exp (g x))
    dsimp only [Pi.add_apply] at H
    rw [integral_add hg (integrable_const (1 : ℝ)), hmean] at H
    simpa using ENNReal.ofReal_le_ofReal H
  · have htop : (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ) = ⊤ := by
      by_contra hh
      exact hi ((lintegral_ofReal_ne_top_iff_integrable
        (Real.continuous_exp.comp_aestronglyMeasurable hg.aestronglyMeasurable)
        (Eventually.of_forall fun x => (Real.exp_pos _).le)).mp hh)
    rw [htop]
    exact le_top
theorem one_le_mean_mobius_pair (v₁ v₂ : ℂ) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1)
    (x : ℝ) :
    1 ≤ ∫⁻ ξ : ℂ, ENNReal.ofReal
      ((‖1 - ξ * v₁‖ * ‖1 - ξ * v₂‖) ^ (-x)) ∂unitCircleProbability := by
  let g : ℂ → ℝ := fun ξ =>
    -x * (Real.log ‖1 - ξ * v₁‖ + Real.log ‖1 - ξ * v₂‖)
  have hg : Integrable g unitCircleProbability :=
    ((integrable_unit_mobius_log v₁ h₁).add (integrable_unit_mobius_log v₂ h₂)).const_mul _
  have hmean : (∫ ξ, g ξ ∂unitCircleProbability) = 0 := by
    rw [integral_const_mul, integral_add (integrable_unit_mobius_log v₁ h₁)
      (integrable_unit_mobius_log v₂ h₂), integral_unit_mobius_log v₁ h₁,
      integral_unit_mobius_log v₂ h₂, add_zero, mul_zero]
  have H := one_le_lintegral_exp_of_integral_zero unitCircleProbability g hg hmean
  convert H using 1
  apply lintegral_congr_ae
  filter_upwards [unitCircleProbability.ae_ne v₁⁻¹,
    unitCircleProbability.ae_ne v₂⁻¹] with ξ hξ₁ hξ₂
  have hp₁ : 0 < ‖1 - ξ * v₁‖ := by
    rw [unit_mobius_denominator_norm v₁ ξ h₁]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hξ₁)
  have hp₂ : 0 < ‖1 - ξ * v₂‖ := by
    rw [unit_mobius_denominator_norm v₂ ξ h₂]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hξ₂)
  rw [Real.rpow_def_of_pos (mul_pos hp₁ hp₂), Real.log_mul hp₁.ne' hp₂.ne']
  congr 2
  dsimp only [g]
  ring
end EHP
