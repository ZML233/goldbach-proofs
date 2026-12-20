import Conjectures.Erdos.P114.M0231
import Conjectures.Erdos.P114.M0637
import Conjectures.Erdos.P114.M0221
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
noncomputable section
open Polynomial Complex MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem inverseSpeed_finite_of_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (w : ℂ) (hw : w ∉ criticalValues p) : inverseSpeed p w ≠ ⊤ := by
  classical
  let : Fintype (p.eval ⁻¹' {w}) := (fiber_finite p hn w).fintype
  unfold inverseSpeed
  rw [tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro z hz
  apply ENNReal.inv_ne_top.mpr
  have hd : p.derivative.eval z.1 ≠ 0 := by
    intro he
    exact hw ⟨z.1, he, z.2⟩
  simpa only [ne_eq, ENNReal.coe_eq_zero, nnNorm_eq_zero] using hd
theorem inverse_real_speed_interval_integrable (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => (inverseSpeed p (r:ℂ)).toReal) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  have hm : AEMeasurable (fun r : ℝ => inverseSpeed p (r:ℂ)) (volume.restrict (Icc a b)) :=
    ((inverseSpeed_measurable p hn).comp Complex.continuous_ofReal.measurable).aemeasurable
  have hf : (∫⁻ r in Icc a b, inverseSpeed p (r:ℂ)) ≠ ⊤ := by
    rw [← inverse_line_segment_length p hn a b]
    exact (inverse_line_segment_length_lt_top p hn a b).ne
  have hi : IntegrableOn (fun r : ℝ => (inverseSpeed p (r:ℂ)).toReal) (Icc a b) :=
    integrable_toReal_of_lintegral_ne_top hm hf
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  exact hi.mono_set Ioc_subset_Icc_self
theorem inverse_line_segment_real_integral (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) (hab : a ≤ b) :
    (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc a b))).toReal =
      ∫ r in a..b, (inverseSpeed p (r:ℂ)).toReal := by
  have hm : AEMeasurable (fun r : ℝ => inverseSpeed p (r:ℂ)) (volume.restrict (Icc a b)) :=
    ((inverseSpeed_measurable p hn).comp Complex.continuous_ofReal.measurable).aemeasurable
  have hf : (∫⁻ r in Icc a b, inverseSpeed p (r:ℂ)) ≠ ⊤ := by
    rw [← inverse_line_segment_length p hn a b]
    exact (inverse_line_segment_length_lt_top p hn a b).ne
  rw [inverse_line_segment_length p hn a b, ← integral_toReal hm (ae_lt_top' hm hf),
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
theorem symmetric_interval_outer_integral (f : ℝ → ℝ)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (R T : ℝ) :
    (∫ r in (-T)..T, f r) - (∫ r in (-R)..R, f r) =
      ∫ r in R..T, f r+f (-r) := by
  have hin : IntervalIntegrable (fun r => f (-r)) volume R T := by
    simpa only [neg_neg] using
      ((IntervalIntegrable.iff_comp_neg (f := f) (a := -R) (b := -T)).mp (hi (-R) (-T)))
  rw [intervalIntegral.integral_add (hi R T) hin, intervalIntegral.integral_comp_neg]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (-T) (-R)) (hi (-R) T)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-R) R) (hi R T)
  linarith
theorem twoRayRelativeDensity_eq_sum (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (r : ℝ) (hr : 1 < r) :
    twoRayRelativeDensity p r = (inverseSpeed p (r:ℂ)).toReal+
      (inverseSpeed p (-r:ℂ)).toReal-2*r^((p.natDegree:ℝ)⁻¹-1) := by
  have hp : (r:ℂ) ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    dsimp only at he
    have hh := hcv ζ hζ
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] at hh
    linarith
  have hm : (-r:ℂ) ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    dsimp only at he
    have hh := hcv ζ hζ
    rw [he, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr)] at hh
    linarith
  unfold twoRayRelativeDensity
  rw [ENNReal.toReal_add (inverseSpeed_finite_of_regular p hn _ hp)
    (inverseSpeed_finite_of_regular p hn _ hm)]
end EHP
