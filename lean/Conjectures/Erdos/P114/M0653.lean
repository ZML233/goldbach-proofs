import Conjectures.Erdos.P114.M0643
import Conjectures.Erdos.P114.M0401
import Conjectures.Erdos.P114.M0212
noncomputable section
open Polynomial Complex MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem twoRayRelativeDensity_integrable (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 1 < R) :
    IntegrableOn (twoRayRelativeDensity p) (Ioi R) := by
  have hn0 : 0 < p.natDegree := by omega
  let : NeZero (2*p.natDegree) := ⟨by omega⟩
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn0 hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn0
    g hg0 hga (fun t ht => (hg t ht).1)
  exact (exterior_straight_tail_integral p hp hn hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hH0 hH1 hHa (fun t ht => (hH t ht).1) R hR).1
theorem twoRayRelativeDensity_eq_relative_sum (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (r : ℝ) (hr : 1 < r) :
    twoRayRelativeDensity p r =
      ((inverseSpeed p (r:ℂ)).toReal-(inverseSpeed (X^p.natDegree : ℂ[X]) (r:ℂ)).toReal) +
      ((inverseSpeed p (-r:ℂ)).toReal-(inverseSpeed (X^p.natDegree : ℂ[X]) (-r:ℂ)).toReal) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rw [twoRayRelativeDensity_eq_sum p (by omega) hcv r hr,
    inverseSpeed_X_pow p.natDegree hn _ hc,
    inverseSpeed_X_pow p.natDegree hn _ (neg_ne_zero.mpr hc)]
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr0.le _)]
  ring
theorem line_relative_outer_integral (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R T : ℝ) (hR : 1 < R) (hRT : R ≤ T) :
    (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal -
      (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal =
    (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
      (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
        ∫ r in R..T, twoRayRelativeDensity p r := by
  have hn0 : 0 < p.natDegree := by omega
  have hq0 : 0 < (X^p.natDegree : ℂ[X]).natDegree := by simpa using hn0
  let f : ℝ → ℝ := fun r => (inverseSpeed p (r:ℂ)).toReal
  let g : ℝ → ℝ := fun r => (inverseSpeed (X^p.natDegree : ℂ[X]) (r:ℂ)).toReal
  have hf : ∀ a b, IntervalIntegrable f volume a b := inverse_real_speed_interval_integrable p hn0
  have hg : ∀ a b, IntervalIntegrable g volume a b := inverse_real_speed_interval_integrable _ hq0
  have hs := symmetric_interval_outer_integral (fun r => f r-g r)
    (fun a b => (hf a b).sub (hg a b)) R T
  have hid : (∫ r in R..T, (f r-g r)+(f (-r)-g (-r))) =
      ∫ r in R..T, twoRayRelativeDensity p r := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hh : 1 < r := hR.trans_le ((uIcc_of_le hRT ▸ hr).1)
    simpa only [f, g, Complex.ofReal_neg] using
      (twoRayRelativeDensity_eq_relative_sum p hn hcv r hh).symm
  rw [hid, intervalIntegral.integral_sub (hf (-T) T) (hg (-T) T),
    intervalIntegral.integral_sub (hf (-R) R) (hg (-R) R)] at hs
  have hT0 : 0 < T := (zero_lt_one.trans hR).trans_le hRT
  have hpr := inverse_line_segment_real_integral p hn0 (-R) R (by linarith)
  have hpt := inverse_line_segment_real_integral p hn0 (-T) T (by linarith)
  have hqr := inverse_line_segment_real_integral (X^p.natDegree : ℂ[X]) hq0 (-R) R (by linarith)
  have hqt := inverse_line_segment_real_integral (X^p.natDegree : ℂ[X]) hq0 (-T) T (by linarith)
  simp only [eval_pow, eval_X] at hqr hqt
  rw [hpr, hpt, hqr, hqt]
  change (∫ r in (-T)..T, g r) - (∫ r in (-T)..T, f r) =
    (∫ r in (-R)..R, g r) - (∫ r in (-R)..R, f r) - _
  linarith
theorem lineDeficit_eq_core_sub_tail (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 1 < R) :
    lineDeficit p =
    (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
      (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
        ∫ r in Ioi R, twoRayRelativeDensity p r := by
  have hn0 : 0 < p.natDegree := by omega
  have hlim := intervalIntegral_tendsto_integral_Ioi R
    (twoRayRelativeDensity_integrable p hp hn hcv R hR)
    (tendsto_pow_atTop (α := ℝ) hn0.ne')
  have he : (fun U : ℝ => 2*p.natDegree*U-
      (μH[1] (inverseLineTruncation p U)).toReal) =ᶠ[atTop]
      (fun U : ℝ =>
        (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
          (μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
            ∫ r in R..U^p.natDegree, twoRayRelativeDensity p r) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      (tendsto_pow_atTop (α := ℝ) hn0.ne').eventually (eventually_ge_atTop R)] with U hU hUR
    have hh := line_relative_outer_integral p hn hcv R (U^p.natDegree) hR hUR
    rw [power_line_truncation_length p.natDegree hn0 U hU,
      ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  exact tendsto_nhds_unique (tendsto_lineDeficit p hp hn0)
    ((hlim.const_sub _).congr' he.symm)
end EHP
