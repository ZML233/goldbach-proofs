import Conjectures.Erdos.P114.M0004
import Conjectures.Erdos.P114.M0005
import Mathlib.Analysis.Analytic.Uniqueness
noncomputable section
open Polynomial Complex Metric Filter Set
open scoped Topology BigOperators NNReal ENNReal
namespace EHP
theorem analytic_taylor_hasSum_on_disk (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (z : ℂ) (hz : ‖z‖ < r) :
    HasSum (fun k : ℕ => z ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ))) (f z) := by
  have hrad : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.le
  have hs := (show DifferentiableOn ℂ f (closedBall (0 : ℂ) (r.toNNReal : ℝ)) by
    simpa only [hrad] using hf.differentiableOn).hasFPowerSeriesOnBall
      (by exact_mod_cast (show (0 : ℝ) < (r.toNNReal : ℝ) by rwa [hrad]))
  have h0 := (hf 0 (mem_closedBall_self hr.le)).hasFPowerSeriesAt
  have he := hs.hasFPowerSeriesAt.eq_formalMultilinearSeries h0
  rw [he] at hs
  have H := hs.hasSum_sub (y := z) (by
    rw [Metric.eball_coe]
    simpa only [mem_ball, dist_zero_right, hrad] using hz)
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using H
def seriesPerturbationFactor (q : ℝ) : ℝ :=
  q / Real.sqrt (1 - q ^ 2) + (q / Real.sqrt (1 - q ^ 2)) ^ 2
theorem seriesPerturbationFactor_nonneg (q : ℝ) (hq : 0 ≤ q) :
    0 ≤ seriesPerturbationFactor q := by unfold seriesPerturbationFactor; positivity
theorem analytic_square_norm_change_le_mean (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (z : ℂ) (hz : ‖z‖ < r) :
    ‖f z‖ ^ 2 - ‖f 0‖ ^ 2 ≤
      Real.circleAverage (fun w => ‖f w‖ ^ 2) 0 r * seriesPerturbationFactor (‖z‖ / r) := by
  let u : ℕ → ℂ := fun k => (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ))
  have hu (k : ℕ) : ‖u k‖ ^ 2 =
      ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k) := by
    dsimp only [u]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    rw [← pow_mul]
    ring
  have hp := analytic_circle_parseval f r hr hf
  have hp' : HasSum (fun k : ℕ => ‖u k‖ ^ 2)
      (Real.circleAverage (fun w => ‖f w‖ ^ 2) 0 r) := by simpa only [hu] using hp
  have hnr : ‖z / (r : ℂ)‖ = ‖z‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hz' : ‖z / (r : ℂ)‖ < 1 := by rw [hnr, div_lt_one hr]; exact hz
  have hsum : HasSum (fun k => (z / (r : ℂ)) ^ k • u k) (f z) := by
    convert! analytic_taylor_hasSum_on_disk f r hr hf z hz using 1
    ext k
    dsimp only [u]
    simp only [smul_eq_mul, div_pow]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have H := norm_sq_change_of_power_series u (z / (r : ℂ)) (f z)
    (Real.circleAverage (fun w => ‖f w‖ ^ 2) 0 r) hz' hp'.summable hp'.tsum_eq.le hsum
  have hu0 : u 0 = f 0 := by simp [u]
  simpa only [hu0, hnr, seriesPerturbationFactor] using H
end EHP
