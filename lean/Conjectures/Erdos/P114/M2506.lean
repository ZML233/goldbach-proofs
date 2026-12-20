import Conjectures.Erdos.P114.M0629
import Conjectures.Erdos.P114.M2504
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem sqrt_sqrt_eq_rpow_quarter (s : ℝ) (hs : 0 ≤ s) :
    Real.sqrt (Real.sqrt s) = s ^ ((4 : ℝ)⁻¹) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs]
  norm_num
theorem quartic_circle_mass_bound (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 4)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    length p + ENNReal.ofReal ((29 / 20 : ℝ) *
      (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹)) ≤
        ENNReal.ofReal (mobiusUniversalBound 4) := by
  apply length_add_critical_diameter_le_of_line_bound 4 (by norm_num) (29 / 20)
    (by norm_num) _ p hp hd hc hcv
  intro q hq hdq _hcenter hpair w₀ u hu hline
  have H := (quartic_line_comparison q hq hdq hpair w₀ u hu hline).le
  rw [sqrt_sqrt_eq_rpow_quarter _ (div_nonneg Metric.diam_nonneg (by norm_num))] at H
  exact H
theorem quartic_circle_mass_bound_real (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 4)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    (length p).toReal + (29 / 20 : ℝ) *
      (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) ≤ mobiusUniversalBound 4 := by
  have H := quartic_circle_mass_bound p hp hd hc hcv
  have hnonneg : 0 ≤ (29 / 20 : ℝ) * (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have hU : 0 ≤ mobiusUniversalBound 4 := by
    unfold mobiusUniversalBound
    have hg := gamma_negative_inverse_degree 4 (by norm_num)
    have hq : Real.Gamma (-(4 : ℝ)⁻¹) / Real.Gamma ((1 - (4 : ℝ)⁻¹) / 2) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hg.le (sq_nonneg _)
    nlinarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hq]
  have Hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_add (length_lt_top p (by omega)).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofReal hU] at Hreal
  exact Hreal
end EHP
