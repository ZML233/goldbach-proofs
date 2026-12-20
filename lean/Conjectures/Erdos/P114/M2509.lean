import Conjectures.Erdos.P114.M2506
import Conjectures.Erdos.P114.M2474
noncomputable section
open Polynomial Complex Metric
open scoped ENNReal
namespace EHP
theorem quartic_large_diameter_gap (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (1 / 15 : ℝ) ≤ Metric.diam (criticalValues p) / 2) :
    (3 / 40 : ℝ) * (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) <
      (length (model 4)).toReal - (length p).toReal := by
  let δ : ℝ := Metric.diam (criticalValues p) / 2
  let t : ℝ := δ ^ ((4 : ℝ)⁻¹)
  have hδnonneg : 0 ≤ δ := div_nonneg Metric.diam_nonneg (by norm_num)
  have ht : 0 ≤ t := Real.rpow_nonneg hδnonneg _
  have ht4 : t ^ 4 = δ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδnonneg]
    norm_num
  have hsmall : (139 / 275 : ℝ) < t := by
    apply lt_of_pow_lt_pow_left₀ 4 ht
    rw [ht4]
    exact lt_of_lt_of_le (by norm_num) hδ
  have Hmass := quartic_circle_mass_bound_real p hp hd hc hcv
  have Hgap := quartic_universal_model_gap
  change (length p).toReal + (29 / 20 : ℝ) * t ≤ mobiusUniversalBound 4 at Hmass
  change (3 / 40 : ℝ) * t < _
  linarith
theorem quartic_large_diameter_strict (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (1 / 15 : ℝ) ≤ Metric.diam (criticalValues p) / 2) :
    length p < length (model 4) := by
  have H := quartic_large_diameter_gap p hp hd hc hcv hδ
  have hnonneg : 0 ≤ (3 / 40 : ℝ) *
      (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) := by positivity
  have Hreal : (length p).toReal < (length (model 4)).toReal := by linarith
  exact (ENNReal.toReal_lt_toReal (length_lt_top p (by omega)).ne
    (length_lt_top (model 4) (by
      change 0 < (X ^ 4 - C (1 : ℂ)).natDegree
      rw [natDegree_X_pow_sub_C]
      norm_num)).ne).mp Hreal
end EHP
