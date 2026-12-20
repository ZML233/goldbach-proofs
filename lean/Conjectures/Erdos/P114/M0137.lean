import Conjectures.Erdos.P114.M0120
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
noncomputable section
open Polynomial
open scoped Pointwise
namespace EHP
theorem criticalValues_add_C (p : ℂ[X]) (k : ℂ) :
    criticalValues (p + C k) = (fun v => v + k) '' criticalValues p := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨p.eval ζ, ⟨ζ, ?_, rfl⟩, ?_⟩
    · simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using hζ
    · simp only [eval_add, eval_C]
  · rintro ⟨v, ⟨ζ, hζ, rfl⟩, rfl⟩
    refine ⟨ζ, ?_, ?_⟩
    · simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using hζ
    · simp only [eval_add, eval_C]
theorem criticalValues_diam_add_C (p : ℂ[X]) (k : ℂ) :
    Metric.diam (criticalValues (p + C k)) = Metric.diam (criticalValues p) := by
  rw [criticalValues_add_C]
  exact (isometry_add_right k).diam_image _
theorem criticalValues_affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    criticalValues (affineNormalizedPolynomial p a b) =
      (fun v => (a ^ p.natDegree)⁻¹ * v) '' criticalValues p := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨p.eval (a * ζ + b), ⟨a * ζ + b, ?_, rfl⟩, ?_⟩
    · exact (affineNormalizedPolynomial_critical p a b ζ ha).mp hζ
    · exact (affineNormalizedPolynomial_eval p a b ζ).symm
  · rintro ⟨v, ⟨ζ, hζ, rfl⟩, rfl⟩
    have hc : a * ((ζ - b) / a) + b = ζ := by field_simp; ring
    refine ⟨(ζ - b) / a, ?_, ?_⟩
    · change IsCriticalPoint (affineNormalizedPolynomial p a b) ((ζ - b) / a)
      rw [affineNormalizedPolynomial_critical p a b _ ha, hc]
      exact hζ
    · change (affineNormalizedPolynomial p a b).eval ((ζ - b) / a) = (a ^ p.natDegree)⁻¹ * p.eval ζ
      rw [affineNormalizedPolynomial_eval, hc]
theorem criticalValues_diam_affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    Metric.diam (criticalValues (affineNormalizedPolynomial p a b)) =
      (‖a‖ ^ p.natDegree)⁻¹ * Metric.diam (criticalValues p) := by
  rw [criticalValues_affineNormalizedPolynomial p a b ha]
  change Metric.diam ((a ^ p.natDegree)⁻¹ • criticalValues p) = _
  rw [diam_smul₀, norm_inv, norm_pow]
end EHP
