import Conjectures.Erdos.P114.M0434
import Conjectures.Erdos.P114.M0451
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EHP
theorem first_exterior_coefficient_energy
    (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    2 * Real.pi * ((1 - (p.natDegree : ℝ)⁻¹) / 2) ^ 2 *
        ‖iteratedDeriv p.natDegree H 0 / (p.natDegree.factorial : ℂ)‖ ^ 2 ≤
      sourceCoefficientExcess p p.natDegree (fun _ => deformationQuotient p) 1 := by
  let B : ℂ[X] := C (1 / 2 : ℂ) * (deformationQuotient p).derivative
  let W := weightedExteriorFunction B g H
  let a : ℝ := ((p.natDegree : ℝ) + 1) / (2 * p.natDegree)
  let b : ℝ := (1 - (p.natDegree : ℝ)⁻¹) / 2
  have hnp : 0 < p.natDegree := by omega
  have hsum := weighted_exterior_parseval p B hp hnp hcv g hg0 hga hg H hHa hH
  have hzero : ‖iteratedDeriv 0 W 0 / ((0 : ℕ).factorial : ℂ)‖ ^ 2 = a ^ 2 := by
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    dsimp only [W, B]
    rw [weightedExteriorFunction_zero _ g H hg0 hH0,
      deformation_first_coefficient_leadingCoeff p hp hnp]
    have he : ((p.natDegree : ℂ) + 1) / (2 * p.natDegree) = (a : ℂ) := by
      dsimp only [a]; push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hncoef : ‖iteratedDeriv p.natDegree W 0 / (p.natDegree.factorial : ℂ)‖ ^ 2 =
      b ^ 2 * ‖iteratedDeriv p.natDegree H 0 / (p.natDegree.factorial : ℂ)‖ ^ 2 := by
    dsimp only [W, B]
    rw [exterior_first_weight_coefficient p hn g H hga hg hH0 hHa hH]
    have he : (1 - (p.natDegree : ℂ)⁻¹) / 2 = (b : ℂ) := by
      dsimp only [b]; push_cast; rfl
    rw [he, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have Hsum := sum_le_tsum (f := fun k : ℕ => ENNReal.ofReal
    (2 * Real.pi * ‖iteratedDeriv k W 0 / (k.factorial : ℂ)‖ ^ 2)) ({0, p.natDegree} : Finset ℕ)
  simp only [Finset.sum_insert (show (0 : ℕ) ∉ ({p.natDegree} : Finset ℕ) by simp; omega),
    Finset.sum_singleton, hzero, hncoef] at Hsum
  rw [← hsum] at Hsum
  have Hreal := ENNReal.toReal_mono (polynomial_weighted_length_lt_top p B hnp).ne Hsum
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at Hreal
  rw [sourceCoefficientExcess_one_eq]
  change 2 * Real.pi * b ^ 2 * _ ≤ _ - 2 * Real.pi * a ^ 2
  dsimp only [B] at Hreal
  nlinarith
end EHP
