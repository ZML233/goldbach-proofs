import Conjectures.Erdos.P114.M0433
noncomputable section
open Polynomial Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem sourceSqrtCoefficient_one (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceSqrtCoefficient n Q 1 = C (1 / 2 : ℂ) * (Q 0).derivative := by
  simp [sourceSqrtCoefficient, sourceSqrtJet, polynomialFamilyDeriv, sourceSqrtTransport]
theorem modelSourceCoefficient_one (n : ℕ) :
    modelSourceCoefficient n 1 = ((n : ℝ) + 1) / (2 * n) := by
  simp [modelSourceCoefficient]
theorem sourceCoefficientExcess_one_eq (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceCoefficientExcess p n Q 1 =
      (∫⁻ z in lemniscate p, ENNReal.ofReal
        (‖(C (1 / 2 : ℂ) * (Q 0).derivative).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)).toReal -
        2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2 := by
  rw [sourceCoefficientExcess, sourceSqrtCoefficient_one, modelSourceCoefficient_one]
theorem sourceCoefficientExcess_one_congr (p : ℂ[X]) (n : ℕ) (Q R : ℂ → ℂ[X])
    (h : Q 0 = R 0) : sourceCoefficientExcess p n Q 1 = sourceCoefficientExcess p n R 1 := by
  simp only [sourceCoefficientExcess_one_eq, h]
end EHP
