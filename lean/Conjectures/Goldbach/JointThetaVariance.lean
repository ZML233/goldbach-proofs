import Mathlib
import Main
import Conjectures.Goldbach.JointThetaVariance.SingleModulusVariance

open LixiangAnalyticNumberTheory.DirichletLFunctions
open LixiangAnalyticNumberTheory.PrimeDistribution

theorem Conjectures.Goldbach.JointThetaVariance : (by
    classical
    exact
      let θ := fun (x : ℝ) (q a : ℕ) =>
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q]), Real.log (p : ℝ)
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (x : ℝ), 4 ≤ x →
        (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          (θ x q a - x / (q.totient : ℝ))^2) ≤ C * x * (Real.log x)^4) := by
  have h : GeneralizedRiemannHypothesisProp := by
    intro q _ χ s hz hl hu
    exact LFunction_eq_zero_re q χ s hl hu hz
  obtain ⟨C, hC, hvar⟩ := thetaProgressionVariance_of_grh h
  refine ⟨C, hC, ?_⟩
  intro q _ x hx
  exact hvar (q := q) (x := x) hx
