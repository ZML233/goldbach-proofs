import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

theorem Conjectures.Bsd.SplitAnalyticOrderZeroIff : by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), (analyticOrderAt f z = 0 ↔ (¬ AnalyticAt ℂ f z ∨ f z ≠ 0)) := by
  intro f z
  exact analyticOrderAt_eq_zero
