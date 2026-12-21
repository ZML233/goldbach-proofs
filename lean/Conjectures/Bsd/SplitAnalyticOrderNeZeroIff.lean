import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order

theorem Conjectures.Bsd.SplitAnalyticOrderNeZeroIff : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), (analyticOrderAt f z ≠ 0 ↔ (AnalyticAt ℂ f z ∧ f z = 0))) := by
  exact fun f z => analyticOrderAt_ne_zero
