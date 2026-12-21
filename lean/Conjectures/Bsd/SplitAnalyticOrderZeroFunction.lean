import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order

theorem Conjectures.Bsd.SplitAnalyticOrderZeroFunction : (by classical exact ∀ z : ℂ, analyticOrderAt (0 : ℂ → ℂ) z = ⊤) := by
  classical
  intro z
  exact analyticOrderAt_zero
