import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

theorem Conjectures.Bsd.SplitAnalyticOrderTopIff : by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), (analyticOrderAt f z = ⊤ ↔ ∀ᶠ x in nhds z, f x = 0) := by
  intro f z
  exact analyticOrderAt_eq_top
