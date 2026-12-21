import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitAnalyticOrderDerivIff : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z → f z = 0 → ∀ (n : ℕ), ((n : ℕ∞) ≤ analyticOrderAt (deriv f) z ↔ (n : ℕ∞) + 1 ≤ analyticOrderAt f z)) := by
  exact fun f z hf hz n => analyticOrderAt_deriv_ge_iff hf hz
