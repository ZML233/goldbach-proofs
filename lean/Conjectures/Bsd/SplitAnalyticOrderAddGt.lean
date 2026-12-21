import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitAnalyticOrderAddGt : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), analyticOrderAt g z < analyticOrderAt f z → analyticOrderAt (fun x => f x + g x) z = analyticOrderAt g z) := by
  exact fun f g z h => analyticOrderAt_add_eq_right_of_lt h
