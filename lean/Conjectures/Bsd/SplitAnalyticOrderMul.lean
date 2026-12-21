import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitAnalyticOrderMul : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z → AnalyticAt ℂ g z → analyticOrderAt (fun x => f x * g x) z = analyticOrderAt f z + analyticOrderAt g z) := by
  exact fun f g z hf hg => analyticOrderAt_mul hf hg
