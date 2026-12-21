import Mathlib
open Filter
open scoped ENat

theorem Conjectures.Bsd.SplitAnalyticOrderLeMul : by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z → AnalyticAt ℂ g z → analyticOrderAt f z ≤ analyticOrderAt (fun x => f x * g x) z := by
  intro f g z hf hg
  change analyticOrderAt f z ≤ analyticOrderAt (f * g) z
  rw [analyticOrderAt_mul hf hg]
  exact le_self_add
