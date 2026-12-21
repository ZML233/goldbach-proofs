import Mathlib

theorem Conjectures.Bsd.SplitAnalyticOrderPow : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ) (n : ℕ), AnalyticAt ℂ f z → analyticOrderAt (fun x => (f x) ^ n) z = n • analyticOrderAt f z) := by
  classical
  intro f z n hf
  exact analyticOrderAt_pow hf n
