import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderOfAnalytic : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z → meromorphicOrderAt f z = ENat.map Nat.cast (analyticOrderAt f z)) := by
  classical
  intro f z hf
  exact hf.meromorphicOrderAt_eq
