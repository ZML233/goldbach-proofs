import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderAnalyticNonneg : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z → 0 ≤ meromorphicOrderAt f z) := by
  classical
  intro f z hf
  rw [hf.meromorphicOrderAt_eq]
  cases analyticOrderAt f z with
  | top => simp
  | coe n => simp
