import Mathlib

theorem Conjectures.Bsd.SplitAnalyticOrderFactorNonzero : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ) (n : ℕ), AnalyticAt ℂ f z → (analyticOrderAt f z = (n : ℕ∞) ↔ ∃ g : (ℂ → ℂ), AnalyticAt ℂ g z ∧ g z ≠ 0 ∧ ∀ᶠ x in nhds z, f x = (x - z) ^ n * g x)) := by
  intro f z n hf
  exact hf.analyticOrderAt_eq_natCast
