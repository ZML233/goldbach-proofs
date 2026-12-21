import Mathlib

theorem Conjectures.Bsd.SplitAnalyticOrderIteratedDeriv : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ) (n : ℕ), AnalyticAt ℂ f z → (analyticOrderAt f z = (n : ℕ∞) ↔ (∀ k < n, iteratedDeriv k f z = 0) ∧ iteratedDeriv n f z ≠ 0)) := by
  classical
  intro f z n hf
  exact analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf
