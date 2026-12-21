import Mathlib

theorem Conjectures.Bsd.SplitAnalyticOrderNeZeroValue : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), analyticOrderAt f z ≠ 0 → f z = 0) := by
  intro f z h
  by_cases hf : AnalyticAt ℂ f z
  · exact not_not.mp (mt hf.analyticOrderAt_eq_zero.mpr h)
  · exact (h (by simp [analyticOrderAt, hf])).elim
