import Mathlib

theorem Conjectures.Bsd.SplitAnalyticOrderAddNe : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), analyticOrderAt f z ≠ analyticOrderAt g z → analyticOrderAt (fun x => f x + g x) z = min (analyticOrderAt f z) (analyticOrderAt g z)) := by
  classical
  intro f g z h
  exact analyticOrderAt_add_of_ne h
