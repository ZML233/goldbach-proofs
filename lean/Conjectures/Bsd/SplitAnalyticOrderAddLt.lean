import Mathlib

theorem Conjectures.Bsd.SplitAnalyticOrderAddLt : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), analyticOrderAt f z < analyticOrderAt g z → analyticOrderAt (fun x => f x + g x) z = analyticOrderAt f z) := by
  intro f g z hlt
  exact analyticOrderAt_add_eq_left_of_lt hlt
