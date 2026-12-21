import Mathlib

theorem Conjectures.Bsd.SplitAnalyticOrderDerivShift : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z → analyticOrderAt (deriv f) z + 1 = analyticOrderAt (fun x => f x - f z) z) := by
  intro f z hf
  exact hf.analyticOrderAt_deriv_add_one
