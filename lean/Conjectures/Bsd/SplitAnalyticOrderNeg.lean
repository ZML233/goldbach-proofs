import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

theorem Conjectures.Bsd.SplitAnalyticOrderNeg : by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), analyticOrderAt (fun x => -f x) z = analyticOrderAt f z := by
  intro f z
  exact analyticOrderAt_neg (f := f) (z₀ := z)
