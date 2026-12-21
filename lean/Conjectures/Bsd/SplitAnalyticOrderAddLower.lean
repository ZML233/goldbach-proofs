import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitAnalyticOrderAddLower : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), min (analyticOrderAt f z) (analyticOrderAt g z) ≤ analyticOrderAt (fun x => f x + g x) z) := by
  exact fun f g z => le_analyticOrderAt_add (f := f) (g := g) (z₀ := z)
