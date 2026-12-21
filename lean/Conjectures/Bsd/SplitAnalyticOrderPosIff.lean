import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitAnalyticOrderPosIff : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z → (0 < analyticOrderAt f z ↔ f z = 0)) := by
  exact fun f z hf => by rw [pos_iff_ne_zero, analyticOrderAt_ne_zero, and_iff_right hf]
