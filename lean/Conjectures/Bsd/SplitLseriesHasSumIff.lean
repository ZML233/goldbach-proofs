import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Basic

open scoped ENat

theorem Conjectures.Bsd.SplitLseriesHasSumIff : (by classical exact ∀ (f : ℕ → ℂ) (s x : ℂ), (LSeriesHasSum f s x ↔ LSeriesSummable f s ∧ LSeries f s = x)) := by
  intro f s x
  exact LSeriesHasSum_iff
