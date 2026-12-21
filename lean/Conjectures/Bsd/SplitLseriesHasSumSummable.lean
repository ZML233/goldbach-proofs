import Mathlib

theorem Conjectures.Bsd.SplitLseriesHasSumSummable : (by classical exact ∀ (f : ℕ → ℂ) (s x : ℂ), LSeriesHasSum f s x → LSeriesSummable f s) := by
  intro f s x h
  exact h.summable
