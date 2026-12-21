import Mathlib

theorem Conjectures.Bsd.SplitLseriesSummableHasSum : (by classical exact ∀ (f : ℕ → ℂ) (s : ℂ), LSeriesSummable f s → LSeriesHasSum f s (LSeries f s)) := by
  intro f s h
  exact h.hasSum
