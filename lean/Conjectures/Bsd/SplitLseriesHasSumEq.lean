import Mathlib

theorem Conjectures.Bsd.SplitLseriesHasSumEq : (by classical exact ∀ (f : ℕ → ℂ) (s x : ℂ), LSeriesHasSum f s x → LSeries f s = x) := by
  intro f s x h
  exact h.LSeries_eq
