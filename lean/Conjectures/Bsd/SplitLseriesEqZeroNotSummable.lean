import Mathlib.NumberTheory.LSeries.Basic

theorem Conjectures.Bsd.SplitLseriesEqZeroNotSummable : (by classical exact ∀ (f : ℕ → ℂ) (s : ℂ), ¬ LSeriesSummable f s → LSeries f s = 0) := by
  exact fun f s h => LSeries.eq_zero_of_not_LSeriesSummable f s h
