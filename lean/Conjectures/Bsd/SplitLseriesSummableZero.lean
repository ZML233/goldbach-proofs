import Mathlib

theorem Conjectures.Bsd.SplitLseriesSummableZero : (by classical exact ∀ s : ℂ, LSeriesSummable (0 : ℕ → ℂ) s) := by
  classical
  intro s
  exact LSeriesSummable_zero
