import Mathlib

theorem Conjectures.Bsd.SplitLseriesSummableOfReLe : (by classical exact ∀ (f : ℕ → ℂ) (s s' : ℂ), s.re ≤ s'.re → LSeriesSummable f s → LSeriesSummable f s') := by
  classical
  intro f s s' hle hs
  exact hs.of_re_le_re hle
