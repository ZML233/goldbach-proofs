import Mathlib

theorem Conjectures.Bsd.SplitLseriesSummableIffReEq : (by classical exact ∀ (f : ℕ → ℂ) (s s' : ℂ), s.re = s'.re → (LSeriesSummable f s ↔ LSeriesSummable f s')) := by
  intro f s s' hre
  exact ⟨fun h => h.of_re_le_re hre.le, fun h => h.of_re_le_re hre.symm.le⟩
