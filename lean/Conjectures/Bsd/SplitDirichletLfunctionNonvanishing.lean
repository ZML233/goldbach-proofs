import Mathlib

theorem Conjectures.Bsd.SplitDirichletLfunctionNonvanishing : (by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), (χ ≠ 1 ∨ s ≠ 1) → 1 ≤ s.re → DirichletCharacter.LFunction χ s ≠ 0) := by
  classical
  intro N _ χ s h hs
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ h hs
