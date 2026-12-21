import Mathlib

theorem Conjectures.Bsd.SplitDirichletLfunctionZeroIff : (by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), χ.IsPrimitive → s.re ≤ 0 → (DirichletCharacter.LFunction χ s = 0 ↔ χ.gammaFactor s = 0 ∧ (N ≠ 1 ∨ s ≠ 0))) := by
  classical
  intro N _ χ s hp hs
  exact DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hp hs
