import Mathlib

theorem Conjectures.Bsd.SplitDirichletLfunctionDifferentiableAt : (by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), (s ≠ 1 ∨ χ ≠ 1) → DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s) := by
  intro N _ χ s h
  exact DirichletCharacter.differentiableAt_LFunction χ s h
