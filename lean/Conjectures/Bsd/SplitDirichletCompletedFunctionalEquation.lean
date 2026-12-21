import Mathlib

theorem Conjectures.Bsd.SplitDirichletCompletedFunctionalEquation : (by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ s : ℂ, DirichletCharacter.completedLFunction χ (1 - s) = (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction χ⁻¹ s) := by
  classical
  intro N _ χ hχ s
  exact hχ.completedLFunction_one_sub s
