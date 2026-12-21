import Mathlib

theorem Conjectures.Bsd.SplitDirichletLfunctionDifferentiable : (by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → Differentiable ℂ (DirichletCharacter.LFunction χ)) := by
  intro N _ χ hχ s
  exact DirichletCharacter.differentiableAt_LFunction χ s (Or.inr hχ)
