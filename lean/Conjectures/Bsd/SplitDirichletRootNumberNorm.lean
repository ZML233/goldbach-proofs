import Mathlib.NumberTheory.LSeries.Nonvanishing

theorem Conjectures.Bsd.SplitDirichletRootNumberNorm : by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ‖DirichletCharacter.rootNumber χ‖ = 1 := by
  intro N _ χ hχ
  exact DirichletCharacter.norm_rootNumber hχ
