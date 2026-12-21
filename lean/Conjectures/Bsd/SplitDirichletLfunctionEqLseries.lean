import Mathlib

theorem Conjectures.Bsd.SplitDirichletLfunctionEqLseries : (by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 < s.re → DirichletCharacter.LFunction χ s = LSeries (fun n => χ n) s) := by
  classical
  intro N _ χ s hs
  exact DirichletCharacter.LFunction_eq_LSeries χ hs
