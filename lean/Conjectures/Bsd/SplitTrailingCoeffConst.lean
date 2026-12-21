import Mathlib

theorem Conjectures.Bsd.SplitTrailingCoeffConst : (by classical exact ∀ (z c : ℂ), meromorphicTrailingCoeffAt (fun _ : ℂ => c) z = c) := by
  intro z c
  exact meromorphicTrailingCoeffAt_const
