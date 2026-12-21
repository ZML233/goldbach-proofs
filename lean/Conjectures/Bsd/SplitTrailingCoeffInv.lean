import Mathlib

theorem Conjectures.Bsd.SplitTrailingCoeffInv : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), meromorphicTrailingCoeffAt (fun x => (f x)⁻¹) z = (meromorphicTrailingCoeffAt f z)⁻¹) := by
  intro f z
  exact meromorphicTrailingCoeffAt_inv
