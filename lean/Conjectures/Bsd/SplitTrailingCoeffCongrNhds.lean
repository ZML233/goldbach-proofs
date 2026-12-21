import Mathlib

theorem Conjectures.Bsd.SplitTrailingCoeffCongrNhds : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), f =ᶠ[nhdsWithin z {z}ᶜ] g → meromorphicTrailingCoeffAt f z = meromorphicTrailingCoeffAt g z) := by
  intro f g z h
  exact meromorphicTrailingCoeffAt_congr_nhdsNE h
