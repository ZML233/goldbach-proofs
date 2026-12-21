import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderInv : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), meromorphicOrderAt f⁻¹ z = - meromorphicOrderAt f z) := by
  intro f z
  exact meromorphicOrderAt_inv
