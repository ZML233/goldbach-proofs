import Mathlib

theorem Conjectures.CenterManuscripts.NodalSubstitution : (by
  classical
  exact ∀ x t : ℚ, x * (1 + (x + 1) * t)^2 = (x + 1)^2 * (x^2 + 1) → ∃ y : ℚ, x ≠ -1 ∧ x * y^2 = (x + 1)^2 * (x^2 + 1)) := by
  intro x t h
  refine ⟨1 + (x + 1) * t, ?_, h⟩
  intro hx
  rw [hx] at h
  ring_nf at h
  norm_num at h
