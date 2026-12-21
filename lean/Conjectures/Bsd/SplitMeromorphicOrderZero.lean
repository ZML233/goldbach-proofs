import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderZero : (by classical exact ∀ z : ℂ, meromorphicOrderAt (0 : ℂ → ℂ) z = ⊤) := by
  intro z
  simp [meromorphicOrderAt_eq_top_iff]
