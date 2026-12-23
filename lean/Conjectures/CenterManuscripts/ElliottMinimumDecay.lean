import Mathlib

theorem Conjectures.CenterManuscripts.ElliottMinimumDecay : (by
  classical
  exact ∀ A B γ : ℝ, 1 ≤ A → 1 ≤ B → 0 ≤ γ → (min A B)^(-γ) ≤ A^(-γ)+B^(-γ)) := by
  intro A B γ hA hB _
  rcases le_total A B with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith : 0 ≤ B) _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith : 0 ≤ A) _)
