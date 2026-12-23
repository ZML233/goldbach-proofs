import Mathlib

theorem Conjectures.CenterManuscripts.QueryProduct : (by
  classical
  exact ∀ (I : Finset ℕ) (g : ℕ → ℚ → ℚ → ℚ), ((∃ x y : ℚ, (∏ i ∈ I, g i x y) = 0) ↔ ∃ i ∈ I, ∃ x y : ℚ, g i x y = 0)) := by
  classical
  intro I g
  constructor
  · rintro ⟨x, y, h⟩
    rw [Finset.prod_eq_zero_iff] at h
    obtain ⟨i, hi, hg⟩ := h
    exact ⟨i, hi, x, y, hg⟩
  · rintro ⟨i, hi, x, y, hg⟩
    exact ⟨x, y, Finset.prod_eq_zero hi hg⟩
