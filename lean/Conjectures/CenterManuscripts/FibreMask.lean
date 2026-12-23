import Mathlib

theorem Conjectures.CenterManuscripts.FibreMask : (by
  classical
  exact ∀ (S : Finset ℚ) (x : ℚ), ((∏ s ∈ S, (x - s)) = 0 ↔ x ∈ S)) := by
  classical
  intro S x
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [sub_eq_zero] at h
    rwa [h]
  · intro hx
    exact ⟨x, hx, sub_self x⟩
