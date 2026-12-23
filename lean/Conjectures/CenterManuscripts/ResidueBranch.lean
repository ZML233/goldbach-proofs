import Mathlib

theorem Conjectures.CenterManuscripts.ResidueBranch : (by
  classical
  exact ∀ (D : Type) [CommRing D] (A : Subring D) (P : Finset D) (c : D) (f : D → D → D), (∀ x, x ∈ A ↔ ∃ r ∈ P, ∃ u, x = r + c * u) → ((∃ x ∈ A, ∃ y ∈ A, f x y = 0) ↔ ∃ r ∈ P, ∃ s ∈ P, ∃ u v, f (r+c*u) (s+c*v) = 0)) := by
  classical
  intro D _ A P c f h
  constructor
  · rintro ⟨x, hx, y, hy, hf⟩
    rw [h] at hx hy
    obtain ⟨r, hr, u, rfl⟩ := hx
    obtain ⟨s, hs, v, rfl⟩ := hy
    exact ⟨r, hr, s, hs, u, v, hf⟩
  · rintro ⟨r, hr, s, hs, u, v, hf⟩
    refine ⟨r + c * u, (h _).mpr ⟨r, hr, u, rfl⟩, s + c * v, (h _).mpr ⟨s, hs, v, rfl⟩, hf⟩
