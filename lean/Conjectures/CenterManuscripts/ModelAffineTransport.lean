import Mathlib

theorem Conjectures.CenterManuscripts.ModelAffineTransport : (by
  classical
  exact ∀ (C : Type) (A : Set C) (Y : Set (ℚ × ℚ)) (ψ : C → ℚ × ℚ), Set.BijOn ψ Aᶜ Y → ((Y.Nonempty ↔ Aᶜ.Nonempty) ∧ (Y.Infinite ↔ Aᶜ.Infinite))) := by
  intro C A Y ψ hbij
  constructor
  · constructor
    · rintro ⟨y, hy⟩
      rcases hbij.surjOn hy with ⟨c, hc, _⟩
      exact ⟨c, hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨ψ c, hbij.mapsTo hc⟩
  · constructor
    · intro hYinf hAfin
      exact hYinf (by rw [← hbij.image_eq]; exact hAfin.image ψ)
    · intro hAinf
      rw [← hbij.image_eq]
      exact hAinf.image hbij.injOn
