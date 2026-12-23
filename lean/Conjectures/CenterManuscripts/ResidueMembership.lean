import Mathlib

theorem Conjectures.CenterManuscripts.ResidueMembership : (by
  classical
  exact ∀ (D F : Type) [CommRing D] [CommRing F] (π : D →+* F) (A : Subring D), (∀ z, π z = 0 → z ∈ A) → ∀ x, (x ∈ A ↔ π x ∈ A.map π)) := by
  intro D F _ _ π A hker x
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨a, ha, hax⟩
    have hsub : π (x - a) = 0 := by
      rw [map_sub, hax, sub_self]
    have hxma : x - a ∈ A := hker (x - a) hsub
    have hadd : (x - a) + a ∈ A := A.add_mem hxma ha
    simpa [sub_add_cancel] using hadd
