import Mathlib

theorem Conjectures.CenterManuscripts.PeriodicCosetTest : (
by
  classical
  exact ∀ (G : Type) [AddCommGroup G] (m : ℕ) (R : Finset G) (τ : G → Prop) (B : Set G), (∀ x, ∃ r ∈ R, ∃ y, x = r + m • y) → (∀ x y, τ (x + m • y) ↔ τ x) → {x | τ x ∧ x ∉ B} = {x | (∃ r ∈ R, τ r ∧ ∃ y, x = r + m • y) ∧ x ∉ B}) := by
  classical
  intro G _ m R τ B hcover hper
  ext x
  constructor
  · rintro ⟨hτ, hB⟩
    obtain ⟨r, hr, y, hx⟩ := hcover x
    refine ⟨⟨r, hr, ?_, y, hx⟩, hB⟩
    rw [hx] at hτ
    exact (hper r y).mp hτ
  · rintro ⟨⟨r, hr, hτr, y, hx⟩, hB⟩
    refine ⟨?_, hB⟩
    rw [hx]
    exact (hper r y).mpr hτr
