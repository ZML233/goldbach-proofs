import Mathlib

theorem Conjectures.CenterManuscripts.NormalisationLists : (by
  classical
  exact ∀ (C : Type) (ν : C → ℚ × ℚ) (E : Set C) (S Z : Set (ℚ × ℚ)), S.Finite → Eᶜ.Finite → S ⊆ Z → (∀ p, p ∉ E → ν p ∈ Z) → (∀ z ∈ Z, z ∉ S → ∃ p ∉ E, ν p = z) → Z.Finite ∧ Z = S ∪ ν '' Eᶜ) := by
  intro C ν E S Z hS hEc hSZ hν hcov
  have hEq : Z = S ∪ ν '' Eᶜ := by
    ext z
    constructor
    · intro hz
      by_cases hzs : z ∈ S
      · exact Or.inl hzs
      · rcases hcov z hz hzs with ⟨p, hp, rfl⟩
        exact Or.inr ⟨p, hp, rfl⟩
    · rintro (hzs | ⟨p, hp, rfl⟩)
      · exact hSZ hzs
      · exact hν p hp
  refine ⟨?_, hEq⟩
  rw [hEq]
  exact hS.union (hEc.image ν)
