import Mathlib

theorem Conjectures.CenterManuscripts.FibreEscape : (by
  classical
  exact ∀ (Z A : Set (ℚ × ℚ)) (S : Set ℚ), (Z.Finite → Z ⊆ A) → (∀ p ∈ A, p.1 ∈ S) → {p ∈ Z | p.1 ∈ S}.Finite → ((∃ p ∈ Z, p.1 ∉ S) ↔ Z.Infinite)) := by
  classical
  intro Z A S h1 h2 h3
  constructor
  · rintro ⟨p, hpZ, hpS⟩
    intro hfin
    have hpA : p ∈ A := h1 hfin hpZ
    exact hpS (h2 p hpA)
  · intro hinf
    by_contra hno
    push_neg at hno
    have heq : {p ∈ Z | p.1 ∈ S} = Z := by
      ext p
      constructor
      · intro hp; exact hp.1
      · intro hp; exact ⟨hp, hno p hp⟩
    exact hinf (heq ▸ h3)
