import Mathlib

theorem Conjectures.CenterManuscripts.FiniteBoxFilter : (by
  classical
  exact ∀ (B : Finset ℚ) (f : ℚ → ℚ → ℚ), (∀ x y, f x y = 0 → x ∈ B ∧ y ∈ B) → (↑((B ×ˢ B).filter (fun p => f p.1 p.2 = 0)) : Set (ℚ × ℚ)) = {p | f p.1 p.2 = 0}) := by
  classical
  intro B f h
  ext p
  constructor
  · intro hp
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hp
    exact hp.2
  · intro hp
    have hx := h p.1 p.2 hp
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product]
    exact ⟨⟨hx.1, hx.2⟩, hp⟩
