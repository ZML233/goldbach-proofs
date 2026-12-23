import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomApproxCutImLe : (by classical exact ∀ {R : Type*} [Ring R] {f g : R}, Set.range (fun z => f * z) ⊆ Set.range (fun z => g * z) ↔ f ∈ Set.range (fun z => g * z)) := by
  intro R _ f g
  constructor
  · intro h
    exact h ⟨1, mul_one f⟩
  · rintro ⟨w, hgw⟩ _ ⟨z, rfl⟩
    refine ⟨w * z, ?_⟩
    dsimp at hgw ⊢
    rw [← mul_assoc, hgw]
