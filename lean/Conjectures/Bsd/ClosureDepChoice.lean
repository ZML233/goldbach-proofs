import Mathlib

theorem Conjectures.Bsd.ClosureDepChoice : (by classical exact ∀ {α : Type*} {β : α → Sort*} {p : (i : α) → β i → Prop} {l : Filter α} [∀ (i : α), Nonempty (β i)], (∀ᶠ (i : α) in l, ∃ x, p i x) → ∃ f : (i : α) → β i, ∀ᶠ (i : α) in l, p i (f i)) := by
  classical
  intro α β p l _ h
  let f : (i : α) → β i := fun i =>
    if h : ∃ x, p i x then Classical.choose h else Classical.choice (inferInstance : Nonempty (β i))
  have hf : ∀ i, (∃ x, p i x) → p i (f i) := by
    intro i hi
    dsimp only [f]
    rw [dif_pos hi]
    exact Classical.choose_spec hi
  refine ⟨f, h.mono ?_⟩
  intro i hi
  exact hf i hi
