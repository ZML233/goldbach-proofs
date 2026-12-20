import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz34mTransversal : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (I S : Finset ℕ) (B : ℕ → Finset ℕ) (r : ℕ),
      (∀ i ∈ I, B i ∈ F) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) →
      let hit := fun X : Finset ℕ => ∀ E ∈ F, (E ∩ X).Nonempty
      ((hit S ∧ S.card ≤ I.card + r) ↔
        ∃ (f : ℕ → ℕ) (D : Finset ℕ), (∀ i ∈ I, f i ∈ B i) ∧
          D.card ≤ r ∧ Disjoint D (I.image f) ∧ S = I.image f ∪ D ∧ hit (I.image f ∪ D))) := by
  classical
  intro F I S B r hF hd hit
  constructor
  · rintro ⟨hs, hc⟩
    have hex : ∀ i ∈ I, ∃ x, x ∈ B i ∧ x ∈ S := by
      intro i hi
      obtain ⟨x,hx⟩ := hs (B i) (hF i hi)
      exact ⟨x, mem_inter.mp hx⟩
    choose! f hf hS using hex
    have hinj : Set.InjOn f (I : Set ℕ) := by
      intro i hi j hj he
      by_contra h
      exact disjoint_left.mp (hd i hi j hj h) (hf i hi) (he.symm ▸ hf j hj)
    have hsub : I.image f ⊆ S := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact hS i hi
    have heq := union_sdiff_of_subset hsub
    refine ⟨f,S \ I.image f,hf,?_,disjoint_sdiff_self_left,heq.symm,heq.symm ▸ hs⟩
    rw [card_sdiff_of_subset hsub,card_image_of_injOn hinj]
    omega
  · rintro ⟨f,D,_,hD,_,hS,h⟩
    rw [hS]
    exact ⟨h,(card_union_le _ _).trans (Nat.add_le_add card_image_le hD)⟩
