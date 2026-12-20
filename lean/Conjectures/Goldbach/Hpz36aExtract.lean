import Mathlib

open Finset

private lemma pickReps {S U : Finset ℕ} {f : ℕ → ℕ} (h : U ⊆ S.image f) :
    ∃ D ⊆ S, D.image f = U ∧ Set.InjOn f (D : Set ℕ) ∧ D.card = U.card := by
  have hh : ∀ u ∈ U, ∃ s ∈ S, f s = u := fun u hu => mem_image.mp (h hu)
  choose! r hr he using hh
  have hi : Set.InjOn r (U : Set ℕ) := by
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg f hab).trans (he b hb))
  refine ⟨U.image r,?_,?_,?_,card_image_of_injOn hi⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hr u hu
  · ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      rwa [he u hu]
    · intro hx
      exact mem_image.mpr ⟨r x,mem_image_of_mem r hx,he x hx⟩
  · intro a ha b hb hab
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    rw [he u hu,he v hv] at hab
    exact congrArg r hab

theorem Conjectures.Goldbach.Hpz36aExtract : (by
  classical
  exact
    ∀ (S U V : Finset ℕ) (f g : ℕ → ℕ),
      U ⊆ S.image f → V ⊆ S.image g →
      ∃ M ⊆ S, M.image f ⊆ U ∧ M.image g ⊆ V ∧
        Set.InjOn f (↑M : Set ℕ) ∧ Set.InjOn g (↑M : Set ℕ) ∧
        U.card + V.card ≤ S.card + M.card) := by
  intro S U V f g hu hv
  obtain ⟨X,hx,hfx,hix,cx⟩ := pickReps hu
  obtain ⟨Y,hy,hgy,hiy,cy⟩ := pickReps hv
  refine ⟨X ∩ Y, inter_subset_left.trans hx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hfx]
    exact image_mono f inter_subset_left
  · rw [← hgy]
    exact image_mono g inter_subset_right
  · exact hix.mono (fun _ ha => (mem_inter.mp ha).1)
  · exact hiy.mono (fun _ ha => (mem_inter.mp ha).2)
  · have hb := card_le_card (union_subset hx hy)
    have he := card_union_add_card_inter X Y
    omega
