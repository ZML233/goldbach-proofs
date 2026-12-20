import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz36mSmall : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (X Y : Finset ℕ) (m : ℕ), X ∈ F →
      let v := fun C : Finset (Finset ℕ) =>
        ((X.filter (fun q => ∀ Z ∈ C, q ∈ Z)) ∪ Y).card
      v F < m → ∃ C : Finset (Finset ℕ), C ⊆ F ∧ X ∈ C ∧
        C.card ≤ max 1 ((X ∪ Y).card + 2 - m) ∧ v C < m) := by
  classical
  intro F X Y m hx v hv
  let T := X ∪ Y
  let R := fun C : Finset (Finset ℕ) => (X.filter fun q => ∀ Z ∈ C, q ∈ Z) ∪ Y
  have hsub (C) : R C ⊆ T := union_subset_union (filter_subset _ _) Subset.rfl
  change (R F).card < m at hv
  change ∃ C : Finset (Finset ℕ), C ⊆ F ∧ X ∈ C ∧
    C.card ≤ max 1 (T.card + 2 - m) ∧ (R C).card < m
  let n := T.card + 1 - m
  have hn : n ≤ (T \ R F).card := by
    rw [card_sdiff_of_subset (hsub F)]
    unfold n
    omega
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq hn
  have hex : ∀ q ∈ W, ∃ Z ∈ F, q ∉ Z := by
    intro q hq
    obtain ⟨ht,hnr⟩ := mem_sdiff.mp (hw hq)
    have hy : q ∉ Y := fun h => hnr (mem_union_right _ h)
    have hqX := (mem_union.mp ht).resolve_right hy
    by_contra! h
    exact hnr (mem_union_left _ (mem_filter.mpr ⟨hqX,h⟩))
  choose! Z hz hq using hex
  let C := insert X (W.image Z)
  have hCF : C ⊆ F := by
    apply insert_subset hx
    intro x hm
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hm
    exact hz q hq'
  refine ⟨C,hCF,mem_insert_self _ _,?_,?_⟩
  · have hb : C.card ≤ W.card + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    unfold n at hc
    omega
  · have he : W ⊆ T \ R C := by
      intro q hqw
      obtain ⟨ht,hnr⟩ := mem_sdiff.mp (hw hqw)
      refine mem_sdiff.mpr ⟨ht,?_⟩
      intro hr
      rcases mem_union.mp hr with hm | hy
      · exact hq q hqw ((mem_filter.mp hm).2 (Z q) (mem_insert_of_mem (mem_image_of_mem Z hqw)))
      · exact hnr (mem_union_right _ hy)
    have ha := card_le_card he
    have hb := card_sdiff_add_card_eq_card (hsub C)
    unfold n at hc
    omega
