import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card

open Finset

theorem Conjectures.Goldbach.Hpz37aAnchor : (by
  classical
  exact
    ∀ (Q U V W : Finset ℕ) (f g h : ℕ → ℕ) (k : ℕ),
      U ⊆ Q.image f → V ⊆ Q.image g → W ⊆ Q.image h →
      ((∃ S ⊆ Q, S.card ≤ k ∧ U ⊆ S.image f ∧ V ⊆ S.image g ∧ W ⊆ S.image h) ↔
       (∃ R ⊆ Q, R.image h = W ∧ R.card = W.card ∧
         ∃ M ⊆ Q \ R, M.image f ⊆ U \ R.image f ∧ M.image g ⊆ V \ R.image g ∧
           Set.InjOn f (↑M : Set ℕ) ∧ Set.InjOn g (↑M : Set ℕ) ∧
           R.card + (U \ R.image f).card + (V \ R.image g).card ≤ k + M.card))) := by
  classical
  intro Q U V W f g h k hu hv _
  have reps (P T : Finset ℕ) (u : ℕ → ℕ) (ht : T ⊆ P.image u) :
      ∃ B ⊆ P, B.image u = T ∧ Set.InjOn u (B : Set ℕ) ∧ B.card = T.card := by
    have hs : Set.SurjOn u (P : Set ℕ) (T : Set ℕ) := by
      intro x hx
      obtain ⟨y,hy,he⟩ := mem_image.mp (ht hx)
      exact ⟨y,hy,he⟩
    obtain ⟨B,hb,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
    exact ⟨B,hb,he,hi,(card_image_of_injOn hi).symm.trans (congrArg card he)⟩
  have rest (P R T : Finset ℕ) (u : ℕ → ℕ) (ht : T ⊆ P.image u) :
      T \ R.image u ⊆ (P \ R).image u := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,he⟩ := mem_image.mp (ht hx)
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun hr => hn (mem_image.mpr ⟨y,hr,he⟩)⟩,he⟩
  constructor
  · rintro ⟨S,hs,hk,hf,hg,hh⟩
    obtain ⟨R,hr,he,_,hc⟩ := reps S W h hh
    obtain ⟨B,hb,hbf,ib,cb⟩ := reps _ _ f (rest S R U f hf)
    obtain ⟨C,hc',hcg,ic,cc⟩ := reps _ _ g (rest S R V g hg)
    refine ⟨R,hr.trans hs,he,hc,B ∩ C,?_,?_,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp (hb (mem_inter.mp hx).1)
      exact mem_sdiff.mpr ⟨hs hx,hn⟩
    · exact (image_subset_image inter_subset_left).trans hbf.subset
    · exact (image_subset_image inter_subset_right).trans hcg.subset
    · exact ib.mono (show (↑(B ∩ C) : Set ℕ) ⊆ B from fun _ hx => (mem_inter.mp hx).1)
    · exact ic.mono (show (↑(B ∩ C) : Set ℕ) ⊆ C from fun _ hx => (mem_inter.mp hx).2)
    · have hbc := card_le_card (union_subset hb hc')
      have hsum := card_union_add_card_inter B C
      have hdiff := card_sdiff_add_card_eq_card hr
      omega
  · rintro ⟨R,hr,he,_,M,hm,hf,hg,ifm,igm,hk⟩
    obtain ⟨B,hb,hbf,_,cb⟩ := reps Q ((U \ R.image f) \ M.image f) f
      (sdiff_subset.trans (sdiff_subset.trans hu))
    obtain ⟨C,hc,hcg,_,cc⟩ := reps Q ((V \ R.image g) \ M.image g) g
      (sdiff_subset.trans (sdiff_subset.trans hv))
    let S := (R ∪ M) ∪ (B ∪ C)
    have hR : R ⊆ S := subset_union_left.trans subset_union_left
    have hM : M ⊆ S := subset_union_right.trans subset_union_left
    have finish (T P : Finset ℕ) (u : ℕ → ℕ) (hp : P ⊆ S)
        (eq : P.image u = (T \ R.image u) \ M.image u) : T ⊆ S.image u := by
      intro x hx
      by_cases h1 : x ∈ R.image u
      · exact image_subset_image hR h1
      by_cases h2 : x ∈ M.image u
      · exact image_subset_image hM h2
      have h3 : x ∈ P.image u := by
        rw [eq]
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,h1⟩,h2⟩
      exact image_subset_image hp h3
    refine ⟨S,union_subset (union_subset hr (hm.trans sdiff_subset)) (union_subset hb hc),?_,
      finish U B f (subset_union_left.trans subset_union_right) hbf,
      finish V C g (subset_union_right.trans subset_union_right) hcg,?_⟩
    · have h1 := card_sdiff_add_card_eq_card hf
      have h2 := card_sdiff_add_card_eq_card hg
      rw [card_image_of_injOn ifm] at h1
      rw [card_image_of_injOn igm] at h2
      have h3 := card_union_le R M
      have h4 := card_union_le B C
      have h5 := card_union_le (R ∪ M) (B ∪ C)
      dsimp only [S]
      omega
    · rw [← he]
      exact image_subset_image hR
