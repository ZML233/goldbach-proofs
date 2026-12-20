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

private theorem extract_matching : (by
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


private theorem complete_cover (Q U V M : Finset ℕ) (f g : ℕ → ℕ)
    (hu : U ⊆ Q.image f) (hv : V ⊆ Q.image g)
    (hm : M ⊆ Q) (hf : M.image f ⊆ U) (hg : M.image g ⊆ V)
    (hif : Set.InjOn f (M : Set ℕ)) (hig : Set.InjOn g (M : Set ℕ)) :
    ∃ S ⊆ Q, M ⊆ S ∧ U ⊆ S.image f ∧ V ⊆ S.image g ∧
      S.card + M.card ≤ U.card + V.card := by
  obtain ⟨X,hx,hfx,_,cx⟩ := pickReps (show U \ M.image f ⊆ Q.image f from sdiff_subset.trans hu)
  obtain ⟨Y,hy,hgy,_,cy⟩ := pickReps (show V \ M.image g ⊆ Q.image g from sdiff_subset.trans hv)
  let S := M ∪ (X ∪ Y)
  have hms : M ⊆ S := subset_union_left
  have hxs : X ⊆ S := subset_union_left.trans subset_union_right
  have hys : Y ⊆ S := subset_union_right.trans subset_union_right
  refine ⟨S,union_subset hm (union_subset hx hy),hms,?_,?_,?_⟩
  · intro u h
    by_cases ht : u ∈ M.image f
    · exact image_mono f hms ht
    · exact image_mono f hxs (by rw [hfx]; exact mem_sdiff.mpr ⟨h,ht⟩)
  · intro v h
    by_cases ht : v ∈ M.image g
    · exact image_mono g hms ht
    · exact image_mono g hys (by rw [hgy]; exact mem_sdiff.mpr ⟨h,ht⟩)
  · have h₁ := card_sdiff_add_card_eq_card hf
    have h₂ := card_sdiff_add_card_eq_card hg
    rw [card_image_of_injOn hif] at h₁
    rw [card_image_of_injOn hig] at h₂
    have h₃ : S.card ≤ M.card + (X ∪ Y).card := card_union_le _ _
    have h₄ := card_union_le X Y
    omega

theorem Conjectures.Goldbach.Hpz36aReduce : (by
  classical
  exact
    ∀ (Q A B : Finset ℕ) (f g : ℕ → ℕ) (L R : ℕ → Finset ℕ) (k : ℕ),
      let low := fun (T I : Finset ℕ) (H : ℕ → Finset ℕ) =>
        T ⊆ I.biUnion H ∧ ∀ J ⊆ I, T ⊆ J.biUnion H → J = I
      ((∃ S ⊆ Q, S.card ≤ k ∧ A ⊆ (S.image f).biUnion L ∧ B ⊆ (S.image g).biUnion R) ↔
        (∃ U ⊆ Q.image f, ∃ V ⊆ Q.image g, low A U L ∧ low B V R ∧
          ∃ M ⊆ Q, M.image f ⊆ U ∧ M.image g ⊆ V ∧
            Set.InjOn f (↑M : Set ℕ) ∧ Set.InjOn g (↑M : Set ℕ) ∧
            U.card + V.card ≤ k + M.card))) := by
  classical
  intro Q A B f g L R k low
  have shrink (T I : Finset ℕ) (H : ℕ → Finset ℕ) (h : T ⊆ I.biUnion H) :
      ∃ J ⊆ I, low T J H := by
    let C := I.powerset.filter (fun J => T ⊆ J.biUnion H)
    have hc : C.Nonempty := ⟨I,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
    obtain ⟨J,hj,hm⟩ := exists_min_image C Finset.card hc
    have hji := mem_powerset.mp (mem_filter.mp hj).1
    refine ⟨J,hji,(mem_filter.mp hj).2,?_⟩
    intro W hw ht
    exact eq_of_subset_of_card_le hw (hm W (mem_filter.mpr
      ⟨mem_powerset.mpr (hw.trans hji),ht⟩))
  constructor
  · rintro ⟨S,hs,hk,ha,hb⟩
    obtain ⟨U,hu,hU⟩ := shrink A (S.image f) L ha
    obtain ⟨V,hv,hV⟩ := shrink B (S.image g) R hb
    obtain ⟨M,hm,hf,hg,hif,hig,hc⟩ := extract_matching S U V f g hu hv
    exact ⟨U,hu.trans (image_mono f hs),V,hv.trans (image_mono g hs),hU,hV,
      M,hm.trans hs,hf,hg,hif,hig,by omega⟩
  · rintro ⟨U,hu,V,hv,hU,hV,M,hm,hf,hg,hif,hig,hc⟩
    obtain ⟨S,hs,_,h₁,h₂,h₃⟩ := complete_cover Q U V M f g hu hv hm hf hg hif hig
    refine ⟨S,hs,by omega,?_,?_⟩
    · intro x hx
      obtain ⟨u,hm',h⟩ := mem_biUnion.mp (hU.1 hx)
      exact mem_biUnion.mpr ⟨u,h₁ hm',h⟩
    · intro x hx
      obtain ⟨v,hm',h⟩ := mem_biUnion.mp (hV.1 hx)
      exact mem_biUnion.mpr ⟨v,h₂ hm',h⟩
