import Mathlib

theorem Conjectures.Goldbach.Hpz33mSacrifice : (by
  classical
  exact
    ∀ (A B P Q U : Finset ℕ) (p q : ℕ → ℕ) (k l b : ℕ),
      Disjoint A P → Disjoint B Q →
      (∀ t ∈ U, p t ∈ A ∪ P ∧ q t ∈ B ∪ Q ∧ p t + q t = t ∧
        ∀ x ∈ A ∪ P, ∀ y ∈ B ∪ Q, x + y = t → x = p t ∧ y = q t) →
      let S := fun X Y : Finset ℕ => ((A ∪ X) ×ˢ (B ∪ Y)).image (fun z => z.1 + z.2)
      ((∃ X ⊆ P, ∃ Y ⊆ Q, X.card ≤ k ∧ Y.card ≤ l ∧ (U \ S X Y).card ≤ b) ↔
        ∃ D ⊆ U, D.card ≤ b ∧ ((U \ D).image p ∩ P).card ≤ k ∧
          ((U \ D).image q ∩ Q).card ≤ l)) := by
  classical
  intro A B P Q U p q k l b hp hq hu S
  constructor
  · rintro ⟨X,hx,Y,hy,cx,cy,hb⟩
    let D := U \ S X Y
    have hs (t) (h : t ∈ U \ D) : p t ∈ A ∪ X ∧ q t ∈ B ∪ Y := by
      obtain ⟨ht,hd⟩ := Finset.mem_sdiff.mp h
      have hs : t ∈ S X Y := by
        by_contra hn
        exact hd (Finset.mem_sdiff.mpr ⟨ht,hn⟩)
      obtain ⟨⟨x,y⟩,hxy,e⟩ := Finset.mem_image.mp hs
      obtain ⟨a,c⟩ := Finset.mem_product.mp hxy
      have a' : x ∈ A ∪ X := a
      have c' : y ∈ B ∪ Y := c
      obtain ⟨e₁,e₂⟩ := (hu t ht).2.2.2 x (Finset.union_subset_union (Finset.Subset.refl _) hx a')
        y (Finset.union_subset_union (Finset.Subset.refl _) hy c') e
      exact ⟨e₁ ▸ a',e₂ ▸ c'⟩
    refine ⟨D,Finset.sdiff_subset,hb,?_,?_⟩
    · refine le_trans (Finset.card_le_card ?_) cx
      intro x h
      obtain ⟨hz,hP⟩ := Finset.mem_inter.mp h
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_union.mp (hs t ht).1).resolve_left fun ha => Finset.disjoint_left.mp hp ha hP
    · refine le_trans (Finset.card_le_card ?_) cy
      intro y h
      obtain ⟨hz,hQ⟩ := Finset.mem_inter.mp h
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_union.mp (hs t ht).2).resolve_left fun ha => Finset.disjoint_left.mp hq ha hQ
  · rintro ⟨D,_,hd,cx,cy⟩
    refine ⟨_,Finset.inter_subset_right,_,Finset.inter_subset_right,cx,cy,?_⟩
    refine le_trans (Finset.card_le_card ?_) hd
    intro t ht
    obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp ht
    by_contra hD
    have h' := Finset.mem_sdiff.mpr ⟨h,hD⟩
    obtain ⟨a,c,e,_⟩ := hu t h
    apply hn
    refine Finset.mem_image.mpr ⟨(p t,q t),Finset.mem_product.mpr ⟨?_,?_⟩,e⟩
    · exact Finset.mem_union.mpr ((Finset.mem_union.mp a).imp_right fun z =>
        Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem p h',z⟩)
    · exact Finset.mem_union.mpr ((Finset.mem_union.mp c).imp_right fun z =>
        Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem q h',z⟩)
