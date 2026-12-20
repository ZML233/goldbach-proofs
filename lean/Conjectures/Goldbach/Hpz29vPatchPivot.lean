import Mathlib
open Finset
set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.Hpz29vPatchPivot : (by
  classical
  exact
    ∀ (A B P Q M : Finset ℕ),
      let sums := fun U V : Finset ℕ => (U ×ˢ V).image (fun z => z.1 + z.2)
      Disjoint M (sums A B) →
      ∀ (t k : ℕ), t ∈ M →
      let can := fun U V S T E : Finset ℕ => fun d : ℕ =>
        ∃ X ⊆ S, ∃ Y ⊆ T, X.card + Y.card ≤ d ∧ E ⊆ sums (U ∪ X) (V ∪ Y)
      (can A B P Q M k ↔
        (∃ a ∈ A ∪ P, ∃ b ∈ B ∪ Q, a+b = t ∧
          let L := ({a} : Finset ℕ) \ A
          let R := ({b} : Finset ℕ) \ B
          let d := L.card + R.card
          d ≤ k ∧ can (A ∪ L) (B ∪ R) (P \ L) (Q \ R)
            (M \ sums (A ∪ L) (B ∪ R)) (k-d)))) := by
  classical
  intro A B P Q M sums _ t k ht can
  have mono {X Y X' Y' : Finset ℕ} (h : X ⊆ X') (g : Y ⊆ Y') :
      sums X Y ⊆ sums X' Y' := by
    intro z hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨h (mem_product.mp hp).1,g (mem_product.mp hp).2⟩,rfl⟩
  have restore (U L X : Finset ℕ) (h : L ⊆ X) : (U ∪ L) ∪ (X \ L) = U ∪ X := by
    rw [union_assoc]
    congr 1
    ext i
    simp only [mem_union,mem_sdiff]
    exact ⟨fun a => a.elim (fun b => h b) And.left,
      fun b => or_iff_not_imp_left.mpr fun c => ⟨b,c⟩⟩
  constructor
  · rintro ⟨X,hX,Y,hY,budget,cover⟩
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp (cover ht)
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    let L := ({a} : Finset ℕ) \ A
    let R := ({b} : Finset ℕ) \ B
    have left : L ⊆ X := by
      intro i hi
      obtain ⟨h,hn⟩ := mem_sdiff.mp hi
      rw [mem_singleton] at h
      subst i
      exact (mem_union.mp ha).resolve_left hn
    have right : R ⊆ Y := by
      intro i hi
      obtain ⟨h,hn⟩ := mem_sdiff.mp hi
      rw [mem_singleton] at h
      subst i
      exact (mem_union.mp hb).resolve_left hn
    have e := card_sdiff_add_card_eq_card left
    have f := card_sdiff_add_card_eq_card right
    refine ⟨a,union_subset_union (Subset.refl A) hX ha,b,union_subset_union (Subset.refl B) hY hb,
        he,?_,X \ L,sdiff_subset_sdiff hX (Subset.refl _),Y \ R,sdiff_subset_sdiff hY (Subset.refl _),?_,?_⟩
    · change L.card + R.card ≤ k
      omega
    · change (X \ L).card + (Y \ R).card ≤ k - (L.card + R.card)
      omega
    · rw [restore A L X left,restore B R Y right]
      exact sdiff_subset.trans cover
  · rintro ⟨a,ha,b,hb,_,hk,X,hX,Y,hY,hs,hcover⟩
    let L := ({a} : Finset ℕ) \ A
    let R := ({b} : Finset ℕ) \ B
    have included {c : ℕ} {U V : Finset ℕ} (hc : c ∈ U ∪ V) : ({c} : Finset ℕ) \ U ⊆ V := by
      intro i hi
      obtain ⟨h,hn⟩ := mem_sdiff.mp hi
      rw [mem_singleton] at h
      subst i
      exact (mem_union.mp hc).resolve_left hn
    refine ⟨L ∪ X,union_subset (included ha) (hX.trans sdiff_subset),
      R ∪ Y,union_subset (included hb) (hY.trans sdiff_subset),?_,?_⟩
    · change L.card + R.card ≤ k at hk
      change X.card + Y.card ≤ k - (L.card + R.card) at hs
      have := card_union_le L X
      have := card_union_le R Y
      omega
    · rw [← union_assoc,← union_assoc]
      intro z hz
      by_cases h : z ∈ sums (A ∪ L) (B ∪ R)
      · exact mono subset_union_left subset_union_left h
      exact hcover (mem_sdiff.mpr ⟨hz,h⟩)
