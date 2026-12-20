import Mathlib

theorem Conjectures.Goldbach.Hpz33mPropagate : (by
  classical
  exact
    ∀ (A P R K J : Finset ℕ) (W : ℕ → Finset ℕ) (b : ℕ → ℕ) (t : ℕ),
      K ⊆ P →
      let S := fun X Y : Finset ℕ => ((A ∪ X) ×ˢ Y).image (fun z => z.1 + z.2)
      (∀ p ∈ K, ∃ j ∈ J, b j < (W j \ S (P.erase p) R).card) →
      t ∉ S K R →
      ∀ X ⊆ P, ∀ Y ⊆ R, ∀ Z : Finset ℕ, X.card ≤ K.card →
        (∀ j ∈ J, (W j \ S X Y).card ≤ b j) →
        t ∈ S X (Y ∪ Z) → ∃ z ∈ Z, ∃ x ∈ A ∪ K, x + z = t) := by
  classical
  intro A P R K J W b t _ S hk ht X hx Y hy Z hc hw hs
  have sub : K ⊆ X := by
    intro p hp
    by_contra hn
    obtain ⟨j,hj,hb⟩ := hk p hp
    have hle : S X Y ⊆ S (P.erase p) R := by
      intro z hz
      obtain ⟨⟨a,d⟩,had,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ha,hd⟩ := Finset.mem_product.mp had
      refine Finset.mem_image.mpr ⟨(a,d),Finset.mem_product.mpr ⟨?_,hy hd⟩,rfl⟩
      rcases Finset.mem_union.mp ha with ha|ha
      · exact Finset.mem_union.mpr (Or.inl ha)
      · have hne : a ≠ p := by intro e; exact hn (e ▸ ha)
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne,hx ha⟩))
    have hsub : W j \ S (P.erase p) R ⊆ W j \ S X Y := by
      intro z hz
      obtain ⟨a,c⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨a,fun h => c (hle h)⟩
    exact (not_lt_of_ge ((Finset.card_le_card hsub).trans (hw j hj))) hb
  have eq := Finset.eq_of_subset_of_card_le sub hc
  rw [← eq] at hs
  obtain ⟨⟨a,d⟩,had,had'⟩ := Finset.mem_image.mp hs
  obtain ⟨ha,hd⟩ := Finset.mem_product.mp had
  rcases Finset.mem_union.mp hd with h|h
  · exact (ht (Finset.mem_image.mpr ⟨(a,d),Finset.mem_product.mpr ⟨ha,hy h⟩,had'⟩)).elim
  · exact ⟨d,h,a,ha,had'⟩
