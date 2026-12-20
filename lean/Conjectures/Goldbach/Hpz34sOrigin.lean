import Mathlib


theorem Conjectures.Goldbach.Hpz34sOrigin : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (D : Finset ℕ) (k : ℕ),
      (∀ X ∈ F, k ≤ X.card ∧ (X.card = k → Disjoint X D) ∧
        ∀ x ∈ D, insert x X ∈ F) →
      let G := F.filter (fun X => X.card = k+1 ∧ (X ∩ D).Nonempty)
      G.card = (F.filter (fun X => X.card = k)).card * D.card +
        (G.filter (fun X => ∀ Y ∈ F, Y ⊆ X → Y = X)).card) := by
  classical
  intro F D k hF G
  let minimal (X : Finset ℕ) := ∀ Y ∈ F, Y ⊆ X → Y = X
  let K := F.filter (fun X => X.card = k)
  let N := G.filter (fun X => ¬ minimal X)
  let f (p : Finset ℕ × ℕ) := insert p.2 p.1
  have hDis (X : Finset ℕ) (hX : X ∈ K) : Disjoint X D := by
    obtain ⟨hX', hcard⟩ := Finset.mem_filter.mp hX
    exact (hF X hX').2.1 hcard
  have hRec (p : Finset ℕ × ℕ) (hp : p ∈ K ×ˢ D) :
      f p \ D = p.1 ∧ f p ∩ D = {p.2} := by
    obtain ⟨hpK, hpD⟩ := Finset.mem_product.mp hp
    have hd := Finset.disjoint_left.mp (hDis p.1 hpK)
    constructor
    · ext a
      simp only [f, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact (hn (h.symm ▸ hpD)).elim
        · exact h
      · exact fun h => ⟨Or.inr h,hd h⟩
    · ext a
      simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, ha⟩
        · exact h
        · exact (hd h ha).elim
      · exact fun h => ⟨Or.inl h,h.symm ▸ hpD⟩
  have hI : Set.InjOn f ((K ×ˢ D : Finset (Finset ℕ × ℕ)) : Set (Finset ℕ × ℕ)) := by
    intro p hp q hq he
    obtain ⟨hp₁,hp₂⟩ := hRec p hp
    obtain ⟨hq₁,hq₂⟩ := hRec q hq
    refine Prod.ext (hp₁.symm.trans ((congrArg (fun z => z \ D) he).trans hq₁)) ?_
    exact Finset.singleton_injective (hp₂.symm.trans ((congrArg (fun z => z ∩ D) he).trans hq₂))
  have hImage : (K ×ˢ D).image f = N := by
    ext X
    constructor
    · intro hX
      obtain ⟨⟨Y,d⟩, hp, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨hY, hd⟩ := Finset.mem_product.mp hp
      obtain ⟨hYF,hYc⟩ := Finset.mem_filter.mp hY
      have hnot : d ∉ Y := fun h => (Finset.disjoint_left.mp (hDis Y hY)) h hd
      have hcard : (insert d Y).card = k+1 := by
        rw [Finset.card_insert_of_notMem hnot, hYc]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(hF Y hYF).2.2 d hd, hcard, ⟨d, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hd⟩⟩⟩, ?_⟩
      intro hm
      have he := hm Y hYF (Finset.subset_insert _ _)
      exact hnot (he.symm ▸ Finset.mem_insert_self d Y)
    · intro hX
      obtain ⟨hG, hn⟩ := Finset.mem_filter.mp hX
      obtain ⟨hXF,hXc,hXD⟩ := Finset.mem_filter.mp hG
      have he : ∃ Y ∈ F, Y ⊆ X ∧ Y ≠ X := by
        by_contra! h
        exact hn h
      obtain ⟨Y,hYF,hYX,hne⟩ := he
      have hYlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYX,hne⟩)
      have hYle := (hF Y hYF).1
      have hYc : Y.card = k := by omega
      have hYK : Y ∈ K := Finset.mem_filter.mpr ⟨hYF,hYc⟩
      obtain ⟨d, hd⟩ := hXD
      obtain ⟨hdX,hdD⟩ := Finset.mem_inter.mp hd
      have hnot : d ∉ Y := fun h => (Finset.disjoint_left.mp (hDis Y hYK)) h hdD
      have hEq : insert d Y = X :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hdX hYX)
          (by rw [Finset.card_insert_of_notMem hnot, hYc, hXc])
      exact Finset.mem_image.mpr ⟨(Y,d), Finset.mem_product.mpr ⟨hYK,hdD⟩,hEq⟩
  have hcard : N.card = K.card * D.card := by
    rw [← hImage, Finset.card_image_of_injOn hI, Finset.card_product]
  have hs : (G.filter minimal).card + N.card = G.card :=
    Finset.card_filter_add_card_filter_not (s := G) minimal
  change G.card = K.card * D.card + (G.filter minimal).card
  omega

