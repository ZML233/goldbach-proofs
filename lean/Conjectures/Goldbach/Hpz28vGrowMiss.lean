import Mathlib

private theorem growSplit (L M : Finset ℕ) (hM : M ⊆ L) (k i : ℕ) (hi : i ≤ k) :
    ((L.powersetCard k).filter (fun X => (X ∩ M).card = i)).card =
      Nat.choose M.card i * Nat.choose (L.card - M.card) (k - i) := by
  classical
  let D := (M.powersetCard i) ×ˢ ((L \ M).powersetCard (k - i))
  let f (p : Finset ℕ × Finset ℕ) := p.1 ∪ p.2
  have hd (p : Finset ℕ × Finset ℕ) (hp : p ∈ D) :
      (f p ∩ M = p.1) ∧ (f p \ M = p.2) ∧
      p.1 ⊆ M ∧ p.1.card = i ∧ p.2 ⊆ L \ M ∧ p.2.card = k - i := by
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨h₁, hc₁⟩ := Finset.mem_powersetCard.mp hp₁
    obtain ⟨h₂, hc₂⟩ := Finset.mem_powersetCard.mp hp₂
    refine ⟨?_, ?_, h₁, hc₁, h₂, hc₂⟩
    · ext a
      simp only [f, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hm⟩
        · exact h
        · exact ((Finset.mem_sdiff.mp (h₂ h)).2 hm).elim
      · exact fun h => ⟨Or.inl h, h₁ h⟩
    · ext a
      simp only [f, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hm⟩
        · exact (hm (h₁ h)).elim
        · exact h
      · exact fun h => ⟨Or.inr h, (Finset.mem_sdiff.mp (h₂ h)).2⟩
  have hI : Set.InjOn f (D : Set (Finset ℕ × Finset ℕ)) := by
    intro p hp q hq h
    obtain ⟨hp₁, hp₂, _⟩ := hd p hp
    obtain ⟨hq₁, hq₂, _⟩ := hd q hq
    exact Prod.ext (hp₁.symm.trans (h ▸ hq₁)) (hp₂.symm.trans (h ▸ hq₂))
  have he : D.image f = (L.powersetCard k).filter (fun X => (X ∩ M).card = i) := by
    ext X
    constructor
    · intro hX
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨he₁, _, hs₁, hc₁, hs₂, hc₂⟩ := hd p hp
      have hdis : Disjoint p.1 p.2 := Finset.disjoint_left.mpr
        fun a h₁ h₂ => (Finset.mem_sdiff.mp (hs₂ h₂)).2 (hs₁ h₁)
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset (hs₁.trans hM)
          (hs₂.trans Finset.sdiff_subset), ?_⟩, he₁ ▸ hc₁⟩
      change (p.1 ∪ p.2).card = k
      rw [Finset.card_union_of_disjoint hdis, hc₁, hc₂]
      omega
    · intro hX
      obtain ⟨hXp, hc⟩ := Finset.mem_filter.mp hX
      obtain ⟨hs, hck⟩ := Finset.mem_powersetCard.mp hXp
      have hrest : (X \ M).card = k - i := by
        have hsum := Finset.card_sdiff_add_card_inter X M
        omega
      refine Finset.mem_image.mpr ⟨(X ∩ M, X \ M), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc⟩,
            Finset.mem_powersetCard.mpr
              ⟨fun a ha => Finset.mem_sdiff.mpr
                ⟨hs (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩, hrest⟩⟩
      · ext a
        simp only [f, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
  rw [← he, Finset.card_image_of_injOn hI]
  simp [D, Finset.card_powersetCard, Finset.card_sdiff_of_subset hM]


theorem Conjectures.Goldbach.Hpz28vGrowMiss : (by
  classical
  exact
    ∀ (A B P Q : Finset ℕ) (t k l : ℕ),
      let miss := fun X Y : Finset ℕ => ∀ x ∈ X, ∀ y ∈ Y, x+y ≠ t
      miss A B →
      let L := P.filter (fun p => ∀ b ∈ B, p+b ≠ t)
      let R := Q.filter (fun q => ∀ a ∈ A, a+q ≠ t)
      let M := L.filter (fun p => ∃ q ∈ R, p+q = t)
      (((P.powersetCard k) ×ˢ (Q.powersetCard l)).filter
        (fun z => miss (A ∪ z.1) (B ∪ z.2))).card =
        ∑ i ∈ Finset.range (k+1), Nat.choose M.card i *
          Nat.choose (L.card - M.card) (k-i) * Nat.choose (R.card - i) l) := by
  classical
  intro A B P Q t k l miss hm L R M
  let S := ((P.powersetCard k) ×ˢ (Q.powersetCard l)).filter
    (fun z => miss (A ∪ z.1) (B ∪ z.2))
  let bad (X : Finset ℕ) := (X ∩ M).image (fun p => t - p)
  let allowed (X : Finset ℕ) := R \ bad X
  have hML : M ⊆ L := Finset.filter_subset _ _
  have hLP : L ⊆ P := Finset.filter_subset _ _
  have hRQ : R ⊆ Q := Finset.filter_subset _ _
  have hmk (p : ℕ) (hp : p ∈ M) : p ≤ t ∧ t-p ∈ R := by
    obtain ⟨_, ⟨q, hq, he⟩⟩ := Finset.mem_filter.mp hp
    exact ⟨by omega, by rwa [show t-p = q by omega]⟩
  have hbad (X : Finset ℕ) : bad X ⊆ R := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (hmk p (Finset.mem_inter.mp hp).2).2
  have hbadc (X : Finset ℕ) : (bad X).card = (X ∩ M).card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    have hpt := (hmk p (Finset.mem_inter.mp hp).2).1
    have hqt := (hmk q (Finset.mem_inter.mp hq).2).1
    change t-p = t-q at he
    omega
  have hallow (X : Finset ℕ) : (allowed X).card = R.card - (X ∩ M).card := by
    rw [show allowed X = R \ bad X from rfl, Finset.card_sdiff_of_subset (hbad X), hbadc]
  have hmiss (X Y : Finset ℕ) (hXP : X ⊆ P) (hYQ : Y ⊆ Q) :
      miss (A ∪ X) (B ∪ Y) ↔ X ⊆ L ∧ Y ⊆ allowed X := by
    constructor
    · intro hg
      refine ⟨?_, ?_⟩
      · intro p hp
        exact Finset.mem_filter.mpr ⟨hXP hp, fun b hb =>
          hg p (Finset.mem_union_right _ hp) b (Finset.mem_union_left _ hb)⟩
      · intro q hq
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hYQ hq, ?_⟩, ?_⟩
        · exact fun a ha => hg a (Finset.mem_union_left _ ha) q (Finset.mem_union_right _ hq)
        · intro hq'
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq'
          have hp' := Finset.mem_inter.mp hp
          exact hg p (Finset.mem_union_right _ hp'.1) (t-p) (Finset.mem_union_right _ hq)
            (by have := (hmk p hp'.2).1; omega)
    · rintro ⟨hXL, hYR⟩ p hp q hq he
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_union.mp hq with hq | hq
        · exact hm p hp q hq he
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hYR hq)).1).2 p hp he
      · rcases Finset.mem_union.mp hq with hq | hq
        · exact (Finset.mem_filter.mp (hXL hp)).2 q hq he
        · obtain ⟨hqR, hn⟩ := Finset.mem_sdiff.mp (hYR hq)
          have hpM : p ∈ M := Finset.mem_filter.mpr ⟨hXL hp, q, hqR, he⟩
          exact hn (Finset.mem_image.mpr ⟨p, Finset.mem_inter.mpr ⟨hp, hpM⟩, by omega⟩)
  let LP := L.powersetCard k
  have hmap : (S : Set (Finset ℕ × Finset ℕ)).MapsTo Prod.fst (LP : Set (Finset ℕ)) := by
    intro z hz
    obtain ⟨hp, hf⟩ := Finset.mem_filter.mp hz
    obtain ⟨hX, hY⟩ := Finset.mem_product.mp hp
    obtain ⟨hXP, hXc⟩ := Finset.mem_powersetCard.mp hX
    exact Finset.mem_powersetCard.mpr
      ⟨((hmiss z.1 z.2 hXP (Finset.mem_powersetCard.mp hY).1).mp hf).1, hXc⟩
  have hfibre (X : Finset ℕ) (hX : X ∈ LP) :
      (S.filter (fun z => z.1 = X)).card = Nat.choose (R.card - (X ∩ M).card) l := by
    obtain ⟨hXL, hXc⟩ := Finset.mem_powersetCard.mp hX
    have hXP := hXL.trans hLP
    have he : S.filter (fun z => z.1 = X) = {X} ×ˢ ((allowed X).powersetCard l) := by
      ext z
      obtain ⟨x, y⟩ := z
      constructor
      · intro hz
        obtain ⟨he, hx⟩ := Finset.mem_filter.mp hz
        change x = X at hx
        subst x
        obtain ⟨hp, hgood⟩ := Finset.mem_filter.mp he
        obtain ⟨_, hY⟩ := Finset.mem_product.mp hp
        obtain ⟨hYQ, hYc⟩ := Finset.mem_powersetCard.mp hY
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
          Finset.mem_powersetCard.mpr ⟨((hmiss X y hXP hYQ).mp hgood).2, hYc⟩⟩
      · intro hz
        obtain ⟨hx, hY⟩ := Finset.mem_product.mp hz
        have hx' : x = X := Finset.mem_singleton.mp hx
        subst x
        obtain ⟨hYS, hYc⟩ := Finset.mem_powersetCard.mp hY
        have hYQ : y ⊆ Q := hYS.trans (Finset.sdiff_subset.trans hRQ)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hXP, hXc⟩,
            Finset.mem_powersetCard.mpr ⟨hYQ, hYc⟩⟩, (hmiss X y hXP hYQ).mpr ⟨hXL, hYS⟩⟩, rfl⟩
    rw [he, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_powersetCard, hallow]
  have hidx (X : Finset ℕ) (hX : X ∈ LP) : (X ∩ M).card ∈ Finset.range (k + 1) := by
    have he := (Finset.mem_powersetCard.mp hX).2
    have hle : (X ∩ M).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
    exact Finset.mem_range.mpr (by omega)
  change S.card = _
  calc
    S.card = ∑ X ∈ LP, (S.filter (fun z => z.1 = X)).card := Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ X ∈ LP, Nat.choose (R.card - (X ∩ M).card) l := Finset.sum_congr rfl hfibre
    _ = ∑ i ∈ Finset.range (k+1), ∑ X ∈ LP.filter (fun X => (X ∩ M).card = i),
        Nat.choose (R.card - i) l := (Finset.sum_fiberwise_of_maps_to' hidx (fun i : ℕ => Nat.choose (R.card - i) l)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      change (∑ _X ∈ (L.powersetCard k).filter (fun X => (X ∩ M).card = i),
        Nat.choose (R.card - i) l) = _
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, growSplit L M hML k i hik]

