import Mathlib

theorem Conjectures.Goldbach.Hpz53aExtend : (by
  classical
  exact
    ∀ (C G B : Finset ℕ) (k b : ℕ),
      G ⊆ C → B ⊆ C → B.card ≤ k →
      let e := (B \ G).card
      ((C.powersetCard k).filter (fun S => B ⊆ S ∧ (S \ G).card ≤ b)).card =
        if b < e then 0 else
          ∑ j ∈ Finset.range (min (k-B.card) (b-e) + 1),
            ((C \ G) \ B).card.choose j * (G \ B).card.choose (k-B.card-j)) := by
  classical
  intro C G B k b hGC hBC hBk e
  by_cases hbe : b < e
  · simp only [hbe, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ hS
    have hle : e ≤ (S \ G).card := Finset.card_le_card (Finset.sdiff_subset_sdiff hS.1 le_rfl)
    omega
  · simp [hbe]
    have heb : e ≤ b := le_of_not_gt hbe
    let Bad := (C \ G) \ B
    let Good := G \ B
    let m := k - B.card
    let r := min m (b - e)
    let lhs := (C.powersetCard k).filter (fun S => B ⊆ S ∧ (S \ G).card ≤ b)
    let rhs := (Finset.range (r + 1)).biUnion (fun j =>
      (Bad.powersetCard j) ×ˢ (Good.powersetCard (m - j)))
    have hBG_disj : Disjoint Bad Good := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Bad, Good, Finset.mem_sdiff] at hx1 hx2
      exact hx1.1.2 hx2.1
    have hBG_union : Bad ∪ Good = C \ B := by
      ext x
      simp only [Bad, Good, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨hxC, _⟩, hxB⟩ | ⟨hxG, hxB⟩)
        · exact ⟨hxC, hxB⟩
        · exact ⟨hGC hxG, hxB⟩
      · rintro ⟨hxC, hxB⟩
        by_cases hxG : x ∈ G
        · right; exact ⟨hxG, hxB⟩
        · left; exact ⟨⟨hxC, hxG⟩, hxB⟩
    have hcard_eq : lhs.card = rhs.card := by
      refine Finset.card_bij (fun S _ => (S ∩ Bad, S ∩ Good)) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        rcases hS with ⟨⟨hSC, hSk⟩, hBS, hSGb⟩
        have hSBad_sub : S ∩ Bad ⊆ Bad := Finset.inter_subset_right
        have hSGood_sub : S ∩ Good ⊆ Good := Finset.inter_subset_right
        have hdisj_inter : Disjoint (S ∩ Bad) (S ∩ Good) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hBG_disj
        have hS_split : S = B ∪ (S ∩ Bad ∪ S ∩ Good) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Bad, Good, Finset.mem_sdiff]
          constructor
          · intro hxS
            by_cases hxB : x ∈ B
            · left; exact hxB
            · right
              have hxC := hSC hxS
              by_cases hxG : x ∈ G
              · right; exact ⟨hxS, hxG, hxB⟩
              · left; exact ⟨hxS, ⟨hxC, hxG⟩, hxB⟩
          · rintro (hxB | (⟨hxS, _⟩ | ⟨hxS, _⟩))
            · exact hBS hxB
            · exact hxS
            · exact hxS
        have hdisj_B : Disjoint B (S ∩ Bad ∪ S ∩ Good) := by
          rw [Finset.disjoint_left]
          intro x hxB hxU
          rcases Finset.mem_union.mp hxU with h | h
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hxB
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hxB
        have hm_eq : (S ∩ Bad).card + (S ∩ Good).card = m := by
          have h1 : S.card = B.card + ((S ∩ Bad).card + (S ∩ Good).card) := by
            conv_lhs => rw [hS_split]
            rw [Finset.card_union_of_disjoint hdisj_B, Finset.card_union_of_disjoint hdisj_inter]
          omega
        have hSG_eq : S \ G = (B \ G) ∪ (S ∩ Bad) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Bad]
          constructor
          · rintro ⟨hxS, hxG⟩
            by_cases hxB : x ∈ B
            · left; exact ⟨hxB, hxG⟩
            · right; exact ⟨hxS, ⟨hSC hxS, hxG⟩, hxB⟩
          · rintro (⟨hxB, hxG⟩ | ⟨hxS, ⟨_, hxG⟩, _⟩)
            · exact ⟨hBS hxB, hxG⟩
            · exact ⟨hxS, hxG⟩
        have hdisj_BG : Disjoint (B \ G) (S ∩ Bad) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_sdiff.mp hx1).1
        have he_add : e + (S ∩ Bad).card ≤ b := by
          have h2 : (S \ G).card = e + (S ∩ Bad).card := by
            rw [hSG_eq, Finset.card_union_of_disjoint hdisj_BG]
          omega
        have hj_le : (S ∩ Bad).card ≤ r := by omega
        rw [Finset.mem_biUnion]
        refine ⟨(S ∩ Bad).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), ?_⟩
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨hSBad_sub, rfl⟩, ⟨hSGood_sub, ?_⟩⟩
        dsimp only
        omega
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_filter] at hS₁ hS₂
        have hBS₁ := hS₁.2.1
        have hBS₂ := hS₂.2.1
        have hSC₁ := (Finset.mem_powersetCard.mp hS₁.1).1
        have hSC₂ := (Finset.mem_powersetCard.mp hS₂.1).1
        have h1 : S₁ ∩ Bad = S₂ ∩ Bad := (Prod.ext_iff.mp heq).1
        have h2 : S₁ ∩ Good = S₂ ∩ Good := (Prod.ext_iff.mp heq).2
        have hsplit : ∀ S, B ⊆ S → S ⊆ C → S = B ∪ (S ∩ Bad ∪ S ∩ Good) := by
          intro S hBS hSC
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Bad, Good, Finset.mem_sdiff]
          constructor
          · intro hxS
            by_cases hxB : x ∈ B
            · left; exact hxB
            · right
              by_cases hxG : x ∈ G
              · right; exact ⟨hxS, hxG, hxB⟩
              · left; exact ⟨hxS, ⟨hSC hxS, hxG⟩, hxB⟩
          · rintro (hxB | (⟨hxS, _⟩ | ⟨hxS, _⟩))
            · exact hBS hxB
            · exact hxS
            · exact hxS
        rw [hsplit S₁ hBS₁ hSC₁, hsplit S₂ hBS₂ hSC₂, h1, h2]
      · intro P hP
        rw [Finset.mem_biUnion] at hP
        obtain ⟨j, hj, hPprod⟩ := hP
        rw [Finset.mem_range] at hj
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hPprod
        rcases hPprod with ⟨⟨hP1Bad, hP1c⟩, ⟨hP2Good, hP2c⟩⟩
        let S := B ∪ (P.1 ∪ P.2)
        have hdisj_P : Disjoint P.1 P.2 := Disjoint.mono hP1Bad hP2Good hBG_disj
        have hdisj_BP : Disjoint B (P.1 ∪ P.2) := by
          rw [Finset.disjoint_left]
          intro x hxB hxU
          rcases Finset.mem_union.mp hxU with h | h
          · exact (Finset.mem_sdiff.mp (hP1Bad h)).2 hxB
          · exact (Finset.mem_sdiff.mp (hP2Good h)).2 hxB
        have hSC : S ⊆ C := by
          intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact hBC h
          · rcases Finset.mem_union.mp h with h | h
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hP1Bad h)).1).1
            · exact hGC (Finset.mem_sdiff.mp (hP2Good h)).1
        have hSk : S.card = k := by
          dsimp only [S]
          rw [Finset.card_union_of_disjoint hdisj_BP, Finset.card_union_of_disjoint hdisj_P, hP1c, hP2c]
          omega
        have hSG : S \ G = (B \ G) ∪ P.1 := by
          ext x
          simp only [S, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨(hxB | (hx1 | hx2)), hxG⟩
            · left; exact ⟨hxB, hxG⟩
            · right; exact hx1
            · exact absurd (Finset.mem_sdiff.mp (hP2Good hx2)).1 hxG
          · rintro (⟨hxB, hxG⟩ | hx1)
            · exact ⟨Or.inl hxB, hxG⟩
            · exact ⟨Or.inr (Or.inl hx1), (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hP1Bad hx1)).1).2⟩
        have hdisj_BG1 : Disjoint (B \ G) P.1 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (hP1Bad hx2)).2 (Finset.mem_sdiff.mp hx1).1
        have hSGb : (S \ G).card ≤ b := by
          rw [hSG, Finset.card_union_of_disjoint hdisj_BG1, hP1c]
          omega
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSC, hSk⟩,
          Finset.subset_union_left, hSGb⟩, ?_⟩
        ext x
        · simp only [Finset.mem_inter, S, Finset.mem_union]
          constructor
          · rintro ⟨(hxB | (hx1 | hx2)), hxBad⟩
            · exact absurd hxB (Finset.mem_sdiff.mp hxBad).2
            · exact hx1
            · exact absurd hxBad (Finset.disjoint_left.mp hBG_disj.symm (hP2Good hx2))
          · intro hx1; exact ⟨Or.inr (Or.inl hx1), hP1Bad hx1⟩
        · simp only [Finset.mem_inter, S, Finset.mem_union]
          constructor
          · rintro ⟨(hxB | (hx1 | hx2)), hxGood⟩
            · exact absurd hxB (Finset.mem_sdiff.mp hxGood).2
            · exact absurd hxGood (Finset.disjoint_left.mp hBG_disj (hP1Bad hx1))
            · exact hx2
          · intro hx2; exact ⟨Or.inr (Or.inr hx2), hP2Good hx2⟩
    rw [hcard_eq]
    have hdisj_rhs : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint
        (fun j => (Bad.powersetCard j) ×ˢ (Good.powersetCard (m - j))) := by
      intro j₁ _ j₂ _ hjne
      change Disjoint (Bad.powersetCard j₁ ×ˢ Good.powersetCard (m - j₁))
        (Bad.powersetCard j₂ ×ˢ Good.powersetCard (m - j₂))
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      rw [Finset.mem_product, Finset.mem_powersetCard] at hP1 hP2
      exact hjne (hP1.1.2.symm.trans hP2.1.2)
    rw [Finset.card_biUnion hdisj_rhs]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
