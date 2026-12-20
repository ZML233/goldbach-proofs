import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.ThreePointMeets : (∀ blocks : Finset (Finset (Fin 21)),
    (∀ B ∈ blocks, B.card = 5) →
    (∀ T : Finset (Fin 21), T.card = 4 → ∃! B : Finset (Fin 21), B ∈ blocks ∧ T ⊆ B) →
    ∀ B ∈ blocks, (blocks.filter (fun C => (B ∩ C).card = 3)).card = 80) := by
  intro blocks hcard huniq
  classical
  have cnt : ∀ (S U : Finset (Fin 21)) (k : ℕ), S ⊆ U → S.card ≤ k →
      ((U.powersetCard k).filter (fun T => S ⊆ T)).card = (U.card - S.card).choose (k - S.card) := by
    intro S U k hSU hk
    rw [← Finset.card_sdiff_of_subset hSU, ← Finset.card_powersetCard]
    apply Finset.card_bij' (fun T _ => T \ S) (fun R _ => R ∪ S)
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hT.1.1 (le_refl S), ?_⟩
      rw [Finset.card_sdiff_of_subset hT.2, hT.1.2]
    · intro R hR
      rw [Finset.mem_powersetCard] at hR
      have hd : Disjoint R S := Finset.disjoint_of_subset_left hR.1 Finset.sdiff_disjoint
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hR.1.trans Finset.sdiff_subset) hSU, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hd, hR.2]
      omega
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      exact Finset.sdiff_union_of_subset hT.2
    · intro R hR
      rw [Finset.mem_powersetCard] at hR
      have hd : Disjoint R S := Finset.disjoint_of_subset_left hR.1 Finset.sdiff_disjoint
      exact Finset.union_sdiff_cancel_right hd
  have deg : ∀ S : Finset (Fin 21), S.card ≤ 4 →
      (blocks.filter (fun B => S ⊆ B)).card * (5 - S.card).choose (4 - S.card)
        = (21 - S.card).choose (4 - S.card) := by
    intro S hS
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := ((Finset.univ : Finset (Fin 21)).powersetCard 4).filter (fun T => S ⊆ T))
      (t := blocks.filter (fun B => S ⊆ B)) (fun T B => T ⊆ B)
    have hleft : ∀ T ∈ ((Finset.univ : Finset (Fin 21)).powersetCard 4).filter (fun T => S ⊆ T),
        (Finset.bipartiteAbove (fun T B => T ⊆ B) (blocks.filter (fun B => S ⊆ B)) T).card = 1 := by
      intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      obtain ⟨B, hB, hu⟩ := huniq T hT.1.2
      rw [Finset.card_eq_one]
      refine ⟨B, ?_⟩
      ext C
      rw [Finset.mem_bipartiteAbove, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hC
        exact hu C ⟨hC.1.1, hC.2⟩
      · intro hC
        rw [hC]
        exact ⟨⟨hB.1, hT.2.trans hB.2⟩, hB.2⟩
    have hright : ∀ B ∈ blocks.filter (fun B => S ⊆ B),
        (Finset.bipartiteBelow (fun T B => T ⊆ B)
          (((Finset.univ : Finset (Fin 21)).powersetCard 4).filter (fun T => S ⊆ T)) B).card
          = (5 - S.card).choose (4 - S.card) := by
      intro B hB
      rw [Finset.mem_filter] at hB
      have he : Finset.bipartiteBelow (fun T B => T ⊆ B)
          (((Finset.univ : Finset (Fin 21)).powersetCard 4).filter (fun T => S ⊆ T)) B
          = (B.powersetCard 4).filter (fun T => S ⊆ T) := by
        ext T
        rw [Finset.mem_bipartiteBelow, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_powersetCard, Finset.mem_powersetCard]
        constructor
        · intro h
          exact ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩
        · intro h
          exact ⟨⟨⟨Finset.subset_univ T, h.1.2⟩, h.2⟩, h.1.1⟩
      rw [he, cnt S B 4 hB.2 hS, hcard B hB.1]
    rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, mul_one, cnt S Finset.univ 4 (Finset.subset_univ S) hS,
      Finset.card_univ, Fintype.card_fin] at hdc
    exact hdc.symm
  intro B hB
  have hB5 := hcard B hB
  have inter : ∀ C ∈ blocks, C ≠ B → (B ∩ C).card ≤ 3 := by
    intro C hC hCB
    by_contra hcon
    have h4 : 4 ≤ (B ∩ C).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
    obtain ⟨E, _, hEu⟩ := huniq T hTcard
    have h1 : B = E := hEu B ⟨hB, hTsub.trans Finset.inter_subset_left⟩
    have h2 : C = E := hEu C ⟨hC, hTsub.trans Finset.inter_subset_right⟩
    exact hCB (h2.trans h1.symm)
  have hmaps : ∀ C ∈ blocks.filter (fun C => (B ∩ C).card = 3), B ∩ C ∈ B.powersetCard 3 := by
    intro C hC
    rw [Finset.mem_filter] at hC
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.inter_subset_left, hC.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ B.powersetCard 3,
      ((blocks.filter (fun C => (B ∩ C).card = 3)).filter (fun C => B ∩ C = S)).card = 8 := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have he : (blocks.filter (fun C => (B ∩ C).card = 3)).filter (fun C => B ∩ C = S)
        = (blocks.filter (fun C => S ⊆ C)).erase B := by
      ext C
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨?_, h.1.1, ?_⟩
        · intro hCB
          have h3 := h.1.2
          rw [hCB, Finset.inter_self] at h3
          omega
        · rw [← h.2]
          exact Finset.inter_subset_right
      · intro h
        have hle := inter C h.2.1 h.1
        have hsub : S ⊆ B ∩ C := Finset.subset_inter hS.1 h.2.2
        have heq : S = B ∩ C := Finset.eq_of_subset_of_card_le hsub (by omega)
        refine ⟨⟨h.2.1, ?_⟩, heq.symm⟩
        rw [← heq]
        exact hS.2
    have hmem : B ∈ blocks.filter (fun C => S ⊆ C) := by
      rw [Finset.mem_filter]
      exact ⟨hB, hS.1⟩
    have h9 := deg S (by omega)
    rw [hS.2] at h9
    have e1 : Nat.choose (5 - 3) (4 - 3) = 2 := by decide
    have e2 : Nat.choose (21 - 3) (4 - 3) = 18 := by decide
    rw [e1, e2] at h9
    rw [he, Finset.card_erase_of_mem hmem]
    omega
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, hB5, smul_eq_mul]
  decide
