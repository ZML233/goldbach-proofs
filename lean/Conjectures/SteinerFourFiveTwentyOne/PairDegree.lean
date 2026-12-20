import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.PairDegree : (∀ blocks : Finset (Finset (Fin 21)),
    (∀ B ∈ blocks, B.card = 5) →
    (∀ T : Finset (Fin 21), T.card = 4 → ∃! B : Finset (Fin 21), B ∈ blocks ∧ T ⊆ B) →
    ∀ x y : Fin 21, x ≠ y → (blocks.filter (fun B => x ∈ B ∧ y ∈ B)).card = 57) := by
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
  intro x y hxy
  have hc : ({x, y} : Finset (Fin 21)).card = 2 := Finset.card_pair hxy
  have h := deg {x, y} (by omega)
  have e0 : blocks.filter (fun B => ({x, y} : Finset (Fin 21)) ⊆ B)
      = blocks.filter (fun B => x ∈ B ∧ y ∈ B) := by
    apply Finset.filter_congr
    intro B _
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [e0, hc] at h
  have e1 : Nat.choose (5 - 2) (4 - 2) = 3 := by decide
  have e2 : Nat.choose (21 - 2) (4 - 2) = 171 := by decide
  rw [e1, e2] at h
  omega
