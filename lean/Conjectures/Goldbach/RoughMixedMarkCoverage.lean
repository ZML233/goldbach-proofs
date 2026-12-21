import Mathlib

theorem Conjectures.Goldbach.RoughMixedMarkCoverage : (by
  classical
  exact ∀ (A B : Finset ℕ) (t u : ℕ → ℝ) (m : ℝ),
    3 ≤ A.card → A.card + 2 * B.card = 7 →
    (∑ i ∈ A, t i) + (∑ b ∈ B, u b) = 1 →
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → t i + t j < 2*m) →
    (∀ b ∈ B, u b < 2*m) →
    let D := ((A.powersetCard 2).product B).filter
      (fun z => ∀ i ∈ z.1, 1 - 4*m < t i + u z.2)
    let F := (A.powersetCard 4).filter
      (fun Q => ∀ i ∈ Q, 1 - 4*m < ∑ h ∈ Q.erase i, t h)
    D.card = Nat.choose A.card 2 * B.card ∧ F.card = Nat.choose A.card 4) := by
  classical
  intro A B t u m hA hAB hsum hpair hu
  have h2 : ∀ S : Finset ℕ, S ⊆ A → S.card = 2 → ∑ i ∈ S, t i < 2*m := by
    intro S hS hc
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.sum_pair hxy]
    exact hpair x (hS (by simp)) y (hS (by simp)) hxy
  have h4 : ∀ S : Finset ℕ, S ⊆ A → S.card = 4 → ∑ i ∈ S, t i < 4*m := by
    intro S hS hc
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
    have h1 := h2 T (hT.trans hS) hTc
    have h3 := h2 (S \ T) (Finset.sdiff_subset.trans hS)
      (by rw [Finset.card_sdiff_of_subset hT]; omega)
    have := Finset.sum_sdiff (f := t) hT
    linarith
  have hb1 : ∀ T : Finset ℕ, T ⊆ B → T.card = 1 → ∑ b ∈ T, u b < 2*m := by
    intro T hT hc
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hc
    rw [Finset.sum_singleton]
    exact hu c (hT (by simp))
  have hb0 : ∀ T : Finset ℕ, T.card = 0 → ∑ b ∈ T, u b = 0 := by
    intro T hc
    rw [Finset.card_eq_zero.mp hc, Finset.sum_empty]
  intro D F
  have hD : D = (A.powersetCard 2).product B := by
    refine Finset.filter_true_of_mem ?_
    rintro ⟨P, b⟩ hz i hi
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_powersetCard] at hz
    obtain ⟨⟨hPA, hPc⟩, hb⟩ := hz
    have hiA : i ∈ A := hPA hi
    have e1 := Finset.add_sum_erase A t hiA
    have e2 := Finset.add_sum_erase B u hb
    have c1 : (A.erase i).card = A.card - 1 := Finset.card_erase_of_mem hiA
    have c2 : (B.erase b).card = B.card - 1 := Finset.card_erase_of_mem hb
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hb⟩
    have key : ∑ h ∈ A.erase i, t h + ∑ c ∈ B.erase b, u c < 4*m := by
      have hcases : B.card = 1 ∨ B.card = 2 := by omega
      rcases hcases with h | h
      · have := h4 _ (Finset.erase_subset i A) (by omega)
        have := hb0 (B.erase b) (by omega)
        linarith
      · have := h2 _ (Finset.erase_subset i A) (by omega)
        have := hb1 _ (Finset.erase_subset b B) (by omega)
        linarith
    show 1 - 4*m < t i + u b
    linarith
  have hF : F = A.powersetCard 4 := by
    refine Finset.filter_true_of_mem ?_
    intro Q hQ i hi
    rw [Finset.mem_powersetCard] at hQ
    obtain ⟨hQA, hQc⟩ := hQ
    have e1 := Finset.sum_sdiff (f := t) hQA
    have e2 := Finset.add_sum_erase Q t hi
    have hni : i ∉ A \ Q := by simp [hi]
    have e3 := Finset.sum_insert (f := t) hni
    have c3 : (insert i (A \ Q)).card = A.card - 4 + 1 := by
      rw [Finset.card_insert_of_notMem hni, Finset.card_sdiff_of_subset hQA, hQc]
    have hSA : insert i (A \ Q) ⊆ A := Finset.insert_subset (hQA hi) Finset.sdiff_subset
    have hle : 4 ≤ A.card := hQc ▸ Finset.card_le_card hQA
    have key : ∑ h ∈ insert i (A \ Q), t h + ∑ b ∈ B, u b < 4*m := by
      have hcases : (A.card = 5 ∧ B.card = 1) ∨ (A.card = 7 ∧ B.card = 0) := by omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := h2 _ hSA (by omega)
        have := hb1 B (Finset.Subset.refl B) hb
        linarith
      · have := h4 _ hSA (by omega)
        have := hb0 B hb
        linarith
    linarith
  rw [hD, hF]
  refine ⟨?_, ?_⟩
  · rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_powersetCard]
  · exact Finset.card_powersetCard 4 A
