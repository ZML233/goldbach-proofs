import Mathlib

theorem Conjectures.Goldbach.Hpz28vGrowLayer : (by
  classical
  exact
    ∀ (L M : Finset ℕ) (k : ℕ) (w : ℕ → ℕ), M ⊆ L →
      (∑ X ∈ L.powersetCard k, w (X ∩ M).card) =
      ∑ i ∈ Finset.range (k+1), Nat.choose M.card i * Nat.choose (L.card - M.card) (k-i) * w i) := by
  classical
  intro L M k w hML
  have hcardLM : (L \ M).card = L.card - M.card := Finset.card_sdiff_of_subset hML
  have hfibercard : ∀ i ∈ Finset.range (k+1),
      ((L.powersetCard k).filter (fun X => (X ∩ M).card = i)).card =
        Nat.choose M.card i * Nat.choose (L.card - M.card) (k-i) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcard : ((L.powersetCard k).filter (fun X => (X ∩ M).card = i)).card =
        (M.powersetCard i ×ˢ (L \ M).powersetCard (k-i)).card := by
      refine Finset.card_bij (fun X hX => (X ∩ M, X \ M)) ?_ ?_ ?_
      · intro X hX
        rw [Finset.mem_filter] at hX
        obtain ⟨hXL, hXinter⟩ := hX
        rw [Finset.mem_powersetCard] at hXL
        obtain ⟨hXLsub, hXk⟩ := hXL
        rw [Finset.mem_product]
        constructor
        · rw [Finset.mem_powersetCard]
          have hinter_sub : X ∩ M ⊆ M := fun x hx => (Finset.mem_inter.mp hx).2
          exact ⟨hinter_sub, hXinter⟩
        · rw [Finset.mem_powersetCard]
          constructor
          · intro x hx
            rw [Finset.mem_sdiff] at hx
            exact Finset.mem_sdiff.mpr ⟨hXLsub hx.1, hx.2⟩
          · change (X \ M).card = k - i
            have hdisj : Disjoint (X ∩ M) (X \ M) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
            have hsplit : (X ∩ M) ∪ (X \ M) = X := by
              ext x
              simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              tauto
            have hsum : i + (X \ M).card = k := by
              calc
                i + (X \ M).card = (X ∩ M).card + (X \ M).card := by rw [hXinter]
                _ = ((X ∩ M) ∪ (X \ M)).card :=
                    (Finset.card_union_of_disjoint hdisj).symm
                _ = X.card := by rw [hsplit]
                _ = k := hXk
            omega
      · intro X1 hX1 X2 hX2 heq
        have hsplit : ∀ X : Finset ℕ, (X ∩ M) ∪ (X \ M) = X := by
          intro X
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        have h1 := congrArg (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) heq
        simpa only [hsplit X1, hsplit X2] using h1
      · intro Y hY
        rw [Finset.mem_product] at hY
        obtain ⟨hYA, hYB⟩ := hY
        rw [Finset.mem_powersetCard] at hYA hYB
        obtain ⟨hYAM, hYAcard⟩ := hYA
        obtain ⟨hYBLM, hYBcard⟩ := hYB
        have hYBL : Y.2 ⊆ L := fun x hx => (Finset.mem_sdiff.mp (hYBLM hx)).1
        have hdisj : Disjoint Y.1 Y.2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (hYBLM hx2)).2 (hYAM hx1)
        have hinter : (Y.1 ∪ Y.2) ∩ M = Y.1 := by
          ext x
          rw [Finset.mem_inter, Finset.mem_union]
          constructor
          · intro hx
            rcases hx.1 with hx1 | hx2
            · exact hx1
            · exact absurd hx.2 (Finset.mem_sdiff.mp (hYBLM hx2)).2
          · intro hx1
            exact ⟨Or.inl hx1, hYAM hx1⟩
        have hdiff : (Y.1 ∪ Y.2) \ M = Y.2 := by
          ext x
          rw [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · intro hx
            rcases hx.1 with hx1 | hx2
            · exact absurd (hYAM hx1) hx.2
            · exact hx2
          · intro hx2
            exact ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hYBLM hx2)).2⟩
        refine ⟨Y.1 ∪ Y.2, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · constructor
            · intro x hx
              rw [Finset.mem_union] at hx
              rcases hx with hx1 | hx2
              · exact hML (hYAM hx1)
              · exact hYBL hx2
            · rw [Finset.card_union_of_disjoint hdisj, hYAcard, hYBcard]
              omega
          · rw [hinter, hYAcard]
        · apply Prod.ext
          · exact hinter
          · exact hdiff
    rw [hcard, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hcardLM]
  have hgroup := Finset.sum_fiberwise_of_maps_to
    (s := L.powersetCard k) (t := Finset.range (k+1))
    (g := fun X : Finset ℕ => (X ∩ M).card)
    (f := fun X : Finset ℕ => w ((X ∩ M).card))
    (fun X hX => by
      rw [Finset.mem_powersetCard] at hX
      rw [Finset.mem_range]
      have hle : (X ∩ M).card ≤ k :=
        le_trans (Finset.card_le_card (fun x hx => (Finset.mem_inter.mp hx).1)) (le_of_eq hX.2)
      omega)
  rw [← hgroup]
  apply Finset.sum_congr rfl
  intro i hi
  have hinner : (∑ X ∈ (L.powersetCard k).filter (fun X => (X ∩ M).card = i),
        w ((X ∩ M).card)) =
      ((L.powersetCard k).filter (fun X => (X ∩ M).card = i)).card * w i := by
    calc
      (∑ X ∈ (L.powersetCard k).filter (fun X => (X ∩ M).card = i),
          w ((X ∩ M).card))
          = ∑ X ∈ (L.powersetCard k).filter (fun X => (X ∩ M).card = i), w i := by
              apply Finset.sum_congr rfl
              intro X hX
              rw [Finset.mem_filter] at hX
              rw [hX.2]
      _ = ((L.powersetCard k).filter (fun X => (X ∩ M).card = i)).card * w i := by
              rw [Finset.sum_const]
              simp [nsmul_eq_mul, Nat.cast_id]
  rw [hinner, hfibercard i hi]

