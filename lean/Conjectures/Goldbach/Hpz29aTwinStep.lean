import Mathlib

theorem Conjectures.Goldbach.Hpz29aTwinStep : (by
  classical
  exact
    ∀ (R : Finset ℕ) (u v : ℕ), u < v →
      let N := fun p => R.filter (fun q => p+q = u ∨ p+q = v)
      let z := fun X : Finset ℕ => (X.biUnion N).card
      ∀ (L : Finset ℕ) (p k : ℕ) (w : ℕ → ℕ), (∀ x ∈ L, x < p) →
        (∑ X ∈ (insert p L).powersetCard (k+1), w (z X)) =
        (∑ X ∈ L.powersetCard (k+1), w (z X)) +
        ∑ X ∈ L.powersetCard k, w (z X + (N p).card -
          (if ∃ x ∈ X, x+(v-u) = p ∧ (N x ∩ N p).Nonempty then 1 else 0))) := by
  classical
  intro R u v huv N z L p k w hLp
  have hpL : p ∉ L := fun h => lt_irrefl p (hLp p h)
  rw [Finset.powersetCard_succ_insert hpL, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun X hX => ?_
      have hXL : X ⊆ L := (Finset.mem_powersetCard.mp hX).1
      congr 1
      have hbi : (insert p X).biUnion N = N p ∪ X.biUnion N := Finset.biUnion_insert
      have hcard : z (insert p X) + (N p ∩ X.biUnion N).card = (N p).card + z X := by
        dsimp only [z]
        rw [hbi]
        exact Finset.card_union_add_card_inter (N p) (X.biUnion N)
      have hinter : (N p ∩ X.biUnion N).card =
          if ∃ x ∈ X, x + (v - u) = p ∧ (N x ∩ N p).Nonempty then 1 else 0 := by
        have hsub : N p ∩ X.biUnion N ⊆ {v - p} := by
          intro q hq
          rcases Finset.mem_inter.mp hq with ⟨hqp, hqX⟩
          rcases Finset.mem_biUnion.mp hqX with ⟨x, hxX, hqx⟩
          have hxp : x < p := hLp x (hXL hxX)
          have h1 := (Finset.mem_filter.mp hqp).2
          have h2 := (Finset.mem_filter.mp hqx).2
          simp only [Finset.mem_singleton]
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
        have hne_iff : (N p ∩ X.biUnion N).Nonempty ↔
            ∃ x ∈ X, x + (v - u) = p ∧ (N x ∩ N p).Nonempty := by
          constructor
          · rintro ⟨q, hq⟩
            rcases Finset.mem_inter.mp hq with ⟨hqp, hqX⟩
            rcases Finset.mem_biUnion.mp hqX with ⟨x, hxX, hqx⟩
            have hxp : x < p := hLp x (hXL hxX)
            have h1 := (Finset.mem_filter.mp hqp).2
            have h2 := (Finset.mem_filter.mp hqx).2
            refine ⟨x, hxX, ?_, ⟨q, Finset.mem_inter.mpr ⟨hqx, hqp⟩⟩⟩
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
          · rintro ⟨x, hxX, _, ⟨q, hq⟩⟩
            rcases Finset.mem_inter.mp hq with ⟨hqx, hqp⟩
            exact ⟨q, Finset.mem_inter.mpr ⟨hqp, Finset.mem_biUnion.mpr ⟨x, hxX, hqx⟩⟩⟩
        by_cases hcond : ∃ x ∈ X, x + (v - u) = p ∧ (N x ∩ N p).Nonempty
        · simp only [hcond, ↓reduceIte]
          have h1 : 1 ≤ (N p ∩ X.biUnion N).card := Finset.card_pos.mpr (hne_iff.mpr hcond)
          have h2 : (N p ∩ X.biUnion N).card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
          omega
        · simp only [hcond, ↓reduceIte]
          rw [Finset.card_eq_zero]
          by_contra hne
          exact hcond (hne_iff.mp (Finset.nonempty_iff_ne_empty.mpr hne))
      omega
    · intro X₁ hX₁ X₂ hX₂ heq
      have hp1 : p ∉ X₁ := fun h => hpL ((Finset.mem_powersetCard.mp hX₁).1 h)
      have hp2 : p ∉ X₂ := fun h => hpL ((Finset.mem_powersetCard.mp hX₂).1 h)
      have := congrArg (fun S => S.erase p) heq
      simpa [Finset.erase_insert hp1, Finset.erase_insert hp2] using this
  · rw [Finset.disjoint_left]
    intro X hX1 hX2
    rcases Finset.mem_image.mp hX2 with ⟨Y, _, rfl⟩
    exact hpL ((Finset.mem_powersetCard.mp hX1).1 (Finset.mem_insert_self p Y))
