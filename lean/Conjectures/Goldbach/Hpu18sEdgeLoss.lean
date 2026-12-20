import Mathlib

theorem Conjectures.Goldbach.Hpu18sEdgeLoss : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)),
      let ok := fun S : Finset ℕ => ∀ A ∈ F, ¬ A ⊆ S
      let L := fun j : ℕ => (X.powersetCard j).filter ok

      ∀ (E : Finset ℕ) (k : ℕ), E ⊆ X → E.card ≤ k →
        (L k).card = ((L k).filter (fun Y => ¬ E ⊆ Y)).card +
          (((X \ E).powersetCard (k-E.card)).filter
            (fun T => ∀ A ∈ F, ¬ (A \ E) ⊆ T)).card) := by
  classical
  intro X F
  let ok : Finset ℕ → Prop := fun S => ∀ A ∈ F, ¬ A ⊆ S
  let L : ℕ → Finset (Finset ℕ) := fun j => (X.powersetCard j).filter ok
  change ∀ (E : Finset ℕ) (k : ℕ), E ⊆ X → E.card ≤ k →
    (L k).card = ((L k).filter (fun Y => ¬ E ⊆ Y)).card +
      (((X \ E).powersetCard (k - E.card)).filter
        (fun T => ∀ A ∈ F, ¬ (A \ E) ⊆ T)).card
  intro E k hEX hEk
  let M : Finset (Finset ℕ) := ((X \ E).powersetCard (k - E.card)).filter
    (fun T => ∀ A ∈ F, ¬ (A \ E) ⊆ T)
  let B : Finset (Finset ℕ) := (L k).filter (fun Y => E ⊆ Y)
  change (L k).card = ((L k).filter (fun Y => ¬ E ⊆ Y)).card + M.card
  have hBcard : B.card = M.card := by
    refine Finset.card_bij (fun Y hY => Y \ E) ?_ ?_ ?_
    · intro Y hY
      dsimp only [B] at hY
      rw [Finset.mem_filter] at hY
      obtain ⟨hYL, hEY⟩ := hY
      dsimp only [L] at hYL
      rw [Finset.mem_filter] at hYL
      obtain ⟨hYpow, hYok⟩ := hYL
      rw [Finset.mem_powersetCard] at hYpow
      obtain ⟨hYX, hYcard⟩ := hYpow
      dsimp only [M]
      rw [Finset.mem_filter]
      rw [Finset.mem_powersetCard]
      constructor
      · constructor
        · intro x hx
          rw [Finset.mem_sdiff] at hx
          rw [Finset.mem_sdiff]
          exact ⟨hYX hx.1, hx.2⟩
        · rw [Finset.card_sdiff_of_subset hEY, hYcard]
      · intro A hAF hsub
        apply hYok A hAF
        intro x hxA
        by_cases hxE : x ∈ E
        · exact hEY hxE
        · exact (Finset.mem_sdiff.mp (hsub (Finset.mem_sdiff.mpr ⟨hxA, hxE⟩))).1
    · intro Y1 hY1 Y2 hY2 heq
      dsimp only [B] at hY1 hY2
      rw [Finset.mem_filter] at hY1 hY2
      obtain ⟨_, hEY1⟩ := hY1
      obtain ⟨_, hEY2⟩ := hY2
      calc
        Y1 = (Y1 \ E) ∪ E := (Finset.sdiff_union_of_subset hEY1).symm
        _ = (Y2 \ E) ∪ E := by rw [heq]
        _ = Y2 := Finset.sdiff_union_of_subset hEY2
    · intro T hT
      dsimp only [M] at hT
      rw [Finset.mem_filter] at hT
      obtain ⟨hTpow, hTok⟩ := hT
      rw [Finset.mem_powersetCard] at hTpow
      obtain ⟨hTXE, hTcard⟩ := hTpow
      have hTX : T ⊆ X := fun x hx => (Finset.mem_sdiff.mp (hTXE hx)).1
      have hET_disj : Disjoint E T := by
        rw [Finset.disjoint_left]
        intro x hxE hxT
        exact (Finset.mem_sdiff.mp (hTXE hxT)).2 hxE
      have hYX : E ∪ T ⊆ X := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxE | hxT
        · exact hEX hxE
        · exact hTX hxT
      have hcardY : (E ∪ T).card = k := by
        rw [Finset.card_union_of_disjoint hET_disj, hTcard]
        omega
      have hOkY : ok (E ∪ T) := by
        dsimp only [ok]
        intro A hAF hsub
        apply hTok A hAF
        intro x hx
        rw [Finset.mem_sdiff] at hx
        obtain ⟨hxA, hxE⟩ := hx
        have hxUnion := hsub hxA
        rw [Finset.mem_union] at hxUnion
        rcases hxUnion with hxE' | hxT
        · exact absurd hxE' hxE
        · exact hxT
      have hYB : E ∪ T ∈ B := by
        dsimp only [B]
        rw [Finset.mem_filter]
        refine ⟨?_, Finset.subset_union_left⟩
        dsimp only [L]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_powersetCard.mpr ⟨hYX, hcardY⟩, hOkY⟩
      have hYdiff : (E ∪ T) \ E = T := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_sdiff] at hx
          rcases Finset.mem_union.mp hx.1 with hxE | hxT
          · exact absurd hxE hx.2
          · exact hxT
        · intro hxT
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_union_right E hxT, (Finset.mem_sdiff.mp (hTXE hxT)).2⟩
      exact ⟨E ∪ T, hYB, hYdiff⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := L k) (p := fun Y : Finset ℕ => E ⊆ Y)
  have hpart' : B.card + ((L k).filter (fun Y => ¬ E ⊆ Y)).card = (L k).card := by
    simpa only [B] using hpart
  rw [hBcard] at hpart'
  rw [← hpart']
  exact Nat.add_comm M.card ((L k).filter (fun Y => ¬ E ⊆ Y)).card

