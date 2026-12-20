import Mathlib

theorem Conjectures.Goldbach.Hpu18sPairLoad : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)),
      let ok := fun S : Finset ℕ => ∀ A ∈ F, ¬ A ⊆ S
      let L := fun j : ℕ => (X.powersetCard j).filter ok
      let D := fun S : Finset ℕ => (X \ S).filter (fun x => ok (insert x S))

      ∀ (S Y : Finset ℕ), S ⊆ Y → Y ⊆ X → ok Y →
        let P := ((D S).powersetCard 2).filter (fun e => ¬ ok (S ∪ e))
        ∀ w : Finset ℕ → ℚ, (∀ e ∈ P, 0 ≤ w e) →
          (∀ x ∈ D S, (∑ e ∈ P.filter (fun e => x ∈ e), w e) ≤ 1) →
          (∑ e ∈ P, w e) + ((Y \ S).card : ℚ) ≤ ((D S).card : ℚ)) := by
  classical
  intro X F
  let ok : Finset ℕ → Prop := fun S => ∀ A ∈ F, ¬ A ⊆ S
  let D : Finset ℕ → Finset ℕ := fun S => (X \ S).filter (fun x => ok (insert x S))
  change ∀ (S Y : Finset ℕ), S ⊆ Y → Y ⊆ X → ok Y →
    let P := ((D S).powersetCard 2).filter (fun e => ¬ ok (S ∪ e))
    ∀ w : Finset ℕ → ℚ, (∀ e ∈ P, 0 ≤ w e) →
      (∀ x ∈ D S, (∑ e ∈ P.filter (fun e => x ∈ e), w e) ≤ 1) →
      (∑ e ∈ P, w e) + ((Y \ S).card : ℚ) ≤ ((D S).card : ℚ)
  intro S Y hSY hYX hOkY
  let P : Finset (Finset ℕ) := ((D S).powersetCard 2).filter (fun e => ¬ ok (S ∪ e))
  change ∀ w : Finset ℕ → ℚ, (∀ e ∈ P, 0 ≤ w e) →
    (∀ x ∈ D S, (∑ e ∈ P.filter (fun e => x ∈ e), w e) ≤ 1) →
    (∑ e ∈ P, w e) + ((Y \ S).card : ℚ) ≤ ((D S).card : ℚ)
  intro w hw_nonneg hload
  have hOk_down : ∀ A B : Finset ℕ, A ⊆ B → ok B → ok A := by
    intro A B hAB hB
    dsimp only [ok] at hB ⊢
    intro A0 hA0 hA0A
    exact hB A0 hA0 (fun x hx => hAB (hA0A hx))
  have hYS_sub_D : Y \ S ⊆ D S := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hxY, hxS⟩ := hx
    dsimp only [D]
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_sdiff]
      exact ⟨hYX hxY, hxS⟩
    · apply hOk_down (insert x S) Y ?_ hOkY
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hzS
      · exact hxY
      · exact hSY hzS
  let O : Finset ℕ := (D S) \ (Y \ S)
  have hP_endpoint : ∀ e ∈ P, ∃ x ∈ e, x ∈ O := by
    intro e he
    dsimp only [P] at he
    rw [Finset.mem_filter] at he
    obtain ⟨hepow, hnotok⟩ := he
    rw [Finset.mem_powersetCard] at hepow
    obtain ⟨heD, hecard⟩ := hepow
    have hneY : ¬ e ⊆ Y := by
      intro heY
      apply hnotok
      apply hOk_down (S ∪ e) Y ?_ hOkY
      intro z hz
      rw [Finset.mem_union] at hz
      rcases hz with hzS | hze
      · exact hSY hzS
      · exact heY hze
    have hex : ∃ x, x ∈ e ∧ x ∉ Y := by
      by_contra hno
      apply hneY
      intro x hx
      by_contra hxY
      exact hno ⟨x, hx, hxY⟩
    obtain ⟨x, hxe, hxY⟩ := hex
    refine ⟨x, hxe, ?_⟩
    dsimp only [O]
    rw [Finset.mem_sdiff]
    refine ⟨heD hxe, ?_⟩
    intro hxYS
    exact hxY (Finset.mem_sdiff.mp hxYS).1
  have hpoint : ∀ e ∈ P, w e ≤ ∑ x ∈ O, (if x ∈ e then w e else 0) := by
    intro e he
    have hw0 : 0 ≤ w e := hw_nonneg e he
    obtain ⟨x0, hx0e, hx0O⟩ := hP_endpoint e he
    have hnonneg : ∀ x ∈ O, 0 ≤ (if x ∈ e then w e else 0) := by
      intro x hx
      by_cases hxe : x ∈ e
      · simp [hxe, hw0]
      · simp [hxe]
    have hle := Finset.single_le_sum hnonneg hx0O
    simpa [hx0e] using hle
  have hsum_le_O : (∑ e ∈ P, w e) ≤
      ∑ x ∈ O, (∑ e ∈ P.filter (fun e => x ∈ e), w e) := by
    calc
      (∑ e ∈ P, w e)
          ≤ ∑ e ∈ P, ∑ x ∈ O, (if x ∈ e then w e else 0) := Finset.sum_le_sum hpoint
      _ = ∑ x ∈ O, ∑ e ∈ P, (if x ∈ e then w e else 0) := Finset.sum_comm
      _ = ∑ x ∈ O, (∑ e ∈ P.filter (fun e => x ∈ e), w e) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact (Finset.sum_filter _ _).symm
  have hO_bound : (∑ x ∈ O, (∑ e ∈ P.filter (fun e => x ∈ e), w e)) ≤ (O.card : ℚ) := by
    calc
      (∑ x ∈ O, (∑ e ∈ P.filter (fun e => x ∈ e), w e))
          ≤ ∑ x ∈ O, (1 : ℚ) := by
              apply Finset.sum_le_sum
              intro x hx
              have hxDS : x ∈ D S := by
                dsimp only [O] at hx
                rw [Finset.mem_sdiff] at hx
                exact hx.1
              exact hload x hxDS
      _ = (O.card : ℚ) := by simp
  have hsum_le_Ocard : (∑ e ∈ P, w e) ≤ (O.card : ℚ) := le_trans hsum_le_O hO_bound
  have hcardO : O.card + (Y \ S).card = (D S).card := by
    dsimp only [O]
    exact Finset.card_sdiff_add_card_eq_card hYS_sub_D
  rw [← hcardO, Nat.cast_add]
  linarith

