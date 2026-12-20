import Mathlib

theorem Conjectures.Goldbach.Hpz54sPath : (by
  classical
  exact
    ∀ (n e : ℕ), e ≤ n →
      let E := fun D : Finset ℕ =>
        ((Finset.range (n-1)).filter (fun i => i ∉ D ∧ i+1 ∉ D)).card
      IsLeast {s : ℕ | ∃ D ⊆ Finset.range n, D.card = e ∧ E D = s} (n-1-2*e)) := by
  classical
  intro n e hen E
  constructor
  · change ∃ D ⊆ Finset.range n, D.card = e ∧ E D = n - 1 - 2 * e
    by_cases h2e : 2 * e ≤ n - 1
    · let D : Finset ℕ := (Finset.range e).image (fun k => 2 * k + 1)
      have hD_sub : D ⊆ Finset.range n := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk ⊢
        omega
      have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b hab => by dsimp only at hab; omega
      have hD_card : D.card = e := by
        dsimp only [D]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      have hE_eq : (Finset.range (n - 1)).filter (fun i => i ∉ D ∧ i + 1 ∉ D) =
          (Finset.range (n - 1 - 2 * e)).image (fun t => t + 2 * e) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, D]
        constructor
        · rintro ⟨hi, hni, hni1⟩
          have hge : 2 * e ≤ i := by
            by_contra hlt
            have hk : i / 2 < e := by omega
            by_cases hpar : i % 2 = 0
            · apply hni1
              exact ⟨i / 2, hk, by omega⟩
            · apply hni
              exact ⟨i / 2, hk, by omega⟩
          exact ⟨i - 2 * e, by omega, by omega⟩
        · rintro ⟨t, ht, rfl⟩
          refine ⟨by omega, ?_, ?_⟩
          · rintro ⟨k, hk, heq⟩
            omega
          · rintro ⟨k, hk, heq⟩
            omega
      have hinj2 : Function.Injective (fun t : ℕ => t + 2 * e) := fun a b hab => by dsimp only at hab; omega
      have hED : E D = n - 1 - 2 * e := by
        dsimp only [E]
        rw [hE_eq, Finset.card_image_of_injective _ hinj2, Finset.card_range]
      exact ⟨D, hD_sub, hD_card, hED⟩
    · let OddSet : Finset ℕ := (Finset.range n).filter (fun x => x % 2 = 1)
      have hOdd_sub : OddSet ⊆ Finset.range n := Finset.filter_subset _ _
      have hOdd_eq : OddSet = (Finset.range (n / 2)).image (fun k => 2 * k + 1) := by
        ext x
        simp only [OddSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hxn, hxodd⟩
          exact ⟨x / 2, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨by omega, by omega⟩
      have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b hab => by dsimp only at hab; omega
      have hOdd_card : OddSet.card = n / 2 := by
        rw [hOdd_eq, Finset.card_image_of_injective _ hinj, Finset.card_range]
      have hrem_card : ((Finset.range n) \ OddSet).card + OddSet.card = n := by
        rw [← Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx1).2 hx2),
          Finset.sdiff_union_of_subset hOdd_sub, Finset.card_range]
      have hneed : e - OddSet.card ≤ ((Finset.range n) \ OddSet).card := by omega
      obtain ⟨Extra, hExtra_sub, hExtra_card⟩ := Finset.exists_subset_card_eq hneed
      let D : Finset ℕ := OddSet ∪ Extra
      have hd_OE : Disjoint OddSet Extra := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (hExtra_sub hx2)).2 hx1
      have hD_sub : D ⊆ Finset.range n := Finset.union_subset hOdd_sub
        (fun x hx => (Finset.mem_sdiff.mp (hExtra_sub hx)).1)
      have hD_card : D.card = e := by
        dsimp only [D]
        rw [Finset.card_union_of_disjoint hd_OE, hExtra_card]
        omega
      have hE_empty : (Finset.range (n - 1)).filter (fun i => i ∉ D ∧ i + 1 ∉ D) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rintro ⟨hi, hni, hni1⟩
        by_cases hpar : i % 2 = 1
        · apply hni
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpar⟩)
        · apply hni1
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
      have hED : E D = n - 1 - 2 * e := by
        dsimp only [E]
        rw [hE_empty, Finset.card_empty]
        omega
      exact ⟨D, hD_sub, hD_card, hED⟩
  · rintro s ⟨D, _, hD_card, rfl⟩
    let G : Finset ℕ := (Finset.range (n - 1)).filter (fun i => i ∉ D ∧ i + 1 ∉ D)
    let B : Finset ℕ := (Finset.range (n - 1)).filter (fun i => ¬(i ∉ D ∧ i + 1 ∉ D))
    have hd_GB : Disjoint G B := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hu_GB : G ∪ B = Finset.range (n - 1) := by
      ext x
      simp only [G, B, Finset.mem_union, Finset.mem_filter]
      tauto
    have hGB_card : G.card + B.card = n - 1 := by
      rw [← Finset.card_union_of_disjoint hd_GB, hu_GB, Finset.card_range]
    have hB_sub : B ⊆ D ∪ D.image (fun x => x - 1) := by
      intro i hi
      have hcond := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]
      by_cases hiD : i ∈ D
      · exact Or.inl hiD
      · have hi1D : i + 1 ∈ D := by tauto
        exact Or.inr (Finset.mem_image.mpr ⟨i + 1, hi1D, by omega⟩)
    have hB_le : B.card ≤ 2 * e := by
      calc B.card
          ≤ (D ∪ D.image (fun x => x - 1)).card := Finset.card_le_card hB_sub
        _ ≤ D.card + (D.image (fun x => x - 1)).card := Finset.card_union_le _ _
        _ ≤ D.card + D.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * e := by rw [hD_card]; omega
    change n - 1 - 2 * e ≤ G.card
    omega
