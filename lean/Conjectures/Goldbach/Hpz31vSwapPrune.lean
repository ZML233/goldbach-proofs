import Mathlib

theorem Conjectures.Goldbach.Hpz31vSwapPrune : (by
  classical
  exact
    ∀ (A B P : Finset ℕ),
      let sums := fun U V : Finset ℕ => (U ×ˢ V).image (fun z => z.1 + z.2)
      ∀ (M Q R : Finset ℕ) (k : ℕ) (f : ℕ → ℕ),
      R ⊆ Q → Q.image f ⊆ R →
      let U := P.powersetCard k
      let H := fun (X Y : Finset ℕ) => M ∩ sums (A ∪ X) (B ∪ Y)
      ∃ D : Finset (Finset ℕ), D ⊆ U ∧
        D.card ≤ (∑ q ∈ Q, ∑ t ∈ M, (U.filter (fun X =>
          t ∈ H X {q} ∧ t ∉ H X {f q})).card) ∧
        ∀ X ∈ U \ D, ∀ Y ⊆ Q, Y.image f ⊆ R ∧ (Y.image f).card ≤ Y.card ∧
          H X Y ⊆ H X (Y.image f)) := by
  classical
  intro A B P sums M Q R k f _ hQfR U H
  let D : Finset (Finset ℕ) :=
    U.filter (fun X => ∃ q ∈ Q, ∃ t ∈ M, t ∈ H X {q} ∧ t ∉ H X {f q})
  refine ⟨D, Finset.filter_subset _ U, ?_, ?_⟩
  · have hsub : D ⊆ Q.biUnion (fun q => M.biUnion (fun t =>
        U.filter (fun X => t ∈ H X {q} ∧ t ∉ H X {f q}))) := by
      intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXU, q, hqQ, t, htM, h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨q, hqQ,
        Finset.mem_biUnion.mpr ⟨t, htM, Finset.mem_filter.mpr ⟨hXU, h1, h2⟩⟩⟩
    calc D.card
        ≤ (Q.biUnion (fun q => M.biUnion (fun t =>
            U.filter (fun X => t ∈ H X {q} ∧ t ∉ H X {f q})))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Q, (M.biUnion (fun t =>
            U.filter (fun X => t ∈ H X {q} ∧ t ∉ H X {f q}))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Q, ∑ t ∈ M, (U.filter (fun X => t ∈ H X {q} ∧ t ∉ H X {f q})).card :=
          Finset.sum_le_sum fun q _ => Finset.card_biUnion_le
  · intro X hX Y hYQ
    rcases Finset.mem_sdiff.mp hX with ⟨hXU, hXnD⟩
    refine ⟨Finset.Subset.trans (Finset.image_subset_image hYQ) hQfR, Finset.card_image_le, ?_⟩
    intro t ht
    rcases Finset.mem_inter.mp ht with ⟨htM, htsum⟩
    refine Finset.mem_inter.mpr ⟨htM, ?_⟩
    rcases Finset.mem_image.mp htsum with ⟨⟨a, b⟩, hab, hsum⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_union.mp hb with hbB | hbY
    · exact Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_product.mpr ⟨ha, Finset.mem_union_left _ hbB⟩, hsum⟩
    · have htHq : t ∈ H X {b} := Finset.mem_inter.mpr ⟨htM,
        Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_product.mpr ⟨ha, Finset.mem_union_right B (Finset.mem_singleton_self b)⟩, hsum⟩⟩
      have htHfq : t ∈ H X {f b} := by
        by_contra hnot
        exact hXnD (Finset.mem_filter.mpr ⟨hXU, b, hYQ hbY, t, htM, htHq, hnot⟩)
      have htsum2 : t ∈ sums (A ∪ X) (B ∪ {f b}) := (Finset.mem_inter.mp htHfq).2
      rcases Finset.mem_image.mp htsum2 with ⟨⟨a', b'⟩, hab', hsum'⟩
      rcases Finset.mem_product.mp hab' with ⟨ha', hb'⟩
      refine Finset.mem_image.mpr ⟨(a', b'), Finset.mem_product.mpr ⟨ha', ?_⟩, hsum'⟩
      rcases Finset.mem_union.mp hb' with hb'B | hb's
      · exact Finset.mem_union_left _ hb'B
      · rw [Finset.mem_singleton.mp hb's]
        exact Finset.mem_union_right B (Finset.mem_image_of_mem f hbY)
