import Mathlib

theorem Conjectures.Goldbach.Hpz34aJoin : (by
  classical
  exact
    ∀ (A U V P Q H : Finset ℕ) (k : ℕ),
      Disjoint P Q → Disjoint P H → Disjoint Q H →
      let S := fun X : Finset ℕ => (A ×ˢ X).image (fun z => z.1 + z.2)
      Disjoint U (S Q) → Disjoint V (S P) →
      ((∃ Z ⊆ P ∪ Q ∪ H, Z.card ≤ k ∧ U ∪ V ⊆ S Z) ↔
        (∃ D ⊆ H, ∃ X ⊆ P, ∃ Y ⊆ Q, D.card + X.card + Y.card ≤ k ∧
          U ⊆ S (X ∪ D) ∧ V ⊆ S (Y ∪ D)))) := by
  classical
  intro A U V P Q H k hPQ hPH hQH S hUQ hVP
  constructor
  · rintro ⟨Z, hZsub, hZcard, hUV⟩
    let D := Z ∩ H
    let X := Z ∩ P
    let Y := Z ∩ Q
    have hDX : Disjoint D X := hPH.symm.mono Finset.inter_subset_right Finset.inter_subset_right
    have hDY : Disjoint D Y := hQH.symm.mono Finset.inter_subset_right Finset.inter_subset_right
    have hXY : Disjoint X Y := hPQ.mono Finset.inter_subset_right Finset.inter_subset_right
    have hZeq : D ∪ X ∪ Y = Z := by
      ext z
      simp only [D, X, Y, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
      · intro hz
        rcases Finset.mem_union.mp (hZsub hz) with hzPQ | hzH
        · rcases Finset.mem_union.mp hzPQ with hzP | hzQ
          · exact Or.inl (Or.inr ⟨hz, hzP⟩)
          · exact Or.inr ⟨hz, hzQ⟩
        · exact Or.inl (Or.inl ⟨hz, hzH⟩)
    have hcard : D.card + X.card + Y.card = Z.card := by
      rw [← hZeq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDY, hXY⟩),
        Finset.card_union_of_disjoint hDX]
    refine ⟨D, Finset.inter_subset_right, X, Finset.inter_subset_right, Y, Finset.inter_subset_right,
      by omega, ?_, ?_⟩
    · intro u hu
      have huSZ : u ∈ S Z := hUV (Finset.mem_union_left V hu)
      rcases Finset.mem_image.mp huSZ with ⟨⟨a, z⟩, haz, hsum⟩
      rcases Finset.mem_product.mp haz with ⟨haA, hzZ⟩
      have hznQ : z ∉ Q := fun hzQ =>
        Finset.disjoint_left.mp hUQ hu
          (Finset.mem_image.mpr ⟨(a, z), Finset.mem_product.mpr ⟨haA, hzQ⟩, hsum⟩)
      have hzXD : z ∈ X ∪ D := by
        rcases Finset.mem_union.mp (hZsub hzZ) with hzPQ | hzH
        · rcases Finset.mem_union.mp hzPQ with hzP | hzQ
          · exact Finset.mem_union_left D (Finset.mem_inter.mpr ⟨hzZ, hzP⟩)
          · exact absurd hzQ hznQ
        · exact Finset.mem_union_right X (Finset.mem_inter.mpr ⟨hzZ, hzH⟩)
      exact Finset.mem_image.mpr ⟨(a, z), Finset.mem_product.mpr ⟨haA, hzXD⟩, hsum⟩
    · intro v hv
      have hvSZ : v ∈ S Z := hUV (Finset.mem_union_right U hv)
      rcases Finset.mem_image.mp hvSZ with ⟨⟨a, z⟩, haz, hsum⟩
      rcases Finset.mem_product.mp haz with ⟨haA, hzZ⟩
      have hznP : z ∉ P := fun hzP =>
        Finset.disjoint_left.mp hVP hv
          (Finset.mem_image.mpr ⟨(a, z), Finset.mem_product.mpr ⟨haA, hzP⟩, hsum⟩)
      have hzYD : z ∈ Y ∪ D := by
        rcases Finset.mem_union.mp (hZsub hzZ) with hzPQ | hzH
        · rcases Finset.mem_union.mp hzPQ with hzP | hzQ
          · exact absurd hzP hznP
          · exact Finset.mem_union_left D (Finset.mem_inter.mpr ⟨hzZ, hzQ⟩)
        · exact Finset.mem_union_right Y (Finset.mem_inter.mpr ⟨hzZ, hzH⟩)
      exact Finset.mem_image.mpr ⟨(a, z), Finset.mem_product.mpr ⟨haA, hzYD⟩, hsum⟩
  · rintro ⟨D, hDH, X, hXP, Y, hYQ, hcard, hU, hV⟩
    refine ⟨X ∪ Y ∪ D, ?_, ?_, ?_⟩
    · exact Finset.union_subset (Finset.union_subset
        (Finset.Subset.trans hXP (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))
        (Finset.Subset.trans hYQ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)))
        (Finset.Subset.trans hDH Finset.subset_union_right)
    · calc (X ∪ Y ∪ D).card ≤ (X ∪ Y).card + D.card := Finset.card_union_le _ _
        _ ≤ X.card + Y.card + D.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ k := by omega
    · refine Finset.union_subset ?_ ?_
      · refine Finset.Subset.trans hU (Finset.image_subset_image (Finset.product_subset_product_right ?_))
        exact Finset.union_subset (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
          Finset.subset_union_right
      · refine Finset.Subset.trans hV (Finset.image_subset_image (Finset.product_subset_product_right ?_))
        exact Finset.union_subset (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
          Finset.subset_union_right
