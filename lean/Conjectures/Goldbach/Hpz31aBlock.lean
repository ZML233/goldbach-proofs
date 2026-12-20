import Mathlib

theorem Conjectures.Goldbach.Hpz31aBlock : (by
  classical
  exact
    ∀ (A B C D : Finset ℕ) (E : Finset (ℕ × ℕ)) (k l : ℕ),
      Disjoint A C → Disjoint B D → E ⊆ (A ×ˢ B) ∪ (C ×ˢ D) →
      let N := fun (L R : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) =>
        (((L.powersetCard i) ×ˢ (R.powersetCard j)).filter
          (fun z => Disjoint E (z.1 ×ˢ z.2))).card
      N (A ∪ C) (B ∪ D) E k l =
        ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (l+1),
          N A B E i j * N C D E (k-i) (l-j)) := by
  classical
  intro A B C D E k l hAC hBD hE N
  let F : Finset ℕ → Finset ℕ → ℕ → ℕ → Finset (Finset ℕ × Finset ℕ) :=
    fun L R i j => ((L.powersetCard i) ×ˢ (R.powersetCard j)).filter
      (fun z => Disjoint E (z.1 ×ˢ z.2))
  let idx := Finset.range (k + 1) ×ˢ Finset.range (l + 1)
  let rhsSet := idx.sigma (fun ij => F A B ij.1 ij.2 ×ˢ F C D (k - ij.1) (l - ij.2))
  have hcard_rhs : rhsSet.card =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
        N A B E i j * N C D E (k - i) (l - j) := by
    rw [Finset.card_sigma, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_product]
  rw [← hcard_rhs]
  change (F (A ∪ C) (B ∪ D) k l).card = rhsSet.card
  refine Finset.card_bij
    (fun z _ => ⟨((z.1 ∩ A).card, (z.2 ∩ B).card), ((z.1 ∩ A, z.2 ∩ B), (z.1 ∩ C, z.2 ∩ D))⟩)
    ?_ ?_ ?_
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzp, hdisj⟩
    rcases Finset.mem_product.mp hzp with ⟨hz1, hz2⟩
    rcases Finset.mem_powersetCard.mp hz1 with ⟨h1sub, h1card⟩
    rcases Finset.mem_powersetCard.mp hz2 with ⟨h2sub, h2card⟩
    have h1u : (z.1 ∩ A) ∪ (z.1 ∩ C) = z.1 := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Finset.mem_union.mp (h1sub h) with ha | hc
        · exact Or.inl ⟨h, ha⟩
        · exact Or.inr ⟨h, hc⟩
    have h1d : Disjoint (z.1 ∩ A) (z.1 ∩ C) :=
      hAC.mono Finset.inter_subset_right Finset.inter_subset_right
    have h1c : (z.1 ∩ A).card + (z.1 ∩ C).card = k := by
      rw [← Finset.card_union_of_disjoint h1d, h1u, h1card]
    have h2u : (z.2 ∩ B) ∪ (z.2 ∩ D) = z.2 := by
      ext y; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Finset.mem_union.mp (h2sub h) with hb | hd
        · exact Or.inl ⟨h, hb⟩
        · exact Or.inr ⟨h, hd⟩
    have h2d : Disjoint (z.2 ∩ B) (z.2 ∩ D) :=
      hBD.mono Finset.inter_subset_right Finset.inter_subset_right
    have h2c : (z.2 ∩ B).card + (z.2 ∩ D).card = l := by
      rw [← Finset.card_union_of_disjoint h2d, h2u, h2card]
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_range.mpr (by dsimp only; omega)⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩⟩, ?_⟩
      exact Finset.disjoint_of_subset_right
        (Finset.product_subset_product Finset.inter_subset_left Finset.inter_subset_left) hdisj
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; omega⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; omega⟩⟩, ?_⟩
      exact Finset.disjoint_of_subset_right
        (Finset.product_subset_product Finset.inter_subset_left Finset.inter_subset_left) hdisj
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1sub : z₁.1 ⊆ A ∪ C := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz₁).1).1).1
    have h2sub : z₁.2 ⊆ B ∪ D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz₁).1).2).1
    have h1sub' : z₂.1 ⊆ A ∪ C := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz₂).1).1).1
    have h2sub' : z₂.2 ⊆ B ∪ D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz₂).1).2).1
    have h2eq : ((z₁.1 ∩ A, z₁.2 ∩ B), (z₁.1 ∩ C, z₁.2 ∩ D)) =
        ((z₂.1 ∩ A, z₂.2 ∩ B), (z₂.1 ∩ C, z₂.2 ∩ D)) := by
      have := (Sigma.mk.inj_iff.mp heq).2
      exact eq_of_heq this
    rcases Prod.mk.inj h2eq with ⟨hAB, hCD⟩
    rcases Prod.mk.inj hAB with ⟨hA, hB⟩
    rcases Prod.mk.inj hCD with ⟨hC, hD⟩
    have hrec : ∀ (S U V : Finset ℕ), S ⊆ U ∪ V → (S ∩ U) ∪ (S ∩ V) = S := by
      intro S U V h; ext x; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; rcases Finset.mem_union.mp (h hx) with hu | hv
        · exact Or.inl ⟨hx, hu⟩
        · exact Or.inr ⟨hx, hv⟩
    ext1
    · rw [← hrec z₁.1 A C h1sub, ← hrec z₂.1 A C h1sub', hA, hC]
    · rw [← hrec z₁.2 B D h2sub, ← hrec z₂.2 B D h2sub', hB, hD]
  · rintro ⟨⟨i, j⟩, ⟨⟨U1, V1⟩, ⟨U2, V2⟩⟩⟩ hmem
    rcases Finset.mem_sigma.mp hmem with ⟨hij, hprod⟩
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨h1p, h1d⟩
    rcases Finset.mem_product.mp h1p with ⟨hU1, hV1⟩
    rcases Finset.mem_powersetCard.mp hU1 with ⟨hU1A, hU1c⟩
    rcases Finset.mem_powersetCard.mp hV1 with ⟨hV1B, hV1c⟩
    rcases Finset.mem_filter.mp h2 with ⟨h2p, h2d⟩
    rcases Finset.mem_product.mp h2p with ⟨hU2, hV2⟩
    rcases Finset.mem_powersetCard.mp hU2 with ⟨hU2C, hU2c⟩
    rcases Finset.mem_powersetCard.mp hV2 with ⟨hV2D, hV2c⟩
    have hUdisj : Disjoint U1 U2 := hAC.mono hU1A hU2C
    have hVdisj : Disjoint V1 V2 := hBD.mono hV1B hV2D
    have hU1inter : (U1 ∪ U2) ∩ A = U1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxA⟩
        · exact hx
        · exact absurd hxA (Finset.disjoint_right.mp hAC (hU2C hx))
      · intro hx; exact ⟨Or.inl hx, hU1A hx⟩
    have hU2inter : (U1 ∪ U2) ∩ C = U2 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxC⟩
        · exact absurd hxC (Finset.disjoint_left.mp hAC (hU1A hx))
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hU2C hx⟩
    have hV1inter : (V1 ∪ V2) ∩ B = V1 := by
      ext y; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hy | hy, hyB⟩
        · exact hy
        · exact absurd hyB (Finset.disjoint_right.mp hBD (hV2D hy))
      · intro hy; exact ⟨Or.inl hy, hV1B hy⟩
    have hV2inter : (V1 ∪ V2) ∩ D = V2 := by
      ext y; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hy | hy, hyD⟩
        · exact absurd hyD (Finset.disjoint_left.mp hBD (hV1B hy))
        · exact hy
      · intro hy; exact ⟨Or.inr hy, hV2D hy⟩
    refine ⟨(U1 ∪ U2, V1 ∪ V2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
      Finset.mem_powersetCard.mpr ⟨Finset.union_subset_union hU1A hU2C, by
        rw [Finset.card_union_of_disjoint hUdisj, hU1c, hU2c]; dsimp only; omega⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.union_subset_union hV1B hV2D, by
        rw [Finset.card_union_of_disjoint hVdisj, hV1c, hV2c]; dsimp only; omega⟩⟩, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro e heE heP
      rcases Finset.mem_product.mp heP with ⟨he1, he2⟩
      rcases Finset.mem_union.mp (hE heE) with heAB | heCD
      · rcases Finset.mem_product.mp heAB with ⟨heA, heB⟩
        have hx1 : e.1 ∈ U1 := hU1inter ▸ Finset.mem_inter.mpr ⟨he1, heA⟩
        have hy1 : e.2 ∈ V1 := hV1inter ▸ Finset.mem_inter.mpr ⟨he2, heB⟩
        exact Finset.disjoint_left.mp h1d heE (Finset.mem_product.mpr ⟨hx1, hy1⟩)
      · rcases Finset.mem_product.mp heCD with ⟨heC, heD⟩
        have hx2 : e.1 ∈ U2 := hU2inter ▸ Finset.mem_inter.mpr ⟨he1, heC⟩
        have hy2 : e.2 ∈ V2 := hV2inter ▸ Finset.mem_inter.mpr ⟨he2, heD⟩
        exact Finset.disjoint_left.mp h2d heE (Finset.mem_product.mpr ⟨hx2, hy2⟩)
    · simp only [hU1inter, hU2inter, hV1inter, hV2inter, hU1c, hV1c]
