import Mathlib

theorem Conjectures.Goldbach.Hpz30sAlarmAnchor : (by
  classical
  exact
    ∀ (X S : Finset ℕ) (B : ℕ → Finset ℕ) (a : ℕ), a ∈ S →
      (X ∩ B a).card + (∑ h ∈ S.erase a,
        ((X ∩ B h).card - ((X ∩ B h ∩ B a).card +
          ∑ g ∈ (S.erase a).filter (fun g => g < h), (X ∩ B h ∩ B g).card))) ≤
        (X ∩ S.biUnion B).card) := by
  classical
  intro X S B a ha
  let C : ℕ → Finset ℕ := fun h => X ∩ B h
  let T : Finset ℕ := S.erase a
  let prev : ℕ → Finset ℕ := fun h => T.filter (fun g => g < h)
  let D : ℕ → Finset ℕ := fun h => B a ∪ (prev h).biUnion B
  let First : ℕ → Finset ℕ := fun h => C h \ D h
  let U : Finset ℕ := X ∩ S.biUnion B
  change (C a).card + (∑ h ∈ T,
    ((C h).card - ((C h ∩ B a).card +
      ∑ g ∈ prev h, (C h ∩ B g).card))) ≤ U.card
  have hFirst_card (h : ℕ) :
      (First h).card = (C h).card - (C h ∩ D h).card := by
    dsimp only [First]
    rw [Finset.card_sdiff, Finset.inter_comm]
  have hinter_bound (h : ℕ) :
      (C h ∩ D h).card ≤
        (C h ∩ B a).card + ∑ g ∈ prev h, (C h ∩ B g).card := by
    have hcover : C h ∩ D h ⊆
        (C h ∩ B a) ∪ (prev h).biUnion (fun g => C h ∩ B g) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxC, hxD⟩
      rcases Finset.mem_union.mp hxD with hxBa | hxPrev
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxC, hxBa⟩))
      · rcases Finset.mem_biUnion.mp hxPrev with ⟨g, hg, hxB⟩
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_inter.mpr ⟨hxC, hxB⟩⟩))
    have hbi : ((prev h).biUnion (fun g => C h ∩ B g)).card ≤
        ∑ g ∈ prev h, (C h ∩ B g).card :=
      Finset.card_biUnion_le (s := prev h) (t := fun g => C h ∩ B g)
    calc
      (C h ∩ D h).card ≤
          ((C h ∩ B a) ∪ (prev h).biUnion (fun g => C h ∩ B g)).card :=
        Finset.card_le_card hcover
      _ ≤ (C h ∩ B a).card +
          ((prev h).biUnion (fun g => C h ∩ B g)).card :=
        Finset.card_union_le _ _
      _ ≤ (C h ∩ B a).card + ∑ g ∈ prev h, (C h ∩ B g).card :=
        Nat.add_le_add_left hbi _
  have hFirst_bound (h : ℕ) :
      (C h).card - ((C h ∩ B a).card +
        ∑ g ∈ prev h, (C h ∩ B g).card) ≤ (First h).card := by
    have hlb := hinter_bound h
    have hsub : (C h).card - ((C h ∩ B a).card +
        ∑ g ∈ prev h, (C h ∩ B g).card) ≤
        (C h).card - (C h ∩ D h).card := by omega
    rw [← hFirst_card h] at hsub
    exact hsub
  have hCa_subset_U : C a ⊆ U := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
    have hxBa : x ∈ B a := (Finset.mem_inter.mp hx).2
    exact Finset.mem_inter.mpr ⟨hxX, Finset.mem_biUnion.mpr ⟨a, ha, hxBa⟩⟩
  have hFirst_subset_U (h : ℕ) (hh : h ∈ T) : First h ⊆ U := by
    intro x hx
    have hxC : x ∈ C h := (Finset.mem_sdiff.mp hx).1
    have hxX : x ∈ X := (Finset.mem_inter.mp hxC).1
    have hxBh : x ∈ B h := (Finset.mem_inter.mp hxC).2
    have hhS : h ∈ S := (Finset.mem_erase.mp hh).2
    exact Finset.mem_inter.mpr ⟨hxX, Finset.mem_biUnion.mpr ⟨h, hhS, hxBh⟩⟩
  have hFirst_disjoint_Ca (h : ℕ) (hh : h ∈ T) : Disjoint (C a) (First h) := by
    rw [Finset.disjoint_left]
    intro x hxCa hxFirst
    have hxBa : x ∈ B a := (Finset.mem_inter.mp hxCa).2
    have hxnotD : x ∉ D h := (Finset.mem_sdiff.mp hxFirst).2
    exact hxnotD (Finset.mem_union.mpr (Or.inl hxBa))
  have hFirst_pairwise (h1 h2 : ℕ) (hh1 : h1 ∈ T) (hh2 : h2 ∈ T) (hne : h1 ≠ h2) :
      Disjoint (First h1) (First h2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1C : x ∈ C h1 := (Finset.mem_sdiff.mp hx1).1
    have hx1Bh : x ∈ B h1 := (Finset.mem_inter.mp hx1C).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hx2notD : x ∉ D h2 := (Finset.mem_sdiff.mp hx2).2
      have h1prev : h1 ∈ prev h2 := Finset.mem_filter.mpr ⟨hh1, hlt⟩
      exact hx2notD (Finset.mem_union.mpr
        (Or.inr (Finset.mem_biUnion.mpr ⟨h1, h1prev, hx1Bh⟩)))
    · have hx2C : x ∈ C h2 := (Finset.mem_sdiff.mp hx2).1
      have hx2Bh : x ∈ B h2 := (Finset.mem_inter.mp hx2C).2
      have hx1notD : x ∉ D h1 := (Finset.mem_sdiff.mp hx1).2
      have h2prev : h2 ∈ prev h1 := Finset.mem_filter.mpr ⟨hh2, hgt⟩
      exact hx1notD (Finset.mem_union.mpr
        (Or.inr (Finset.mem_biUnion.mpr ⟨h2, h2prev, hx2Bh⟩)))
  have hCa_disj_biUnion : Disjoint (C a) (T.biUnion First) := by
    rw [Finset.disjoint_left]
    intro x hxCa hxT
    rcases Finset.mem_biUnion.mp hxT with ⟨h, hhT, hxFirst⟩
    exact (Finset.disjoint_left.mp (hFirst_disjoint_Ca h hhT)) hxCa hxFirst
  have hpair : (T : Set ℕ).PairwiseDisjoint First := by
    intro h1 hh1 h2 hh2 hne
    exact hFirst_pairwise h1 h2 hh1 hh2 hne
  have hTbiUnion_card : (T.biUnion First).card = ∑ h ∈ T, (First h).card :=
    Finset.card_biUnion (s := T) (t := First) hpair
  have hDall_card : (C a ∪ T.biUnion First).card =
      (C a).card + ∑ h ∈ T, (First h).card := by
    rw [Finset.card_union_of_disjoint hCa_disj_biUnion, hTbiUnion_card]
  have hDall_sub : C a ∪ T.biUnion First ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxCa | hxT
    · exact hCa_subset_U hxCa
    · rcases Finset.mem_biUnion.mp hxT with ⟨h, hhT, hxFirst⟩
      exact hFirst_subset_U h hhT hxFirst
  calc
    (C a).card + ∑ h ∈ T,
        ((C h).card - ((C h ∩ B a).card +
          ∑ g ∈ prev h, (C h ∩ B g).card))
      ≤ (C a).card + ∑ h ∈ T, (First h).card := by
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro h hh
        exact hFirst_bound h
    _ = (C a ∪ T.biUnion First).card := hDall_card.symm
    _ ≤ U.card := Finset.card_le_card hDall_sub
