import Mathlib

theorem Conjectures.Goldbach.Hpz40sRegret : (by
  classical
  exact
    ∀ (T : Finset ℕ) (S D : Finset ℤ) (A : ℕ → Finset ℤ) (w : ℕ → ℕ) (f : ℤ → ℤ),
      D ⊆ S →
      let L := fun H : Finset ℤ => ∑ t ∈ T.filter (fun t => Disjoint H (A t)), w t
      (∀ x ∈ D, L S ≤ L (insert (f x) (S.erase x))) →
      L S ≤ L ((S \ D) ∪ D.image f) +
        ∑ t ∈ T.filter (fun t => ∃ x ∈ D, S ∩ A t = {x} ∧ f x ∉ A t), w t) := by
  classical
  intro T S D A w f hDS L hloc
  let U := (S \ D) ∪ D.image f
  let TS := T.filter (fun t => Disjoint S (A t))
  let TU := T.filter (fun t => Disjoint U (A t))
  let Loss : ℤ → Finset ℕ := fun x => T.filter (fun t => Disjoint S (A t) ∧ f x ∈ A t)
  let Gain : ℤ → Finset ℕ := fun x => T.filter (fun t => S ∩ A t = {x} ∧ f x ∉ A t)
  have hsum_split : ∀ (P Q : Finset ℕ), (∑ t ∈ P \ Q, w t) + (∑ t ∈ P ∩ Q, w t) = ∑ t ∈ P, w t := by
    intro P Q
    have hdisj : Disjoint (P \ Q) (P ∩ Q) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      exact (Finset.mem_sdiff.mp ht1).2 (Finset.mem_inter.mp ht2).2
    have hunion : (P \ Q) ∪ (P ∩ Q) = P := by
      ext t
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hperx : ∀ x ∈ D, ∑ t ∈ Loss x, w t ≤ ∑ t ∈ Gain x, w t := by
    intro x hxD
    have hxS : x ∈ S := hDS hxD
    let Tx := T.filter (fun t => Disjoint (insert (f x) (S.erase x)) (A t))
    have hLoss : TS \ Tx = Loss x := by
      ext t
      simp only [TS, Tx, Loss, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨htT, hdisjS⟩, hndisj⟩
        refine ⟨htT, hdisjS, ?_⟩
        by_contra hnf
        apply hndisj
        refine ⟨htT, Finset.disjoint_left.mpr fun z hz hzA => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hze
        · exact hnf hzA
        · exact Finset.disjoint_left.mp hdisjS (Finset.mem_of_mem_erase hze) hzA
      · rintro ⟨htT, hdisjS, hfx⟩
        refine ⟨⟨htT, hdisjS⟩, fun h => ?_⟩
        exact Finset.disjoint_left.mp h.2 (Finset.mem_insert_self _ _) hfx
    have hGain : Tx \ TS = Gain x := by
      ext t
      simp only [TS, Tx, Gain, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨htT, hdisjx⟩, hndisjS⟩
        have hnf : f x ∉ A t := Finset.disjoint_left.mp hdisjx (Finset.mem_insert_self _ _)
        refine ⟨htT, ?_, hnf⟩
        ext z
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hzS, hzA⟩
          by_contra hzx
          exact Finset.disjoint_left.mp hdisjx
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzS⟩)) hzA
        · intro hzx
          rw [hzx]
          refine ⟨hxS, ?_⟩
          by_contra hnx
          apply hndisjS
          refine ⟨htT, Finset.disjoint_left.mpr fun y hyS hyA => ?_⟩
          by_cases hyx : y = x
          · exact hnx (hyx ▸ hyA)
          · exact Finset.disjoint_left.mp hdisjx
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hyS⟩)) hyA
      · rintro ⟨htT, hinter, hnf⟩
        refine ⟨⟨htT, Finset.disjoint_left.mpr fun z hz hzA => ?_⟩, fun h => ?_⟩
        · rcases Finset.mem_insert.mp hz with rfl | hze
          · exact hnf hzA
          · have h1 : z ∈ ({x} : Finset ℤ) :=
              hinter ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hze, hzA⟩
            exact (Finset.mem_erase.mp hze).1 (Finset.mem_singleton.mp h1)
        · have h1 : x ∈ S ∩ A t := by rw [hinter]; exact Finset.mem_singleton_self x
          exact Finset.disjoint_left.mp h.2 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h1).2
    have hle : ∑ t ∈ TS, w t ≤ ∑ t ∈ Tx, w t := hloc x hxD
    have hsplit1 := hsum_split TS Tx
    have hsplit2 := hsum_split Tx TS
    rw [Finset.inter_comm] at hsplit2
    rw [hLoss] at hsplit1
    rw [hGain] at hsplit2
    omega
  have hsub_loss : TS \ TU ⊆ D.biUnion Loss := by
    intro t ht
    rw [Finset.mem_sdiff] at ht
    have ht1 := Finset.mem_filter.mp ht.1
    have hnotU : ¬ Disjoint U (A t) := fun hd => ht.2 (Finset.mem_filter.mpr ⟨ht1.1, hd⟩)
    rw [Finset.not_disjoint_iff] at hnotU
    rcases hnotU with ⟨z, hzU, hzA⟩
    rcases Finset.mem_union.mp hzU with hzSD | hzImg
    · exact absurd hzA (Finset.disjoint_left.mp ht1.2 (Finset.mem_sdiff.mp hzSD).1)
    · rcases Finset.mem_image.mp hzImg with ⟨x, hxD, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxD, Finset.mem_filter.mpr ⟨ht1.1, ht1.2, hzA⟩⟩
  have hloss_le : ∑ t ∈ TS \ TU, w t ≤ ∑ x ∈ D, ∑ t ∈ Loss x, w t := by
    calc
      ∑ t ∈ TS \ TU, w t
          ≤ ∑ t ∈ TS \ TU, ∑ x ∈ D, if t ∈ Loss x then w t else 0 := by
              refine Finset.sum_le_sum fun t ht => ?_
              rcases Finset.mem_biUnion.mp (hsub_loss ht) with ⟨x0, hx0D, htL⟩
              have h1 := Finset.single_le_sum (f := fun x => if t ∈ Loss x then w t else 0)
                (fun _ _ => Nat.zero_le _) hx0D
              simpa [htL] using h1
      _ = ∑ x ∈ D, ∑ t ∈ TS \ TU, if t ∈ Loss x then w t else 0 := Finset.sum_comm
      _ ≤ ∑ x ∈ D, ∑ t ∈ Loss x, w t := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset (fun t ht => (Finset.mem_filter.mp ht).2)
  have hdisj_gain : Set.PairwiseDisjoint (↑D : Set ℤ) Gain := by
    intro x1 _ x2 _ hne
    change Disjoint (Gain x1) (Gain x2)
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := (Finset.mem_filter.mp ht1).2.1
    have h2 := (Finset.mem_filter.mp ht2).2.1
    exact hne (Finset.singleton_injective (h1.symm.trans h2))
  have hbiU_gain : D.biUnion Gain = T.filter (fun t => ∃ x ∈ D, S ∩ A t = {x} ∧ f x ∉ A t) := by
    ext t
    simp only [Gain, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨x, hxD, htT, h1, h2⟩
      exact ⟨htT, x, hxD, h1, h2⟩
    · rintro ⟨htT, x, hxD, h1, h2⟩
      exact ⟨x, hxD, htT, h1, h2⟩
  have hgain_eq : ∑ x ∈ D, ∑ t ∈ Gain x, w t =
      ∑ t ∈ T.filter (fun t => ∃ x ∈ D, S ∩ A t = {x} ∧ f x ∉ A t), w t := by
    rw [← hbiU_gain, Finset.sum_biUnion hdisj_gain]
  have hsum_le : ∑ x ∈ D, ∑ t ∈ Loss x, w t ≤ ∑ x ∈ D, ∑ t ∈ Gain x, w t :=
    Finset.sum_le_sum hperx
  have hTS_split := hsum_split TS TU
  have hinter_le : ∑ t ∈ TS ∩ TU, w t ≤ ∑ t ∈ TU, w t :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  change ∑ t ∈ TS, w t ≤ ∑ t ∈ TU, w t + _
  omega
