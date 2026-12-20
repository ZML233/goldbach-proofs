import Mathlib

private theorem islandTwice (P : Finset (Finset ℕ))
    (hs : ∀ e ∈ P, e.card = 2) (hd : (P : Set (Finset ℕ)).PairwiseDisjoint id) :
    (P.biUnion id).card = 2 * P.card := by
  classical
  rw [Finset.card_biUnion hd]
  calc
    _ = ∑ _e ∈ P, 2 := Finset.sum_congr rfl hs
    _ = _ := by simp [Nat.mul_comm]


theorem Conjectures.Goldbach.Hpz27vRepairIslands : (by
  classical
  exact
    ∀ (X : Finset ℕ) (T : Finset (Finset ℕ)),
      (∀ e ∈ T, e ⊆ X ∧ e.card ≤ 2) →
      let cost := fun U : Finset (Finset ℕ) => U.card + (X \ U.biUnion id).card
      ∀ (S : Finset ℕ) (B : Finset (Finset ℕ)), S ⊆ X →
      (∀ A ∈ B, A.Nonempty) → (∀ A ∈ B, ∀ D ∈ B, A ≠ D → Disjoint A D) →
      B.biUnion id = X \ S →
      (∀ e ∈ T, Disjoint e S → e.Nonempty → ∃ A ∈ B, e ⊆ A) →
      let O := B.filter (fun A => Odd A.card)
      ∀ U ⊆ T, X.card + O.card ≤ 2 * cost U + S.card) := by
  classical
  intro X T hT cost S B hSX hB hdis hpart hloc O U hUT
  let K := T.powerset.filter (fun W => cost W ≤ cost U)
  have hK : K.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUT, le_rfl⟩⟩
  obtain ⟨W, hW, hmin⟩ := K.exists_min_image Finset.card hK
  have hWT : W ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
  have hWcost : cost W ≤ cost U := (Finset.mem_filter.mp hW).2
  have hdel (e : Finset ℕ) (he : e ∈ W)
      (hsmall : (e \ (W.erase e).biUnion id).card ≤ 1) : False := by
    let V := W.erase e
    let C := V.biUnion id
    have hcov : W.biUnion id = e ∪ C := by
      conv_lhs => rw [← Finset.insert_erase he]
      rw [Finset.biUnion_insert]
      rfl
    have heX : e ⊆ X := (hT e (hWT he)).1
    have hcom : X \ C = (X \ W.biUnion id) ∪ (e \ C) := by
      ext i
      rw [hcov]
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx, hn⟩
        by_cases h : i ∈ e
        · exact Or.inr ⟨h, hn⟩
        · exact Or.inl ⟨hx, fun h' => h'.elim h hn⟩
      · rintro (⟨hx, hn⟩ | ⟨he', hn⟩)
        · exact ⟨hx, fun h => hn (Or.inr h)⟩
        · exact ⟨heX he', hn⟩
    have hd : Disjoint (X \ W.biUnion id) (e \ C) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp hi).2 (hcov.symm ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mp hj).1)
    have hcards : (X \ C).card = (X \ W.biUnion id).card + (e \ C).card := by
      rw [hcom, Finset.card_union_of_disjoint hd]
    have hVc : V.card + 1 = W.card := Finset.card_erase_add_one he
    have hVCost : cost V ≤ cost W := by
      change V.card + (X \ C).card ≤ W.card + (X \ W.biUnion id).card
      change (e \ C).card ≤ 1 at hsmall
      omega
    have hV : V ∈ K :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hWT),
        hVCost.trans hWcost⟩
    exact (Finset.card_erase_lt_of_mem he).not_ge (hmin _ hV)
  have hsize (e : Finset ℕ) (he : e ∈ W) : e.card = 2 := by
    have hle := (hT e (hWT he)).2
    by_contra hn
    exact hdel e he ((Finset.card_le_card Finset.sdiff_subset).trans (by omega))
  have hpair (e : Finset ℕ) (he : e ∈ W) (g : Finset ℕ) (hg : g ∈ W)
      (hng : e ≠ g) : Disjoint e g := by
    by_contra h
    obtain ⟨i, hie, hig⟩ := Finset.not_disjoint_iff.mp h
    have hiV : i ∈ (W.erase e).biUnion id :=
      Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hng.symm, hg⟩, hig⟩
    have hsub : e \ (W.erase e).biUnion id ⊆ e.erase i := by
      intro j hj
      obtain ⟨hje, hnj⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_erase.mpr ⟨fun h => hnj (h.symm ▸ hiV), hje⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hie, hsize e he] at hle
    exact hdel e he (hle.trans (by decide))
  let Ext := W.filter (fun e => ¬ Disjoint e S)
  let Inside (A : Finset ℕ) := W.filter (fun e => e ⊆ A)
  have hExtS : Ext.biUnion (fun e => e ∩ S) ⊆ S := by
    intro i hi
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_inter.mp he).2
  have hExtPair : (Ext : Set (Finset ℕ)).PairwiseDisjoint (fun e => e ∩ S) := by
    intro e he g hg hn
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.disjoint_left.mp
      (hpair e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1 hn))
      (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1
  have hExt : Ext.card ≤ S.card := by
    calc
      Ext.card = ∑ _e ∈ Ext, 1 := by simp
      _ ≤ ∑ e ∈ Ext, (e ∩ S).card := by
        apply Finset.sum_le_sum
        intro e he
        exact Finset.one_le_card.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp he).2)
      _ = (Ext.biUnion (fun e => e ∩ S)).card := (Finset.card_biUnion hExtPair).symm
      _ ≤ S.card := Finset.card_le_card hExtS
  have hIn (A : Finset ℕ) : 2 * (Inside A).card + (if Odd A.card then 1 else 0) ≤ A.card := by
    have hsub : (Inside A).biUnion id ⊆ A := by
      intro i hi
      obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp he).2 hie
    have hcp : ((Inside A).biUnion id).card = 2 * (Inside A).card :=
      islandTwice (Inside A) (fun e he => hsize e (Finset.mem_filter.mp he).1)
        (fun e he g hg hn => hpair e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1 hn)
    have hle := Finset.card_le_card hsub
    rw [hcp] at hle
    by_cases ho : Odd A.card
    · have hh := Nat.odd_iff.mp ho
      simp [ho]
      omega
    · simpa [ho] using hle
  have hWsplit : W.card ≤ Ext.card + ∑ A ∈ B, (Inside A).card := by
    have hs : W ⊆ Ext ∪ B.biUnion Inside := by
      intro e he
      by_cases hd : Disjoint e S
      · have hep := Finset.card_pos.mp (by rw [hsize e he]; decide : 0 < e.card)
        obtain ⟨A, hA, heA⟩ := hloc e (hWT he) hd hep
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨he, heA⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hd⟩)
    exact (Finset.card_le_card hs).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hBcard : (∑ A ∈ B, A.card) = (X \ S).card := by
    rw [← hpart]
    exact (Finset.card_biUnion (fun A hA D hD hn => hdis A hA D hD hn)).symm
  have hOcard : (∑ A ∈ B, (if Odd A.card then 1 else 0 : ℕ)) = O.card := by
    rw [← Finset.sum_filter]
    simp [O]
  have hI :
      2 * (∑ A ∈ B, (Inside A).card) + O.card ≤ (X \ S).card := by
    have hh := Finset.sum_le_sum (s := B) (fun A _ => hIn A)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hOcard, hBcard] at hh
    exact hh
  have hWcov : W.biUnion id ⊆ X := by
    intro i hi
    obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp hi
    exact (hT e (hWT he)).1 hie
  have hWcard : (W.biUnion id).card = 2 * W.card :=
    islandTwice W hsize (fun e he g hg hn => hpair e he g hg hn)
  have hE := Finset.card_sdiff_add_card_eq_card hWcov
  have hX := Finset.card_sdiff_add_card_eq_card hSX
  change W.card + (X \ W.biUnion id).card ≤ cost U at hWcost
  omega

