import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LowTripleLeave : (by
    classical
    exact
      ∀ X T : Finset (Fin 21), X.card = 19 → T ⊆ X → T.card = 3 →
        ∀ P : Finset (Finset (Fin 21)), (∀ B ∈ P, B ⊆ X ∧ B.card = 5) →
        (P.filter (fun B => T ⊆ B)).card ≤ 6 →
        let L := (X.powersetCard 4).filter (fun Q => ∀ B ∈ P, ¬ Q ⊆ B)
        4 ≤ (L.filter (fun Q => T ⊆ Q)).card) := by
  classical
  dsimp only
  intro X T hX hTX hT P hP hPT
  let PT := P.filter (fun B => T ⊆ B)
  let U := PT.biUnion (fun B => B \ T)
  let R := (X \ T) \ U
  have hXT_card : (X \ T).card = 16 := by
    have h1 : ((X \ T) ∪ T).card = (X \ T).card + T.card :=
      Finset.card_union_of_disjoint Finset.sdiff_disjoint
    rw [Finset.sdiff_union_of_subset hTX, hX, hT] at h1
    omega
  have hBT_card : ∀ B ∈ PT, (B \ T).card = 2 := by
    intro B hB
    obtain ⟨hBP, hTB⟩ := Finset.mem_filter.mp hB
    have hB5 : B.card = 5 := (hP B hBP).2
    have h1 : ((B \ T) ∪ T).card = (B \ T).card + T.card :=
      Finset.card_union_of_disjoint Finset.sdiff_disjoint
    rw [Finset.sdiff_union_of_subset hTB, hB5, hT] at h1
    omega
  have hU_card : U.card ≤ 12 := by
    have h1 : U.card ≤ ∑ B ∈ PT, (B \ T).card := Finset.card_biUnion_le
    have h2 : (∑ B ∈ PT, (B \ T).card) = ∑ _B ∈ PT, 2 :=
      Finset.sum_congr rfl (fun B hB => hBT_card B hB)
    rw [h2, Finset.sum_const, smul_eq_mul] at h1
    have hPT' : PT.card ≤ 6 := hPT
    omega
  have hR_card : 4 ≤ R.card := by
    have hsub : X \ T ⊆ R ∪ U := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Finset.mem_union_right _ hxU
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
    have h1 : (X \ T).card ≤ (R ∪ U).card := Finset.card_le_card hsub
    have h2 : (R ∪ U).card ≤ R.card + U.card := Finset.card_union_le R U
    omega
  have hinj : Set.InjOn (fun x : Fin 21 => insert x T) (R : Set (Fin 21)) := by
    intro x hx y _hy hxy
    have hxT : x ∉ T := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
    have hxy' : insert x T = insert y T := hxy
    have hx_mem : x ∈ insert y T := by
      rw [← hxy']
      exact Finset.mem_insert_self x T
    rcases Finset.mem_insert.mp hx_mem with hEq | hInT
    · exact hEq
    · exact (hxT hInT).elim
  have himg_sub : R.image (fun x => insert x T) ⊆
      (((X.powersetCard 4).filter (fun Q => ∀ B ∈ P, ¬ Q ⊆ B)).filter (fun Q => T ⊆ Q)) := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨x, hxR, rfl⟩
    obtain ⟨hxXT, hxU⟩ := Finset.mem_sdiff.mp hxR
    obtain ⟨hxX, hxT⟩ := Finset.mem_sdiff.mp hxXT
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.subset_insert x T⟩
    · refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hxX, hTX⟩, ?_⟩
      simp [hxT, hT]
    · intro B hBP hsub
      have hxB : x ∈ B := hsub (Finset.mem_insert_self x T)
      have hTB : T ⊆ B := (Finset.subset_insert x T).trans hsub
      apply hxU
      exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hBP, hTB⟩,
        Finset.mem_sdiff.mpr ⟨hxB, hxT⟩⟩
  have hcard_img : (R.image (fun x => insert x T)).card = R.card :=
    Finset.card_image_of_injOn hinj
  have hle : (R.image (fun x => insert x T)).card ≤
      (((X.powersetCard 4).filter (fun Q => ∀ B ∈ P, ¬ Q ⊆ B)).filter (fun Q => T ⊆ Q)).card :=
    Finset.card_le_card himg_sub
  omega
