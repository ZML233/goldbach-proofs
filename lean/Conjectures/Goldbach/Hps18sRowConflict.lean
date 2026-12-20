import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.Hps18sRowConflict : (by
  classical
  exact
    ∀ (T J : Finset ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ),
      let W := fun (F : Finset ℕ) (j : ℕ) => ∑ i ∈ F, a i j
      let ok := fun F : Finset ℕ => ∀ j ∈ J, W F j ≤ b j

      ¬ ok T →
      ∃ F ⊆ T, ∃ j ∈ J, ∃ p : ℕ, b j < W F j ∧
        (∀ G ⊆ T, G.card < F.card → ok G) ∧
        (∀ G ⊆ T, G.card = F.card → ∀ k ∈ J, W G k + b j ≤ W F j + b k) ∧
        (∀ i ∈ F, ∀ h ∈ T, h ∉ F → a h j ≤ p ∧ p ≤ a i j) ∧
        W F j = p * F.card + ∑ i ∈ T, (a i j - p)) := by
  classical
  intro T J a b
  let W : Finset ℕ → ℕ → ℕ := fun F j => ∑ i ∈ F, a i j
  let ok : Finset ℕ → Prop := fun F => ∀ j ∈ J, W F j ≤ b j
  change ¬ ok T →
    ∃ F ⊆ T, ∃ j ∈ J, ∃ p : ℕ, b j < W F j ∧
      (∀ G ⊆ T, G.card < F.card → ok G) ∧
      (∀ G ⊆ T, G.card = F.card → ∀ k ∈ J, W G k + b j ≤ W F j + b k) ∧
      (∀ i ∈ F, ∀ h ∈ T, h ∉ F → a h j ≤ p ∧ p ≤ a i j) ∧
      W F j = p * F.card + ∑ i ∈ T, (a i j - p)
  intro hnotok
  have hTinf : ∃ j ∈ J, b j < W T j := by
    by_contra h
    apply hnotok
    intro j hj
    by_contra hgt
    exact h ⟨j, hj, by omega⟩
  let Inf : Finset (Finset ℕ) :=
    T.powerset.filter (fun F => ∃ j ∈ J, b j < W F j)
  have hTInf : T ∈ Inf := by
    dsimp only [Inf]
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.refl T, hTinf⟩
  have hInfNe : Inf.Nonempty := ⟨T, hTInf⟩
  obtain ⟨F0, hF0Inf, hF0min⟩ :=
    Finset.exists_min_image Inf (fun F => F.card) hInfNe
  let d : ℕ := F0.card
  let InfD : Finset (Finset ℕ) := Inf.filter (fun F => F.card = d)
  have hF0InfD : F0 ∈ InfD := by
    dsimp only [InfD]
    rw [Finset.mem_filter]
    exact ⟨hF0Inf, rfl⟩
  let Pairs : Finset (Finset ℕ × ℕ) :=
    (InfD.product J).filter (fun p => b p.2 < W p.1 p.2)
  have hPairsNe : Pairs.Nonempty := by
    have hF0' := Finset.mem_filter.mp hF0Inf
    have hwit := hF0'.2
    obtain ⟨j0, hj0J, hj0⟩ := hwit
    refine ⟨(F0, j0), ?_⟩
    dsimp only [Pairs]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨hF0InfD, hj0J⟩, hj0⟩
  obtain ⟨pair, hpairMem, hpairMax⟩ :=
    Finset.exists_max_image Pairs (fun q => W q.1 q.2 - b q.2) hPairsNe
  obtain ⟨F, j⟩ := pair
  have hpairMem' : (F, j) ∈ Pairs := hpairMem
  have hpairParts := Finset.mem_filter.mp hpairMem'
  have hpairProd := Finset.mem_product.mp hpairParts.1
  have hFInfD : F ∈ InfD := hpairProd.1
  have hjJ : j ∈ J := hpairProd.2
  have hbjFj : b j < W F j := hpairParts.2
  have hFInf : F ∈ Inf := (Finset.mem_filter.mp hFInfD).1
  have hFcardd : F.card = F0.card := (Finset.mem_filter.mp hFInfD).2
  have hFInfParts := Finset.mem_filter.mp hFInf
  have hFT : F ⊆ T := Finset.mem_powerset.mp hFInfParts.1
  have hsmall_ok : ∀ G ⊆ T, G.card < F.card → ok G := by
    intro G hGT hGcard
    by_contra hGok
    have hGinf : ∃ k ∈ J, b k < W G k := by
      by_contra h
      apply hGok
      intro k hk
      by_contra hgt
      exact h ⟨k, hk, by omega⟩
    have hGmem : G ∈ Inf := by
      dsimp only [Inf]
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hGT, hGinf⟩
    have hmin := hF0min G hGmem
    omega
  have hmax_excess : ∀ G ⊆ T, G.card = F.card → ∀ k ∈ J, b k < W G k →
      W G k - b k ≤ W F j - b j := by
    intro G hGT hGcard k hkJ hbk
    have hGinf : G ∈ Inf := by
      dsimp only [Inf]
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hGT, ⟨k, hkJ, hbk⟩⟩
    have hGInfD : G ∈ InfD := by
      dsimp only [InfD]
      rw [Finset.mem_filter]
      exact ⟨hGinf, by rw [hGcard, hFcardd]⟩
    have hmem : (G, k) ∈ Pairs := by
      dsimp only [Pairs]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hGInfD, hkJ⟩, hbk⟩
    have hle := hpairMax (G, k) hmem
    simpa only [Prod.fst, Prod.snd] using hle
  have hG_order : ∀ i ∈ F, ∀ h ∈ T, h ∉ F → a h j ≤ a i j := by
    intro i hiF h hT hnotF
    by_contra hle
    have hlt : a i j < a h j := by omega
    let F' : Finset ℕ := insert h (F.erase i)
    have hhnotErase : h ∉ F.erase i := by
      intro hmem
      exact hnotF (Finset.mem_of_mem_erase hmem)
    have hF'subT : F' ⊆ T := by
      intro y hy
      simp only [F', Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hT
      · exact hFT (Finset.mem_of_mem_erase hy)
    have hF'card : F'.card = F.card := by
      dsimp only [F']
      rw [Finset.card_insert_of_notMem hhnotErase, Finset.card_erase_of_mem hiF]
      have hpos : 0 < F.card := Finset.card_pos.mpr ⟨i, hiF⟩
      omega
    have hErase := Finset.sum_erase_add F (fun k => a k j) hiF
    have hIns : W F' j = a h j + ∑ k ∈ F.erase i, a k j := by
      dsimp only [W, F']
      rw [Finset.sum_insert hhnotErase]
    have hWF' : W F j < W F' j := by
      change (∑ k ∈ F, a k j) < W F' j
      rw [hIns, ← hErase]
      omega
    have hbj : b j < W F' j := by omega
    have hF'Inf : F' ∈ Inf := by
      dsimp only [Inf]
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hF'subT, ⟨j, hjJ, hbj⟩⟩
    have hF'InfD : F' ∈ InfD := by
      dsimp only [InfD]
      rw [Finset.mem_filter]
      exact ⟨hF'Inf, by rw [hF'card, hFcardd]⟩
    have hmem : (F', j) ∈ Pairs := by
      dsimp only [Pairs]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hF'InfD, hjJ⟩, hbj⟩
    have hlemax : W F' j - b j ≤ W F j - b j := by
      have h := hpairMax (F', j) hmem
      simpa only [Prod.fst, Prod.snd] using h
    omega
  have hFne : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hbjFj
    dsimp only [W] at hbjFj
    simp at hbjFj
  obtain ⟨i0, hi0F, hmin⟩ :=
    Finset.exists_min_image F (fun i => a i j) hFne
  let p : ℕ := a i0 j
  have hple : ∀ i ∈ F, p ≤ a i j := by
    intro i hi
    exact hmin i hi
  have hpge : ∀ h ∈ T, h ∉ F → a h j ≤ p := by
    intro h hT hnotF
    exact hG_order i0 hi0F h hT hnotF
  refine ⟨F, hFT, j, hjJ, p, hbjFj, hsmall_ok, ?_, ?_, ?_⟩
  · intro G hGT hGcard k hkJ
    by_cases hbk : b k < W G k
    · have h := hmax_excess G hGT hGcard k hkJ hbk
      omega
    · have hle : W G k ≤ b k := by omega
      omega
  · intro i hi h hT hnotF
    exact ⟨hpge h hT hnotF, hple i hi⟩
  · have hsumT : (∑ i ∈ T, (a i j - p)) =
        (∑ i ∈ F, (a i j - p)) + ∑ i ∈ T \ F, (a i j - p) := by
      have hunion : F ∪ (T \ F) = T := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hxF | ⟨hxT, _⟩)
          · exact hFT hxF
          · exact hxT
        · intro hx
          by_cases hxF : x ∈ F
          · exact Or.inl hxF
          · exact Or.inr ⟨hx, hxF⟩
      have hdisj : Disjoint F (T \ F) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 hx1
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj]
    have hsumUn : (∑ i ∈ T \ F, (a i j - p)) = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      have hhParts := Finset.mem_sdiff.mp hh
      have := hpge h hhParts.1 hhParts.2
      omega
    have hsumF : p * F.card + ∑ i ∈ F, (a i j - p) = ∑ i ∈ F, a i j := by
      have hterm : ∀ i ∈ F, p + (a i j - p) = a i j := by
        intro i hi
        have := hple i hi
        omega
      calc
        p * F.card + ∑ i ∈ F, (a i j - p)
            = (∑ i ∈ F, p) + ∑ i ∈ F, (a i j - p) := by
              rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ = ∑ i ∈ F, (p + (a i j - p)) := by
              rw [Finset.sum_add_distrib]
        _ = ∑ i ∈ F, a i j := Finset.sum_congr rfl hterm
    rw [hsumT, hsumUn, add_zero]
    dsimp only [W]
    exact hsumF.symm

