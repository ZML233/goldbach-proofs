import Mathlib

theorem Conjectures.Goldbach.Hpz37vFalsecount : (by
  classical
  exact
    ∀ (H : Finset ℕ) (F J : Finset (Finset ℕ)) (k : ℕ),
      let ok := fun (L : Finset (Finset ℕ)) (X : Finset ℕ) => ∃ U ∈ L, U ⊆ X
      let c := fun (L : Finset (Finset ℕ)) (S : Finset ℕ) =>
        ∑ X ∈ S.powerset.filter (fun X => ok L X), (-1 : ℤ)^(S.card-X.card)
      (∀ X ⊆ H, ok J X → ok F X) →
      (((H.powersetCard k).filter (fun X => ok F X ∧ ¬ ok J X)).card : ℤ) =
        ∑ S ∈ H.powerset.filter (fun S => S.card ≤ k),
          (c F S - c J S) * (Nat.choose (H.card-S.card) (k-S.card) : ℤ)) := by
  classical
  intro H F J k ok c himp
  have hpow : ∀ (A : Finset ℕ), (∑ B ∈ A.powerset, (-1 : ℤ) ^ B.card) = if A = ∅ then 1 else 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s has _ =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          have h0 : ∑ B ∈ s.powerset, ((-1 : ℤ) ^ B.card + (-1 : ℤ) ^ (insert a B).card) = 0 := by
            apply Finset.sum_eq_zero
            intro B hB
            have haB : a ∉ B := fun h => has (Finset.mem_powerset.mp hB h)
            rw [Finset.card_insert_of_notMem haB, pow_succ]
            ring
          rw [h0, if_neg (Finset.insert_ne_empty a s)]
        · intro B₁ hB₁ B₂ hB₂ heq
          have ha₁ : a ∉ B₁ := fun h => has (Finset.mem_powerset.mp hB₁ h)
          have ha₂ : a ∉ B₂ := fun h => has (Finset.mem_powerset.mp hB₂ h)
          have h1 := congrArg (fun S => S.erase a) heq
          simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
      · rw [Finset.disjoint_left]
        intro B hB₁ hB₂
        rcases Finset.mem_image.mp hB₂ with ⟨B', _, rfl⟩
        exact has (Finset.mem_powerset.mp hB₁ (Finset.mem_insert_self a B'))
  have hmob : ∀ (L : Finset (Finset ℕ)) (X : Finset ℕ),
      (∑ S ∈ X.powerset, c L S) = if ok L X then 1 else 0 := by
    intro L X
    have h1 : ∀ S ∈ X.powerset,
        c L S = ∑ Y ∈ X.powerset, if Y ⊆ S ∧ ok L Y then (-1 : ℤ) ^ (S.card - Y.card) else 0 := by
      intro S hS
      have hSX : S ⊆ X := Finset.mem_powerset.mp hS
      dsimp only [c]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext Y
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => ⟨Finset.Subset.trans h.1 hSX, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ Y ∈ X.powerset,
        (∑ S ∈ X.powerset, if Y ⊆ S ∧ ok L Y then (-1 : ℤ) ^ (S.card - Y.card) else 0) =
        if Y = X ∧ ok L X then 1 else 0 := by
      intro Y hY
      have hYX : Y ⊆ X := Finset.mem_powerset.mp hY
      by_cases hokY : ok L Y
      · have hfilt : X.powerset.filter (fun S => Y ⊆ S ∧ ok L Y) = X.powerset.filter (fun S => Y ⊆ S) := by
          ext S; simp only [Finset.mem_filter, hokY, and_true]
        rw [← Finset.sum_filter, hfilt]
        have hbij : (∑ S ∈ X.powerset.filter (fun S => Y ⊆ S), (-1 : ℤ) ^ (S.card - Y.card)) =
            ∑ B ∈ (X \ Y).powerset, (-1 : ℤ) ^ B.card := by
          refine Finset.sum_bij (fun S _ => S \ Y) ?_ ?_ ?_ ?_
          · intro S hS
            rw [Finset.mem_filter, Finset.mem_powerset] at hS
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl Y)
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1 : Y ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
            have h2 : Y ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
            rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
          · intro B hB
            have hBXY : B ⊆ X \ Y := Finset.mem_powerset.mp hB
            have hdisj : Disjoint B Y := Finset.disjoint_left.mpr (fun a haB haY => (Finset.mem_sdiff.mp (hBXY haB)).2 haY)
            refine ⟨Y ∪ B, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.union_subset hYX (Finset.Subset.trans hBXY Finset.sdiff_subset), Finset.subset_union_left⟩
            · rw [Finset.union_sdiff_cancel_left hdisj.symm]
          · intro S hS
            have hYS : Y ⊆ S := (Finset.mem_filter.mp hS).2
            have hc := Finset.card_sdiff_add_card_eq_card hYS
            have heq : S.card - Y.card = (S \ Y).card := by omega
            rw [heq]
        rw [hbij, hpow (X \ Y)]
        by_cases hYXeq : Y = X
        · subst hYXeq
          rw [Finset.sdiff_self, if_pos rfl, if_pos ⟨rfl, hokY⟩]
        · have hne : X \ Y ≠ ∅ := fun hemp =>
            hYXeq (Finset.Subset.antisymm hYX (Finset.sdiff_eq_empty_iff_subset.mp hemp))
          rw [if_neg hne, if_neg (fun h => hYXeq h.1)]
      · have h0 : ∀ S ∈ X.powerset, (if Y ⊆ S ∧ ok L Y then (-1 : ℤ) ^ (S.card - Y.card) else 0) = 0 := by
          intro S _
          rw [if_neg (fun h => hokY h.2)]
        rw [Finset.sum_eq_zero h0]
        by_cases hYXeq : Y = X
        · subst hYXeq
          rw [if_neg (fun h => hokY h.2)]
        · rw [if_neg (fun h => hYXeq h.1)]
    rw [Finset.sum_congr rfl h2]
    have hXmem : X ∈ X.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl X)
    rw [← Finset.add_sum_erase X.powerset _ hXmem]
    have hrest : ∑ Y ∈ X.powerset.erase X, (if Y = X ∧ ok L X then (1 : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro Y hY
      rw [if_neg (fun h => Finset.ne_of_mem_erase hY h.1)]
    rw [hrest, add_zero]
    by_cases h : ok L X
    · rw [if_pos ⟨rfl, h⟩, if_pos h]
    · rw [if_neg (fun hc => h hc.2), if_neg h]
  have hsingle : ∀ (L : Finset (Finset ℕ)),
      (((H.powersetCard k).filter (fun X => ok L X)).card : ℤ) =
      ∑ S ∈ H.powerset.filter (fun S => S.card ≤ k),
        c L S * (Nat.choose (H.card - S.card) (k - S.card) : ℤ) := by
    intro L
    have hL1 : (((H.powersetCard k).filter (fun X => ok L X)).card : ℤ) =
        ∑ X ∈ H.powersetCard k, if ok L X then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro X _
      split_ifs <;> simp
    rw [hL1]
    have hL2 : ∀ X ∈ H.powersetCard k,
        (if ok L X then (1 : ℤ) else 0) =
        ∑ S ∈ H.powerset.filter (fun S => S.card ≤ k), if S ⊆ X then c L S else 0 := by
      intro X hX
      have hXH : X ⊆ H := (Finset.mem_powersetCard.mp hX).1
      have hXk : X.card = k := (Finset.mem_powersetCard.mp hX).2
      rw [← hmob L X, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro hSX
        exact ⟨⟨Finset.Subset.trans hSX hXH, hXk ▸ Finset.card_le_card hSX⟩, hSX⟩
      · intro h
        exact h.2
    rw [Finset.sum_congr rfl hL2, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S hS
    have hSH : S ⊆ H := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : ((H.powersetCard k).filter (fun X => S ⊆ X)).card =
        Nat.choose (H.card - S.card) (k - S.card) := by
      have hbij : ((H.powersetCard k).filter (fun X => S ⊆ X)).card =
          ((H \ S).powersetCard (k - S.card)).card := by
        refine Finset.card_bij (fun X _ => X \ S) ?_ ?_ ?_
        · intro X hX
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hX
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.sdiff_subset_sdiff hX.1.1 (Finset.Subset.refl S), ?_⟩
          have hc := Finset.card_sdiff_add_card_eq_card hX.2
          omega
        · intro X₁ hX₁ X₂ hX₂ heq
          have h1 : S ⊆ X₁ := (Finset.mem_filter.mp hX₁).2
          have h2 : S ⊆ X₂ := (Finset.mem_filter.mp hX₂).2
          rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
        · intro B hB
          rw [Finset.mem_powersetCard] at hB
          have hdisj : Disjoint S B := Finset.disjoint_left.mpr (fun a haS haB => (Finset.mem_sdiff.mp (hB.1 haB)).2 haS)
          refine ⟨S ∪ B, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.union_subset hSH (Finset.Subset.trans hB.1 Finset.sdiff_subset), ?_⟩, Finset.subset_union_left⟩
            rw [Finset.card_union_of_disjoint hdisj, hB.2]
            omega
          · rw [Finset.union_sdiff_cancel_left hdisj]
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hSH]
    exact_mod_cast hcard
  have hsub_sets : (H.powersetCard k).filter (fun X => ok J X) ⊆
      (H.powersetCard k).filter (fun X => ok F X) := by
    intro X hX
    rw [Finset.mem_filter] at hX ⊢
    exact ⟨hX.1, himp X (Finset.mem_powersetCard.mp hX.1).1 hX.2⟩
  have hdiff_eq : (H.powersetCard k).filter (fun X => ok F X ∧ ¬ ok J X) =
      (H.powersetCard k).filter (fun X => ok F X) \ (H.powersetCard k).filter (fun X => ok J X) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hX, hF, hJ⟩
      exact ⟨⟨hX, hF⟩, fun h => hJ h.2⟩
    · rintro ⟨⟨hX, hF⟩, hJ⟩
      exact ⟨hX, hF, fun h => hJ ⟨hX, h⟩⟩
  have hcard_diff : (((H.powersetCard k).filter (fun X => ok F X ∧ ¬ ok J X)).card : ℤ) =
      (((H.powersetCard k).filter (fun X => ok F X)).card : ℤ) -
      (((H.powersetCard k).filter (fun X => ok J X)).card : ℤ) := by
    rw [hdiff_eq]
    have hc : (((H.powersetCard k).filter (fun X => ok F X) \
        (H.powersetCard k).filter (fun X => ok J X)).card) +
        ((H.powersetCard k).filter (fun X => ok J X)).card =
        ((H.powersetCard k).filter (fun X => ok F X)).card :=
      Finset.card_sdiff_add_card_eq_card hsub_sets
    omega
  rw [hcard_diff, hsingle F, hsingle J, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  ring
