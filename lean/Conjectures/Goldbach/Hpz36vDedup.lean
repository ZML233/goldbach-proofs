import Mathlib

theorem Conjectures.Goldbach.Hpz36vDedup : (by
  classical
  exact
    ∀ (U : Finset ℕ) (F G : Finset (Finset ℕ)), F ⊆ G →
      let hit := fun (A : Finset (Finset ℕ)) (X : Finset ℕ) => ∀ E ∈ A, (X ∩ E).Nonempty
      let core := fun A : Finset (Finset ℕ) => U.powerset.filter (fun X : Finset ℕ =>
        hit A X ∧ ∀ Y ⊆ X, hit A Y → X = Y)
      ((core G).card : ℤ) =
        ∑ V ∈ (core F).powerset.erase ∅, (-1 : ℤ)^(V.card+1) *
          (((core G).filter (fun X => V.biUnion id ⊆ X)).card : ℤ)) := by
  classical
  intro U F G hFG hit core
  have hpow : ∀ (A : Finset (Finset ℕ)),
      (∑ V ∈ A.powerset, (-1 : ℤ) ^ V.card) = if A = ∅ then 1 else 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s has _ =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          have h0 : ∑ V ∈ s.powerset, ((-1 : ℤ) ^ V.card + (-1 : ℤ) ^ (insert a V).card) = 0 := by
            apply Finset.sum_eq_zero
            intro V hV
            have haV : a ∉ V := fun h => has (Finset.mem_powerset.mp hV h)
            rw [Finset.card_insert_of_notMem haV, pow_succ]
            ring
          rw [h0, if_neg (Finset.insert_ne_empty a s)]
        · intro V₁ hV₁ V₂ hV₂ heq
          have ha₁ : a ∉ V₁ := fun h => has (Finset.mem_powerset.mp hV₁ h)
          have ha₂ : a ∉ V₂ := fun h => has (Finset.mem_powerset.mp hV₂ h)
          have h1 := congrArg (fun S => S.erase a) heq
          simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
      · rw [Finset.disjoint_left]
        intro V hV₁ hV₂
        rcases Finset.mem_image.mp hV₂ with ⟨V', _, rfl⟩
        exact has (Finset.mem_powerset.mp hV₁ (Finset.mem_insert_self a V'))
  have hex_old : ∀ X ∈ core G, ∃ C ∈ core F, C ⊆ X := by
    intro X hX
    have hXU : X ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
    have hXhitG : hit G X := (Finset.mem_filter.mp hX).2.1
    have hXhitF : hit F X := fun E hEF => hXhitG E (hFG hEF)
    let S : Finset (Finset ℕ) := X.powerset.filter (fun Y => hit F Y)
    have hXS : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl X), hXhitF⟩
    rcases Finset.exists_min_image S Finset.card ⟨X, hXS⟩ with ⟨C, hCS, hCmin⟩
    have hCX : C ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hCS).1
    have hChitF : hit F C := (Finset.mem_filter.mp hCS).2
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hCX hXU), hChitF, ?_⟩, hCX⟩
    intro Y hYC hYhitF
    have hYS : Y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hYC hCX), hYhitF⟩
    exact Finset.eq_of_subset_of_card_le hYC (hCmin Y hYS) |> Eq.symm
  have hterm : ∀ V ∈ (core F).powerset.erase ∅,
      (-1 : ℤ) ^ (V.card + 1) * (((core G).filter (fun X => V.biUnion id ⊆ X)).card : ℤ) =
      ∑ X ∈ core G, if V.biUnion id ⊆ X then (-1 : ℤ) ^ (V.card + 1) else 0 := by
    intro V _
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hXeq : ∀ X ∈ core G,
      (∑ V ∈ (core F).powerset.erase ∅, if V.biUnion id ⊆ X then (-1 : ℤ) ^ (V.card + 1) else 0) = 1 := by
    intro X hX
    let AX : Finset (Finset ℕ) := (core F).filter (fun C => C ⊆ X)
    have hAXne : AX ≠ ∅ := by
      rcases hex_old X hX with ⟨C, hCF, hCX⟩
      exact Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨hCF, hCX⟩)
    have hfilt : ((core F).powerset.erase ∅).filter (fun V => V.biUnion id ⊆ X) = AX.powerset.erase ∅ := by
      ext V
      simp only [AX, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hVne, hVF⟩, hVsub⟩
        refine ⟨hVne, fun C hCV => Finset.mem_filter.mpr ⟨hVF hCV, ?_⟩⟩
        intro x hxC
        exact hVsub (Finset.mem_biUnion.mpr ⟨C, hCV, hxC⟩)
      · rintro ⟨hVne, hVAX⟩
        refine ⟨⟨hVne, fun C hCV => (Finset.mem_filter.mp (hVAX hCV)).1⟩, ?_⟩
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨C, hCV, hxC⟩
        exact (Finset.mem_filter.mp (hVAX hCV)).2 hxC
    rw [← Finset.sum_filter, hfilt]
    have hadd := Finset.add_sum_erase AX.powerset (fun V => (-1 : ℤ) ^ V.card)
      (Finset.mem_powerset.mpr (Finset.empty_subset AX))
    rw [hpow AX, if_neg hAXne, Finset.card_empty, pow_zero] at hadd
    have hneg : ∑ V ∈ AX.powerset.erase ∅, (-1 : ℤ) ^ (V.card + 1) =
        - ∑ V ∈ AX.powerset.erase ∅, (-1 : ℤ) ^ V.card := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro V _
      rw [pow_succ]
      ring
    linarith
  rw [Finset.sum_congr rfl hXeq, Finset.sum_const, nsmul_eq_mul, mul_one]
