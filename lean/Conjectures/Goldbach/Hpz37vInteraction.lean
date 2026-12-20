import Mathlib

theorem Conjectures.Goldbach.Hpz37vInteraction : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (S : Finset ℕ),
      (∑ X ∈ S.powerset.filter (fun X => ∃ U ∈ F, U ⊆ X),
        (-1 : ℤ)^(S.card-X.card)) =
      ∑ L ∈ (F.powerset.erase ∅).filter (fun L => L.biUnion id = S),
        (-1 : ℤ)^(L.card+1)) := by
  classical
  intro F S
  have hpow : ∀ {α : Type} [DecidableEq α] (B : Finset α),
      (∑ A ∈ B.powerset, (-1 : ℤ) ^ A.card) = if B = ∅ then 1 else 0 := by
    intro α _ B
    induction B using Finset.induction_on with
    | empty => simp
    | @insert a s has _ =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          have h0 : ∑ A ∈ s.powerset, ((-1 : ℤ) ^ A.card + (-1 : ℤ) ^ (insert a A).card) = 0 := by
            refine Finset.sum_eq_zero (fun A hA => ?_)
            have haA : a ∉ A := fun h => has (Finset.mem_powerset.mp hA h)
            rw [Finset.card_insert_of_notMem haA, pow_succ]
            ring
          rw [h0, if_neg (Finset.insert_ne_empty a s)]
        · intro A1 hA1 A2 hA2 heq
          have ha1 : a ∉ A1 := fun h => has (Finset.mem_powerset.mp hA1 h)
          have ha2 : a ∉ A2 := fun h => has (Finset.mem_powerset.mp hA2 h)
          have h1 := congrArg (fun T => T.erase a) heq
          simpa only [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hT2
        exact has (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a A))
  have hpow_ne : ∀ {α : Type} [DecidableEq α] (B : Finset α),
      (∑ A ∈ B.powerset.erase ∅, (-1 : ℤ) ^ (A.card + 1)) = if B.Nonempty then 1 else 0 := by
    intro α _ B
    have h1 := Finset.add_sum_erase B.powerset (fun A => (-1 : ℤ) ^ A.card)
      (Finset.empty_mem_powerset B)
    rw [hpow B, Finset.card_empty, pow_zero] at h1
    have h2 : ∑ A ∈ B.powerset.erase ∅, (-1 : ℤ) ^ (A.card + 1) =
        -(∑ A ∈ B.powerset.erase ∅, (-1 : ℤ) ^ A.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [pow_succ]
      ring
    rw [h2]
    by_cases hB : B = ∅
    · rw [if_pos hB] at h1
      have hne : ¬ B.Nonempty := by rw [hB]; exact Finset.not_nonempty_empty
      rw [if_neg hne]
      linarith
    · rw [if_neg hB] at h1
      have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
      rw [if_pos hne]
      linarith
  have hstep1 : ∀ X : Finset ℕ,
      (if (∃ U ∈ F, U ⊆ X) then (-1 : ℤ) ^ (S.card - X.card) else 0) =
      ∑ L ∈ F.powerset.erase ∅, if L.biUnion id ⊆ X then (-1 : ℤ) ^ (L.card + 1) * (-1 : ℤ) ^ (S.card - X.card) else 0 := by
    intro X
    let FX : Finset (Finset ℕ) := F.filter (fun U => U ⊆ X)
    have hinner : (∑ L ∈ F.powerset.erase ∅, if L.biUnion id ⊆ X then (-1 : ℤ) ^ (L.card + 1) else 0) =
        ∑ L ∈ FX.powerset.erase ∅, (-1 : ℤ) ^ (L.card + 1) := by
      rw [← Finset.sum_filter]
      congr 1
      ext L
      simp only [FX, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hLne, hLF⟩, hbi⟩
        refine ⟨hLne, fun U hUL => Finset.mem_filter.mpr ⟨hLF hUL, ?_⟩⟩
        intro a haU
        exact hbi (Finset.mem_biUnion.mpr ⟨U, hUL, haU⟩)
      · rintro ⟨hLne, hLFX⟩
        refine ⟨⟨hLne, fun U hUL => (Finset.mem_filter.mp (hLFX hUL)).1⟩, ?_⟩
        intro a ha
        obtain ⟨U, hUL, haU⟩ := Finset.mem_biUnion.mp ha
        exact (Finset.mem_filter.mp (hLFX hUL)).2 haU
    have hmul : (∑ L ∈ F.powerset.erase ∅, if L.biUnion id ⊆ X then (-1 : ℤ) ^ (L.card + 1) * (-1 : ℤ) ^ (S.card - X.card) else 0) =
        (∑ L ∈ F.powerset.erase ∅, if L.biUnion id ⊆ X then (-1 : ℤ) ^ (L.card + 1) else 0) * (-1 : ℤ) ^ (S.card - X.card) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun L _ => ?_)
      split_ifs <;> ring
    rw [hmul, hinner, hpow_ne FX]
    have hne_iff : FX.Nonempty ↔ ∃ U ∈ F, U ⊆ X := by
      constructor
      · rintro ⟨U, hU⟩
        exact ⟨U, (Finset.mem_filter.mp hU).1, (Finset.mem_filter.mp hU).2⟩
      · rintro ⟨U, hUF, hUX⟩
        exact ⟨U, Finset.mem_filter.mpr ⟨hUF, hUX⟩⟩
    by_cases h : ∃ U ∈ F, U ⊆ X
    · rw [if_pos h, if_pos (hne_iff.mpr h), one_mul]
    · rw [if_neg h, if_neg (fun h' => h (hne_iff.mp h')), zero_mul]
  have hlhs : (∑ X ∈ S.powerset.filter (fun X => ∃ U ∈ F, U ⊆ X), (-1 : ℤ) ^ (S.card - X.card)) =
      ∑ L ∈ F.powerset.erase ∅, (-1 : ℤ) ^ (L.card + 1) *
        ∑ X ∈ S.powerset, if L.biUnion id ⊆ X then (-1 : ℤ) ^ (S.card - X.card) else 0 := by
    rw [Finset.sum_filter, Finset.sum_congr rfl (fun X _ => hstep1 X), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    split_ifs <;> ring
  rw [hlhs, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun L _ => ?_)
  let U : Finset ℕ := L.biUnion id
  by_cases hUS : U ⊆ S
  · have hbij : (∑ X ∈ S.powerset.filter (fun X => U ⊆ X), (-1 : ℤ) ^ (S.card - X.card)) =
        ∑ T ∈ (S \ U).powerset, (-1 : ℤ) ^ T.card := by
      refine Finset.sum_bij (fun X _ => S \ X) ?_ ?_ ?_ ?_
      · intro X hX
        have hXS : X ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
        have hUX : U ⊆ X := (Finset.mem_filter.mp hX).2
        refine Finset.mem_powerset.mpr (fun a ha => ?_)
        have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
        have haX : a ∉ X := (Finset.mem_sdiff.mp ha).2
        exact Finset.mem_sdiff.mpr ⟨haS, fun haU => haX (hUX haU)⟩
      · intro X1 hX1 X2 hX2 heq
        have h1 : X1 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hX1).1
        have h2 : X2 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hX2).1
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
      · intro T hT
        have hTSU : T ⊆ S \ U := Finset.mem_powerset.mp hT
        have hTS : T ⊆ S := Finset.Subset.trans hTSU Finset.sdiff_subset
        refine ⟨S \ T, ?_, Finset.sdiff_sdiff_eq_self hTS⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, fun a haU => ?_⟩
        exact Finset.mem_sdiff.mpr ⟨hUS haU, fun haT => (Finset.mem_sdiff.mp (hTSU haT)).2 haU⟩
      · intro X hX
        have hXS : X ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
        rw [Finset.card_sdiff_of_subset hXS]
    rw [← Finset.sum_filter]
    change (-1 : ℤ) ^ (L.card + 1) * (∑ X ∈ S.powerset.filter (fun X => U ⊆ X), (-1 : ℤ) ^ (S.card - X.card)) =
      if U = S then (-1 : ℤ) ^ (L.card + 1) else 0
    rw [hbij, hpow (S \ U)]
    by_cases hUeq : U = S
    · have h0 : S \ U = ∅ := by rw [hUeq, Finset.sdiff_self]
      rw [if_pos h0, if_pos hUeq, mul_one]
    · have h0 : S \ U ≠ ∅ := by
        intro hemp
        exact hUeq (Finset.Subset.antisymm hUS (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      rw [if_neg h0, if_neg hUeq, mul_zero]
  · have hUneq : U ≠ S := fun h => hUS (by rw [h])
    have hzero : (∑ X ∈ S.powerset, if U ⊆ X then (-1 : ℤ) ^ (S.card - X.card) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun X hX => ?_)
      have hXS : X ⊆ S := Finset.mem_powerset.mp hX
      have hnot : ¬ U ⊆ X := fun hUX => hUS (Finset.Subset.trans hUX hXS)
      rw [if_neg hnot]
    change (-1 : ℤ) ^ (L.card + 1) * (∑ X ∈ S.powerset, if U ⊆ X then (-1 : ℤ) ^ (S.card - X.card) else 0) =
      if U = S then (-1 : ℤ) ^ (L.card + 1) else 0
    rw [hzero, mul_zero, if_neg hUneq]
