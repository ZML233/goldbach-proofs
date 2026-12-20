import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat

private lemma scd_partition :
    ∀ U : Finset ℕ,
      let n := U.card
      ∃ D : Finset (Finset (Finset ℕ)),
        (∀ C ∈ D, C.Nonempty ∧ C ⊆ U.powerset ∧
          (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) ∧
          ∃ a : ℕ, 2 * a ≤ n ∧ C.image Finset.card = Finset.Icc a (n - a)) ∧
        (∀ A ∈ U.powerset, ∃! C, C ∈ D ∧ A ∈ C) := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨{{∅}}, ?_, ?_⟩
    · intro C hC
      rw [Finset.mem_singleton] at hC
      subst hC
      refine ⟨⟨∅, Finset.mem_singleton_self _⟩, ?_, ?_, 0, by simp, ?_⟩
      · intro A hA
        rw [Finset.mem_singleton] at hA
        subst hA
        simp
      · intro A hA B hB
        rw [Finset.mem_singleton] at hA hB
        subst hA; subst hB
        exact Or.inl (Finset.Subset.refl _)
      · ext k
        simp
    · intro A hA
      rw [Finset.mem_powerset, Finset.subset_empty] at hA
      subst hA
      refine ⟨{∅}, ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩, ?_⟩
      intro C hC
      exact Finset.mem_singleton.mp hC.1
  | @insert x U' hx ih =>
    obtain ⟨D', hD'_props, hD'_part⟩ := ih
    set n' : ℕ := U'.card
    have hn : (insert x U').card = n' + 1 := Finset.card_insert_of_notMem hx
    have htop_ex : ∀ C : Finset (Finset ℕ), C ∈ D' →
        ∃ M ∈ C, ∀ A ∈ C, A ⊆ M := by
      intro C hC
      rcases hD'_props C hC with ⟨hCne, _, hchain, _⟩
      obtain ⟨M, hMC, hMmax⟩ := Finset.exists_max_image C Finset.card hCne
      refine ⟨M, hMC, ?_⟩
      intro A hAC
      rcases hchain A hAC M hMC with hsub | hsub
      · exact hsub
      · have hle : A.card ≤ M.card := hMmax A hAC
        have heq : M = A := Finset.eq_of_subset_of_card_le hsub hle
        rw [heq]
    let topOf : Finset (Finset ℕ) → Finset ℕ := fun C =>
      if h : C ∈ D' then Classical.choose (htop_ex C h) else ∅
    have htop_mem : ∀ C ∈ D', topOf C ∈ C := by
      intro C hC
      dsimp only [topOf]
      simp only [hC, ↓reduceDIte]
      exact (Classical.choose_spec (htop_ex C hC)).1
    have htop_sub : ∀ C ∈ D', ∀ A ∈ C, A ⊆ topOf C := by
      intro C hC
      dsimp only [topOf]
      simp only [hC, ↓reduceDIte]
      exact (Classical.choose_spec (htop_ex C hC)).2
    have htop_card : ∀ C ∈ D', ∀ a : ℕ, 2 * a ≤ n' → C.image Finset.card = Finset.Icc a (n' - a) →
        (topOf C).card = n' - a := by
      intro C hC a ha himg
      have hmem : (topOf C).card ∈ Finset.Icc a (n' - a) := by
        rw [← himg]
        exact Finset.mem_image.mpr ⟨topOf C, htop_mem C hC, rfl⟩
      have hle : (topOf C).card ≤ n' - a := (Finset.mem_Icc.mp hmem).2
      have hmem2 : n' - a ∈ C.image Finset.card := by
        rw [himg]
        exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      obtain ⟨B, hBC, hBcard⟩ := Finset.mem_image.mp hmem2
      have hBsub : B ⊆ topOf C := htop_sub C hC B hBC
      have hB_le : B.card ≤ (topOf C).card := Finset.card_le_card hBsub
      omega
    have hx_not_mem_C : ∀ C ∈ D', ∀ A ∈ C, x ∉ A := by
      intro C hC A hAC
      have hAsub : A ⊆ U' := Finset.mem_powerset.mp ((hD'_props C hC).2.1 hAC)
      exact fun hxA => hx (hAsub hxA)
    let C1 : Finset (Finset ℕ) → Finset (Finset ℕ) := fun C =>
      insert (insert x (topOf C)) C
    let C2 : Finset (Finset ℕ) → Finset (Finset ℕ) := fun C =>
      (C.erase (topOf C)).image (insert x)
    let D1 : Finset (Finset (Finset ℕ)) := D'.image C1
    let D2 : Finset (Finset (Finset ℕ)) := (D'.filter (fun C => 2 ≤ C.card)).image C2
    let D : Finset (Finset (Finset ℕ)) := D1 ∪ D2
    have hC1_has_no_x : ∀ C ∈ D', ∀ A ∈ C1 C, x ∉ A ↔ A ∈ C := by
      intro C hC A hA
      rcases Finset.mem_insert.mp hA with rfl | hAC
      · simp only [Finset.mem_insert_self, not_true_eq_false, false_iff]
        exact fun hmem => hx_not_mem_C C hC _ hmem (Finset.mem_insert_self x _)
      · exact ⟨fun _ => hAC, fun _ => hx_not_mem_C C hC A hAC⟩
    have hC2_has_x : ∀ C ∈ D', ∀ A ∈ C2 C, x ∈ A := by
      intro C _ A hA
      rcases Finset.mem_image.mp hA with ⟨B, _, rfl⟩
      exact Finset.mem_insert_self x B
    have hC1_only_x : ∀ C ∈ D', ∀ A ∈ C1 C, x ∈ A → A = insert x (topOf C) := by
      intro C hC A hA hxA
      rcases Finset.mem_insert.mp hA with rfl | hAC
      · rfl
      · exact False.elim (hx_not_mem_C C hC A hAC hxA)
    have hC1_inj : ∀ C ∈ D', ∀ C' ∈ D', C1 C = C1 C' → C = C' := by
      intro C hC C' hC' heq
      have hM : topOf C ∈ C := htop_mem C hC
      have hM1 : topOf C ∈ C1 C := Finset.mem_insert_of_mem hM
      rw [heq] at hM1
      have hM' : topOf C ∈ C' := (hC1_has_no_x C' hC' (topOf C) hM1).mp (hx_not_mem_C C hC _ hM)
      have hM_sub : topOf C ∈ U'.powerset := (hD'_props C hC).2.1 hM
      obtain ⟨C0, _, huniq⟩ := hD'_part (topOf C) hM_sub
      exact (huniq C ⟨hC, hM⟩).trans (huniq C' ⟨hC', hM'⟩).symm
    have hC2_inj : ∀ C ∈ D', 2 ≤ C.card → ∀ C' ∈ D', C2 C = C2 C' → C = C' := by
      intro C hC hC2 C' hC' heq
      have hne : (C.erase (topOf C)).Nonempty := by
        have hc := Finset.card_erase_of_mem (htop_mem C hC)
        exact Finset.card_pos.mp (by omega)
      obtain ⟨B, hBer⟩ := hne
      have hBC : B ∈ C := Finset.mem_of_mem_erase hBer
      have hBx : insert x B ∈ C2 C := Finset.mem_image.mpr ⟨B, hBer, rfl⟩
      rw [heq] at hBx
      rcases Finset.mem_image.mp hBx with ⟨B', hB'er, hBeq⟩
      have hB'C' : B' ∈ C' := Finset.mem_of_mem_erase hB'er
      have hBB' : B = B' := by
        have hxB : x ∉ B := hx_not_mem_C C hC B hBC
        have hxB' : x ∉ B' := hx_not_mem_C C' hC' B' hB'C'
        have her := congrArg (fun S => S.erase x) hBeq
        rw [Finset.erase_insert hxB, Finset.erase_insert hxB'] at her
        exact her.symm
      subst hBB'
      have hB_sub : B ∈ U'.powerset := (hD'_props C hC).2.1 hBC
      obtain ⟨C0, _, huniq⟩ := hD'_part B hB_sub
      exact (huniq C ⟨hC, hBC⟩).trans (huniq C' ⟨hC', hB'C'⟩).symm
    have hC1_ne_C2 : ∀ C ∈ D', ∀ C' ∈ D', C1 C ≠ C2 C' := by
      intro C hC C' hC' heq
      have hM : topOf C ∈ C1 C := Finset.mem_insert_of_mem (htop_mem C hC)
      rw [heq] at hM
      exact hx_not_mem_C C hC (topOf C) (htop_mem C hC) (hC2_has_x C' hC' _ hM)
    refine ⟨D, ?_, ?_⟩
    · intro K hK
      rcases Finset.mem_union.mp hK with hK1 | hK2
      · rcases Finset.mem_image.mp hK1 with ⟨C, hC, rfl⟩
        rcases hD'_props C hC with ⟨hCne, hCsub, hCchain, a, ha, hCimg⟩
        have hMcard : (topOf C).card = n' - a := htop_card C hC a ha hCimg
        have hxM : x ∉ topOf C := hx_not_mem_C C hC _ (htop_mem C hC)
        have hMx_card : (insert x (topOf C)).card = n' - a + 1 := by
          rw [Finset.card_insert_of_notMem hxM, hMcard]
        refine ⟨⟨insert x (topOf C), Finset.mem_insert_self _ _⟩, ?_, ?_, a, by omega, ?_⟩
        · intro A hA
          rcases Finset.mem_insert.mp hA with rfl | hAC
          · have hMsub : topOf C ⊆ U' := Finset.mem_powerset.mp (hCsub (htop_mem C hC))
            exact Finset.mem_powerset.mpr (Finset.insert_subset_insert x hMsub)
          · have hAsub : A ⊆ U' := Finset.mem_powerset.mp (hCsub hAC)
            exact Finset.mem_powerset.mpr (Finset.Subset.trans hAsub (Finset.subset_insert x U'))
        · intro A hA B hB
          rcases Finset.mem_insert.mp hA with rfl | hAC <;>
            rcases Finset.mem_insert.mp hB with rfl | hBC
          · exact Or.inl (Finset.Subset.refl _)
          · exact Or.inr (Finset.Subset.trans (htop_sub C hC B hBC) (Finset.subset_insert x _))
          · exact Or.inl (Finset.Subset.trans (htop_sub C hC A hAC) (Finset.subset_insert x _))
          · exact hCchain A hAC B hBC
        · rw [Finset.image_insert, hCimg, hMx_card, hn]
          ext k
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
      · rcases Finset.mem_image.mp hK2 with ⟨C, hCf, rfl⟩
        have hC : C ∈ D' := (Finset.mem_filter.mp hCf).1
        have hCcard2 : 2 ≤ C.card := (Finset.mem_filter.mp hCf).2
        rcases hD'_props C hC with ⟨hCne, hCsub, hCchain, a, ha, hCimg⟩
        have hMcard : (topOf C).card = n' - a := htop_card C hC a ha hCimg
        have hcer_ne : (C.erase (topOf C)).Nonempty := by
          have hc := Finset.card_erase_of_mem (htop_mem C hC)
          exact Finset.card_pos.mp (by omega)
        have hcard_inj : Set.InjOn Finset.card (C : Set (Finset ℕ)) := by
          intro A hA B hB hcard
          rcases hCchain A hA B hB with hsub | hsub
          · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
        have hC_card_eq : C.card = n' - 2 * a + 1 := by
          have h1 : (C.image Finset.card).card = C.card := Finset.card_image_of_injOn hcard_inj
          rw [hCimg, Nat.card_Icc] at h1
          omega
        have ha1 : 2 * (a + 1) ≤ n' + 1 := by omega
        refine ⟨hcer_ne.image _, ?_, ?_, a + 1, by omega, ?_⟩
        · intro A hA
          rcases Finset.mem_image.mp hA with ⟨B, hBer, rfl⟩
          have hBsub : B ⊆ U' := Finset.mem_powerset.mp (hCsub (Finset.mem_of_mem_erase hBer))
          exact Finset.mem_powerset.mpr (Finset.insert_subset_insert x hBsub)
        · intro A hA B hB
          rcases Finset.mem_image.mp hA with ⟨A', hA'er, rfl⟩
          rcases Finset.mem_image.mp hB with ⟨B', hB'er, rfl⟩
          rcases hCchain A' (Finset.mem_of_mem_erase hA'er) B' (Finset.mem_of_mem_erase hB'er) with hsub | hsub
          · exact Or.inl (Finset.insert_subset_insert x hsub)
          · exact Or.inr (Finset.insert_subset_insert x hsub)
        · ext k
          simp only [C2, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc, hn]
          constructor
          · rintro ⟨_, ⟨B, ⟨hBne, hBC⟩, rfl⟩, rfl⟩
            have hxB : x ∉ B := hx_not_mem_C C hC B hBC
            rw [Finset.card_insert_of_notMem hxB]
            have hBmem : B.card ∈ Finset.Icc a (n' - a) := by
              rw [← hCimg]
              exact Finset.mem_image.mpr ⟨B, hBC, rfl⟩
            have hBne_card : B.card ≠ n' - a := by
              intro hEq
              apply hBne
              exact hcard_inj hBC (htop_mem C hC) (hEq.trans hMcard.symm)
            rcases Finset.mem_Icc.mp hBmem with ⟨h1, h2⟩
            omega
          · rintro ⟨hk1, hk2⟩
            have hk1' : k - 1 ∈ Finset.Icc a (n' - a) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            rw [← hCimg] at hk1'
            obtain ⟨B, hBC, hBcard⟩ := Finset.mem_image.mp hk1'
            have hBne : B ≠ topOf C := by
              intro heq
              rw [heq, hMcard] at hBcard
              omega
            have hxB : x ∉ B := hx_not_mem_C C hC B hBC
            refine ⟨insert x B, ⟨B, ⟨hBne, hBC⟩, rfl⟩, ?_⟩
            rw [Finset.card_insert_of_notMem hxB]
            omega
    · intro A hA
      have hAsub : A ⊆ insert x U' := Finset.mem_powerset.mp hA
      by_cases hxA : x ∈ A
      · set A' : Finset ℕ := A.erase x
        have hA'sub : A' ∈ U'.powerset := by
          rw [Finset.mem_powerset]
          intro y hy
          have hne : y ≠ x := (Finset.mem_erase.mp hy).1
          have hyA : y ∈ A := Finset.mem_of_mem_erase hy
          rcases Finset.mem_insert.mp (hAsub hyA) with rfl | hyU'
          · exact False.elim (hne rfl)
          · exact hyU'
        obtain ⟨C, ⟨hCD', hA'C⟩, hCuniq⟩ := hD'_part A' hA'sub
        have hA_eq : insert x A' = A := Finset.insert_erase hxA
        by_cases htop : A' = topOf C
        · refine ⟨C1 C, ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨C, hCD', rfl⟩), ?_⟩, ?_⟩
          · rw [← hA_eq, htop]
            exact Finset.mem_insert_self _ _
          · rintro K ⟨hKD, hAK⟩
            rcases Finset.mem_union.mp hKD with hK1 | hK2
            · rcases Finset.mem_image.mp hK1 with ⟨C', hC'D', rfl⟩
              have hAeq' : A = insert x (topOf C') := hC1_only_x C' hC'D' A hAK hxA
              have hA'eq : A' = topOf C' := by
                have hxM' : x ∉ topOf C' := hx_not_mem_C C' hC'D' _ (htop_mem C' hC'D')
                have her := congrArg (fun S => S.erase x) hAeq'
                rw [Finset.erase_insert hxM'] at her
                exact her
              have hC'eq : C' = C := hCuniq C' ⟨hC'D', hA'eq.symm ▸ htop_mem C' hC'D'⟩
              rw [hC'eq]
            · rcases Finset.mem_image.mp hK2 with ⟨C', hC'f, rfl⟩
              have hC'D' : C' ∈ D' := (Finset.mem_filter.mp hC'f).1
              rcases Finset.mem_image.mp hAK with ⟨B, hBer, hBeq⟩
              have hBC' : B ∈ C' := Finset.mem_of_mem_erase hBer
              have hBne : B ≠ topOf C' := (Finset.mem_erase.mp hBer).1
              have hA'eq : A' = B := by
                have hxB : x ∉ B := hx_not_mem_C C' hC'D' B hBC'
                have her := congrArg (fun S => S.erase x) hBeq
                rw [Finset.erase_insert hxB] at her
                exact her.symm
              have hC'eq : C' = C := hCuniq C' ⟨hC'D', hA'eq ▸ hBC'⟩
              subst hC'eq
              exact False.elim (hBne (hA'eq.symm.trans htop))
        · have hCcard2 : 2 ≤ C.card := by
            have hne : A' ≠ topOf C := htop
            have hsub : {A', topOf C} ⊆ C := by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy2
              · exact hA'C
              · rw [Finset.mem_singleton] at hy2; subst hy2; exact htop_mem C hCD'
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at h1
            exact h1
          have hCf : C ∈ D'.filter (fun C => 2 ≤ C.card) := Finset.mem_filter.mpr ⟨hCD', hCcard2⟩
          refine ⟨C2 C, ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C, hCf, rfl⟩), ?_⟩, ?_⟩
          · rw [← hA_eq]
            exact Finset.mem_image.mpr ⟨A', Finset.mem_erase.mpr ⟨htop, hA'C⟩, rfl⟩
          · rintro K ⟨hKD, hAK⟩
            rcases Finset.mem_union.mp hKD with hK1 | hK2
            · rcases Finset.mem_image.mp hK1 with ⟨C', hC'D', rfl⟩
              have hAeq' : A = insert x (topOf C') := hC1_only_x C' hC'D' A hAK hxA
              have hA'eq : A' = topOf C' := by
                have hxM' : x ∉ topOf C' := hx_not_mem_C C' hC'D' _ (htop_mem C' hC'D')
                have her := congrArg (fun S => S.erase x) hAeq'
                rw [Finset.erase_insert hxM'] at her
                exact her
              have hC'eq : C' = C := hCuniq C' ⟨hC'D', hA'eq.symm ▸ htop_mem C' hC'D'⟩
              subst hC'eq
              exact False.elim (htop hA'eq)
            · rcases Finset.mem_image.mp hK2 with ⟨C', hC'f, rfl⟩
              have hC'D' : C' ∈ D' := (Finset.mem_filter.mp hC'f).1
              rcases Finset.mem_image.mp hAK with ⟨B, hBer, hBeq⟩
              have hBC' : B ∈ C' := Finset.mem_of_mem_erase hBer
              have hA'eq : A' = B := by
                have hxB : x ∉ B := hx_not_mem_C C' hC'D' B hBC'
                have her := congrArg (fun S => S.erase x) hBeq
                rw [Finset.erase_insert hxB] at her
                exact her.symm
              have hC'eq : C' = C := hCuniq C' ⟨hC'D', hA'eq ▸ hBC'⟩
              rw [hC'eq]
      · have hAsub' : A ∈ U'.powerset := by
          rw [Finset.mem_powerset]
          intro y hy
          rcases Finset.mem_insert.mp (hAsub hy) with rfl | hyU'
          · exact False.elim (hxA hy)
          · exact hyU'
        obtain ⟨C, ⟨hCD', hAC⟩, hCuniq⟩ := hD'_part A hAsub'
        refine ⟨C1 C, ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨C, hCD', rfl⟩),
          Finset.mem_insert_of_mem hAC⟩, ?_⟩
        rintro K ⟨hKD, hAK⟩
        rcases Finset.mem_union.mp hKD with hK1 | hK2
        · rcases Finset.mem_image.mp hK1 with ⟨C', hC'D', rfl⟩
          have hAC' : A ∈ C' := (hC1_has_no_x C' hC'D' A hAK).mp hxA
          have hC'eq : C' = C := hCuniq C' ⟨hC'D', hAC'⟩
          rw [hC'eq]
        · rcases Finset.mem_image.mp hK2 with ⟨C', hC'f, rfl⟩
          have hC'D' : C' ∈ D' := (Finset.mem_filter.mp hC'f).1
          exact False.elim (hxA (hC2_has_x C' hC'D' A hAK))

theorem Conjectures.Goldbach.Hpz70mChains : (by
  classical
  exact
    ∀ U : Finset ℕ,
      let n := U.card
      ∃ D : Finset (Finset (Finset ℕ)),
        (∀ C ∈ D, C.Nonempty ∧ C ⊆ U.powerset ∧
          (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) ∧
          ∃ a : ℕ, 2*a ≤ n ∧ C.image Finset.card = Finset.Icc a (n-a)) ∧
        (∀ A ∈ U.powerset, ∃! C, C ∈ D ∧ A ∈ C) ∧
        ∀ r : ℕ, r ≤ n+1 →
          (∑ C ∈ D, min r C.card) = ∑ j ∈ Finset.range r, Nat.choose n ((n+1-r)/2+j)) := by
  classical
  intro U n
  obtain ⟨D, hD_props, hD_part⟩ := scd_partition U
  refine ⟨D, hD_props, hD_part, ?_⟩
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0; simp
  set L : ℕ := (n + 1 - r) / 2
  set R : ℕ := L + r - 1
  have hchain_hit : ∀ C ∈ D,
      (C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card = min r C.card := by
    intro C hC
    rcases hD_props C hC with ⟨_, _, hchain, a, ha, himg⟩
    have hinj : Set.InjOn Finset.card (C : Set (Finset ℕ)) := by
      intro A hA B hB hcard
      rcases hchain A hA B hB with hsub | hsub
      · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
    have hCcard : C.card = n - 2 * a + 1 := by
      have h1 : (C.image Finset.card).card = C.card := Finset.card_image_of_injOn hinj
      rw [himg, Nat.card_Icc] at h1
      omega
    have hfilt_img : (C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).image Finset.card =
        Finset.Icc (max a L) (min (n - a) R) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨A, ⟨hAC, h1, h2⟩, rfl⟩
        have hAmem : A.card ∈ Finset.Icc a (n - a) := by
          rw [← himg]; exact Finset.mem_image.mpr ⟨A, hAC, rfl⟩
        rcases Finset.mem_Icc.mp hAmem with ⟨h3, h4⟩
        exact ⟨max_le h3 h1, le_min h4 h2⟩
      · rintro ⟨h1, h2⟩
        have hka : a ≤ k := le_trans (le_max_left a L) h1
        have hkL : L ≤ k := le_trans (le_max_right a L) h1
        have hkn : k ≤ n - a := le_trans h2 (min_le_left (n - a) R)
        have hkR : k ≤ R := le_trans h2 (min_le_right (n - a) R)
        have hkmem : k ∈ C.image Finset.card := by
          rw [himg]; exact Finset.mem_Icc.mpr ⟨hka, hkn⟩
        obtain ⟨A, hAC, hAcard⟩ := Finset.mem_image.mp hkmem
        exact ⟨A, ⟨hAC, hAcard.symm ▸ hkL, hAcard.symm ▸ hkR⟩, hAcard⟩
    have hfilt_inj : Set.InjOn Finset.card ((C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)) : Set (Finset ℕ)) :=
      fun A hA B hB => hinj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1
    have hfc : (C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card =
        (Finset.Icc (max a L) (min (n - a) R)).card := by
      rw [← hfilt_img, Finset.card_image_of_injOn hfilt_inj]
    rw [hfc, Nat.card_Icc, hCcard]
    by_cases haL : a ≤ L
    · have hmax : max a L = L := max_eq_right haL
      have hmin1 : min (n - a) R = R := min_eq_right (by omega)
      have hmin2 : min r (n - 2 * a + 1) = r := min_eq_left (by omega)
      rw [hmax, hmin1, hmin2]
      omega
    · have hmax : max a L = a := max_eq_left (by omega)
      have hmin1 : min (n - a) R = n - a := min_eq_left (by omega)
      have hmin2 : min r (n - 2 * a + 1) = n - 2 * a + 1 := min_eq_right (by omega)
      rw [hmax, hmin1, hmin2]
      omega
  have hsum_part : (∑ C ∈ D, (C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card) =
      (U.powerset.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card := by
    have hdisj : Set.PairwiseDisjoint (D : Set (Finset (Finset ℕ)))
        (fun C => C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)) := by
      intro C₁ hC₁ C₂ hC₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      have hA1 : A ∈ C₁ := (Finset.mem_filter.mp h1).1
      have hA2 : A ∈ C₂ := (Finset.mem_filter.mp h2).1
      have hAU : A ∈ U.powerset := (hD_props C₁ hC₁).2.1 hA1
      obtain ⟨C0, _, huniq⟩ := hD_part A hAU
      exact hne ((huniq C₁ ⟨hC₁, hA1⟩).trans (huniq C₂ ⟨hC₂, hA2⟩).symm)
    have hbiU : D.biUnion (fun C => C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)) =
        U.powerset.filter (fun A => L ≤ A.card ∧ A.card ≤ R) := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨C, hCD, hAC, h1, h2⟩
        exact ⟨(hD_props C hCD).2.1 hAC, h1, h2⟩
      · rintro ⟨hAU, h1, h2⟩
        obtain ⟨C, ⟨hCD, hAC⟩, _⟩ := hD_part A hAU
        exact ⟨C, hCD, hAC, h1, h2⟩
    rw [← Finset.card_biUnion hdisj, hbiU]
  have hpow_card : (U.powerset.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card =
      ∑ j ∈ Finset.range r, Nat.choose n (L + j) := by
    have hdisj : Set.PairwiseDisjoint (Finset.range r : Set ℕ) (fun j => U.powersetCard (L + j)) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      omega
    have hbiU : (Finset.range r).biUnion (fun j => U.powersetCard (L + j)) =
        U.powerset.filter (fun A => L ≤ A.card ∧ A.card ≤ R) := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_powerset]
      constructor
      · rintro ⟨j, hj, hAU, hAcard⟩
        exact ⟨hAU, by omega, by omega⟩
      · rintro ⟨hAU, h1, h2⟩
        exact ⟨A.card - L, by omega, hAU, by omega⟩
    rw [← hbiU, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.card_powersetCard (L + j) U
  rw [← Finset.sum_congr rfl hchain_hit, hsum_part, hpow_card]
