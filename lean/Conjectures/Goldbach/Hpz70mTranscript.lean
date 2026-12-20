import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

private lemma scd_exists (U : Finset ℕ) :
    let n := U.card
    ∃ D : Finset (Finset (Finset ℕ)),
      (∀ C ∈ D, C.Nonempty ∧ C ⊆ U.powerset ∧
        (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) ∧
        ∃ a : ℕ, 2 * a ≤ n ∧ C.image Finset.card = Finset.Icc a (n - a)) ∧
      (∀ A ∈ U.powerset, ∃! C, C ∈ D ∧ A ∈ C) ∧
      ∀ r : ℕ, r ≤ n + 1 →
        (∑ C ∈ D, min r C.card) = ∑ j ∈ Finset.range r, Nat.choose n ((n + 1 - r) / 2 + j) := by
  classical
  have hpart_gen :
      ∀ V : Finset ℕ,
        ∃ D : Finset (Finset (Finset ℕ)),
          (∀ C ∈ D, C.Nonempty ∧ C ⊆ V.powerset ∧
            (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) ∧
            ∃ a : ℕ, 2 * a ≤ V.card ∧ C.image Finset.card = Finset.Icc a (V.card - a)) ∧
          (∀ A ∈ V.powerset, ∃! C, C ∈ D ∧ A ∈ C) := by
    intro V
    induction V using Finset.induction_on with
    | empty =>
      refine ⟨{{∅}}, ?_, ?_⟩
      · intro C hC
        rw [Finset.mem_singleton] at hC; subst hC
        refine ⟨⟨∅, Finset.mem_singleton_self _⟩, ?_, ?_, 0, by simp, by ext k; simp⟩
        · intro A hA; rw [Finset.mem_singleton] at hA; subst hA; simp
        · intro A hA B hB; rw [Finset.mem_singleton] at hA hB; subst hA; subst hB; exact Or.inl le_rfl
      · intro A hA
        rw [Finset.mem_powerset, Finset.subset_empty] at hA; subst hA
        exact ⟨{∅}, ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩,
          fun C hC => Finset.mem_singleton.mp hC.1⟩
    | @insert x U' hx ih =>
      obtain ⟨D', hD'_props, hD'_part⟩ := ih
      set n' : ℕ := U'.card
      have hn : (insert x U').card = n' + 1 := Finset.card_insert_of_notMem hx
      have htop_ex : ∀ C ∈ D', ∃ M ∈ C, ∀ A ∈ C, A ⊆ M := by
        intro C hC
        rcases hD'_props C hC with ⟨hCne, _, hchain, _⟩
        obtain ⟨M, hMC, hMmax⟩ := Finset.exists_max_image C Finset.card hCne
        refine ⟨M, hMC, fun A hAC => ?_⟩
        rcases hchain A hAC M hMC with hsub | hsub
        · exact hsub
        · rw [Finset.eq_of_subset_of_card_le hsub (hMmax A hAC)]
      let topOf : Finset (Finset ℕ) → Finset ℕ := fun C =>
        if h : C ∈ D' then Classical.choose (htop_ex C h) else ∅
      have htop_mem : ∀ C ∈ D', topOf C ∈ C := by
        intro C hC; dsimp only [topOf]; simp only [hC, ↓reduceDIte]
        exact (Classical.choose_spec (htop_ex C hC)).1
      have htop_sub : ∀ C ∈ D', ∀ A ∈ C, A ⊆ topOf C := by
        intro C hC; dsimp only [topOf]; simp only [hC, ↓reduceDIte]
        exact (Classical.choose_spec (htop_ex C hC)).2
      have htop_card : ∀ C ∈ D', ∀ a : ℕ, 2 * a ≤ n' → C.image Finset.card = Finset.Icc a (n' - a) →
          (topOf C).card = n' - a := by
        intro C hC a ha himg
        have hmem : (topOf C).card ∈ Finset.Icc a (n' - a) := by
          rw [← himg]; exact Finset.mem_image.mpr ⟨topOf C, htop_mem C hC, rfl⟩
        have hle : (topOf C).card ≤ n' - a := (Finset.mem_Icc.mp hmem).2
        have hmem2 : n' - a ∈ C.image Finset.card := by
          rw [himg]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        obtain ⟨B, hBC, hBcard⟩ := Finset.mem_image.mp hmem2
        have hB_le : B.card ≤ (topOf C).card := Finset.card_le_card (htop_sub C hC B hBC)
        omega
      have hx_not_mem_C : ∀ C ∈ D', ∀ A ∈ C, x ∉ A := fun C hC A hAC hxA =>
        hx (Finset.mem_powerset.mp ((hD'_props C hC).2.1 hAC) hxA)
      let C1 : Finset (Finset ℕ) → Finset (Finset ℕ) := fun C => insert (insert x (topOf C)) C
      let C2 : Finset (Finset ℕ) → Finset (Finset ℕ) := fun C => (C.erase (topOf C)).image (insert x)
      let D : Finset (Finset (Finset ℕ)) := D'.image C1 ∪ (D'.filter (fun C => 2 ≤ C.card)).image C2
      have hC1_has_no_x : ∀ C ∈ D', ∀ A ∈ C1 C, x ∉ A ↔ A ∈ C := by
        intro C hC A hA
        rcases Finset.mem_insert.mp hA with rfl | hAC
        · simp only [Finset.mem_insert_self, not_true_eq_false, false_iff]
          exact fun hmem => hx_not_mem_C C hC _ hmem (Finset.mem_insert_self x _)
        · exact ⟨fun _ => hAC, fun _ => hx_not_mem_C C hC A hAC⟩
      have hC2_has_x : ∀ C ∈ D', ∀ A ∈ C2 C, x ∈ A := by
        intro C _ A hA; rcases Finset.mem_image.mp hA with ⟨B, _, rfl⟩; exact Finset.mem_insert_self x B
      have hC1_only_x : ∀ C ∈ D', ∀ A ∈ C1 C, x ∈ A → A = insert x (topOf C) := by
        intro C hC A hA hxA
        rcases Finset.mem_insert.mp hA with rfl | hAC
        · rfl
        · exact False.elim (hx_not_mem_C C hC A hAC hxA)
      refine ⟨D, ?_, ?_⟩
      · intro K hK
        rcases Finset.mem_union.mp hK with hK1 | hK2
        · rcases Finset.mem_image.mp hK1 with ⟨C, hC, rfl⟩
          rcases hD'_props C hC with ⟨_, hCsub, hCchain, a, ha, hCimg⟩
          have hMcard : (topOf C).card = n' - a := htop_card C hC a ha hCimg
          have hxM : x ∉ topOf C := hx_not_mem_C C hC _ (htop_mem C hC)
          have hMx_card : (insert x (topOf C)).card = n' - a + 1 := by
            rw [Finset.card_insert_of_notMem hxM, hMcard]
          refine ⟨⟨insert x (topOf C), Finset.mem_insert_self _ _⟩, ?_, ?_, a, by omega, ?_⟩
          · intro A hA
            rcases Finset.mem_insert.mp hA with rfl | hAC
            · exact Finset.mem_powerset.mpr (Finset.insert_subset_insert x
                (Finset.mem_powerset.mp (hCsub (htop_mem C hC))))
            · exact Finset.mem_powerset.mpr (Finset.Subset.trans
                (Finset.mem_powerset.mp (hCsub hAC)) (Finset.subset_insert x U'))
          · intro A hA B hB
            rcases Finset.mem_insert.mp hA with rfl | hAC <;>
              rcases Finset.mem_insert.mp hB with rfl | hBC
            · exact Or.inl le_rfl
            · exact Or.inr (Finset.Subset.trans (htop_sub C hC B hBC) (Finset.subset_insert x _))
            · exact Or.inl (Finset.Subset.trans (htop_sub C hC A hAC) (Finset.subset_insert x _))
            · exact hCchain A hAC B hBC
          · rw [Finset.image_insert, hCimg, hMx_card, hn]
            ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        · rcases Finset.mem_image.mp hK2 with ⟨C, hCf, rfl⟩
          have hC : C ∈ D' := (Finset.mem_filter.mp hCf).1
          have hCcard2 : 2 ≤ C.card := (Finset.mem_filter.mp hCf).2
          rcases hD'_props C hC with ⟨_, hCsub, hCchain, a, ha, hCimg⟩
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
            rw [hCimg, Nat.card_Icc] at h1; omega
          refine ⟨hcer_ne.image _, ?_, ?_, a + 1, by omega, ?_⟩
          · intro A hA
            rcases Finset.mem_image.mp hA with ⟨B, hBer, rfl⟩
            exact Finset.mem_powerset.mpr (Finset.insert_subset_insert x
              (Finset.mem_powerset.mp (hCsub (Finset.mem_of_mem_erase hBer))))
          · intro A hA B hB
            rcases Finset.mem_image.mp hA with ⟨A', hA'er, rfl⟩
            rcases Finset.mem_image.mp hB with ⟨B', hB'er, rfl⟩
            rcases hCchain A' (Finset.mem_of_mem_erase hA'er) B' (Finset.mem_of_mem_erase hB'er) with h | h
            · exact Or.inl (Finset.insert_subset_insert x h)
            · exact Or.inr (Finset.insert_subset_insert x h)
          · ext k
            simp only [C2, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc, hn]
            constructor
            · rintro ⟨_, ⟨B, ⟨hBne, hBC⟩, rfl⟩, rfl⟩
              rw [Finset.card_insert_of_notMem (hx_not_mem_C C hC B hBC)]
              have hBmem : B.card ∈ Finset.Icc a (n' - a) := by
                rw [← hCimg]; exact Finset.mem_image.mpr ⟨B, hBC, rfl⟩
              have hBne_card : B.card ≠ n' - a := fun hEq =>
                hBne (hcard_inj hBC (htop_mem C hC) (hEq.trans hMcard.symm))
              rcases Finset.mem_Icc.mp hBmem with ⟨h1, h2⟩
              omega
            · rintro ⟨hk1, hk2⟩
              have hk1' : k - 1 ∈ Finset.Icc a (n' - a) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              rw [← hCimg] at hk1'
              obtain ⟨B, hBC, hBcard⟩ := Finset.mem_image.mp hk1'
              have hBne : B ≠ topOf C := fun heq => by rw [heq, hMcard] at hBcard; omega
              refine ⟨insert x B, ⟨B, ⟨hBne, hBC⟩, rfl⟩, ?_⟩
              rw [Finset.card_insert_of_notMem (hx_not_mem_C C hC B hBC)]
              omega
      · intro A hA
        have hAsub : A ⊆ insert x U' := Finset.mem_powerset.mp hA
        by_cases hxA : x ∈ A
        · set A' : Finset ℕ := A.erase x
          have hA'sub : A' ∈ U'.powerset := by
            rw [Finset.mem_powerset]; intro y hy
            have hne := (Finset.mem_erase.mp hy).1
            rcases Finset.mem_insert.mp (hAsub (Finset.mem_of_mem_erase hy)) with rfl | hyU'
            · exact False.elim (hne rfl)
            · exact hyU'
          obtain ⟨C, ⟨hCD', hA'C⟩, hCuniq⟩ := hD'_part A' hA'sub
          have hA_eq : insert x A' = A := Finset.insert_erase hxA
          by_cases htop : A' = topOf C
          · refine ⟨C1 C, ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨C, hCD', rfl⟩),
              by rw [← hA_eq, htop]; exact Finset.mem_insert_self _ _⟩, ?_⟩
            rintro K ⟨hKD, hAK⟩
            rcases Finset.mem_union.mp hKD with hK1 | hK2
            · rcases Finset.mem_image.mp hK1 with ⟨C', hC'D', rfl⟩
              have hAeq' := hC1_only_x C' hC'D' A hAK hxA
              have hA'eq : A' = topOf C' := by
                have her := congrArg (fun S => S.erase x) hAeq'
                rw [Finset.erase_insert (hx_not_mem_C C' hC'D' _ (htop_mem C' hC'D'))] at her
                exact her
              rw [hCuniq C' ⟨hC'D', hA'eq.symm ▸ htop_mem C' hC'D'⟩]
            · rcases Finset.mem_image.mp hK2 with ⟨C', hC'f, rfl⟩
              have hC'D' := (Finset.mem_filter.mp hC'f).1
              rcases Finset.mem_image.mp hAK with ⟨B, hBer, hBeq⟩
              have hBC' := Finset.mem_of_mem_erase hBer
              have hA'eq : A' = B := by
                have her := congrArg (fun S => S.erase x) hBeq
                rw [Finset.erase_insert (hx_not_mem_C C' hC'D' B hBC')] at her
                exact her.symm
              have hC'eq : C' = C := hCuniq C' ⟨hC'D', hA'eq ▸ hBC'⟩
              subst hC'eq
              exact False.elim ((Finset.mem_erase.mp hBer).1 (hA'eq.symm.trans htop))
          · have hCcard2 : 2 ≤ C.card := by
              have hsub : {A', topOf C} ⊆ C := by
                intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy2
                · exact hA'C
                · rw [Finset.mem_singleton] at hy2; subst hy2; exact htop_mem C hCD'
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_pair htop] at h1; exact h1
            have hCf : C ∈ D'.filter (fun C => 2 ≤ C.card) := Finset.mem_filter.mpr ⟨hCD', hCcard2⟩
            refine ⟨C2 C, ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C, hCf, rfl⟩),
              by rw [← hA_eq]; exact Finset.mem_image.mpr ⟨A', Finset.mem_erase.mpr ⟨htop, hA'C⟩, rfl⟩⟩, ?_⟩
            rintro K ⟨hKD, hAK⟩
            rcases Finset.mem_union.mp hKD with hK1 | hK2
            · rcases Finset.mem_image.mp hK1 with ⟨C', hC'D', rfl⟩
              have hAeq' := hC1_only_x C' hC'D' A hAK hxA
              have hA'eq : A' = topOf C' := by
                have her := congrArg (fun S => S.erase x) hAeq'
                rw [Finset.erase_insert (hx_not_mem_C C' hC'D' _ (htop_mem C' hC'D'))] at her
                exact her
              have hC'eq : C' = C := hCuniq C' ⟨hC'D', hA'eq.symm ▸ htop_mem C' hC'D'⟩
              subst hC'eq; exact False.elim (htop hA'eq)
            · rcases Finset.mem_image.mp hK2 with ⟨C', hC'f, rfl⟩
              have hC'D' := (Finset.mem_filter.mp hC'f).1
              rcases Finset.mem_image.mp hAK with ⟨B, hBer, hBeq⟩
              have hBC' := Finset.mem_of_mem_erase hBer
              have hA'eq : A' = B := by
                have her := congrArg (fun S => S.erase x) hBeq
                rw [Finset.erase_insert (hx_not_mem_C C' hC'D' B hBC')] at her
                exact her.symm
              rw [hCuniq C' ⟨hC'D', hA'eq ▸ hBC'⟩]
        · have hAsub' : A ∈ U'.powerset := by
            rw [Finset.mem_powerset]; intro y hy
            rcases Finset.mem_insert.mp (hAsub hy) with rfl | hyU'
            · exact False.elim (hxA hy)
            · exact hyU'
          obtain ⟨C, ⟨hCD', hAC⟩, hCuniq⟩ := hD'_part A hAsub'
          refine ⟨C1 C, ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨C, hCD', rfl⟩),
            Finset.mem_insert_of_mem hAC⟩, ?_⟩
          rintro K ⟨hKD, hAK⟩
          rcases Finset.mem_union.mp hKD with hK1 | hK2
          · rcases Finset.mem_image.mp hK1 with ⟨C', hC'D', rfl⟩
            rw [hCuniq C' ⟨hC'D', (hC1_has_no_x C' hC'D' A hAK).mp hxA⟩]
          · rcases Finset.mem_image.mp hK2 with ⟨C', hC'f, rfl⟩
            exact False.elim (hxA (hC2_has_x C' (Finset.mem_filter.mp hC'f).1 A hAK))
  intro n
  obtain ⟨D, hD_props, hD_part⟩ := hpart_gen U
  refine ⟨D, hD_props, hD_part, ?_⟩
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0; simp
  set L : ℕ := (n + 1 - r) / 2
  set R : ℕ := L + r - 1
  have hchain_hit : ∀ C ∈ D, (C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card = min r C.card := by
    intro C hC
    rcases hD_props C hC with ⟨_, _, hchain, a, ha, himg⟩
    have hinj : Set.InjOn Finset.card (C : Set (Finset ℕ)) := by
      intro A hA B hB hcard
      rcases hchain A hA B hB with hsub | hsub
      · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
    have hCcard : C.card = n - 2 * a + 1 := by
      have h1 : (C.image Finset.card).card = C.card := Finset.card_image_of_injOn hinj
      rw [himg, Nat.card_Icc] at h1; omega
    have hfilt_img : (C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).image Finset.card =
        Finset.Icc (max a L) (min (n - a) R) := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨A, ⟨hAC, h1, h2⟩, rfl⟩
        have hAmem : A.card ∈ Finset.Icc a (n - a) := by
          rw [← himg]; exact Finset.mem_image.mpr ⟨A, hAC, rfl⟩
        rcases Finset.mem_Icc.mp hAmem with ⟨h3, h4⟩
        exact ⟨max_le h3 h1, le_min h4 h2⟩
      · rintro ⟨h1, h2⟩
        have hkmem : k ∈ C.image Finset.card := by
          rw [himg]; exact Finset.mem_Icc.mpr ⟨le_trans (le_max_left _ _) h1, le_trans h2 (min_le_left _ _)⟩
        obtain ⟨A, hAC, hAcard⟩ := Finset.mem_image.mp hkmem
        exact ⟨A, ⟨hAC, hAcard.symm ▸ le_trans (le_max_right _ _) h1,
          hAcard.symm ▸ le_trans h2 (min_le_right _ _)⟩, hAcard⟩
    have hfc : (C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card =
        (Finset.Icc (max a L) (min (n - a) R)).card := by
      rw [← hfilt_img, Finset.card_image_of_injOn
        (fun A hA B hB => hinj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1)]
    rw [hfc, Nat.card_Icc, hCcard]
    by_cases haL : a ≤ L
    · rw [max_eq_right haL, min_eq_right (by omega), min_eq_left (by omega)]; omega
    · rw [max_eq_left (by omega), min_eq_left (by omega), min_eq_right (by omega)]; omega
  have hsum_part : (∑ C ∈ D, (C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card) =
      (U.powerset.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card := by
    have hdisj : Set.PairwiseDisjoint (D : Set (Finset (Finset ℕ)))
        (fun C => C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)) := by
      intro C₁ hC₁ C₂ hC₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro A h1 h2
      obtain ⟨C0, _, huniq⟩ := hD_part A ((hD_props C₁ hC₁).2.1 (Finset.mem_filter.mp h1).1)
      exact hne ((huniq C₁ ⟨hC₁, (Finset.mem_filter.mp h1).1⟩).trans
        (huniq C₂ ⟨hC₂, (Finset.mem_filter.mp h2).1⟩).symm)
    have hbiU : D.biUnion (fun C => C.filter (fun A => L ≤ A.card ∧ A.card ≤ R)) =
        U.powerset.filter (fun A => L ≤ A.card ∧ A.card ≤ R) := by
      ext A; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨C, hCD, hAC, h1, h2⟩; exact ⟨(hD_props C hCD).2.1 hAC, h1, h2⟩
      · rintro ⟨hAU, h1, h2⟩; obtain ⟨C, ⟨hCD, hAC⟩, _⟩ := hD_part A hAU; exact ⟨C, hCD, hAC, h1, h2⟩
    rw [← Finset.card_biUnion hdisj, hbiU]
  have hpow_card : (U.powerset.filter (fun A => L ≤ A.card ∧ A.card ≤ R)).card =
      ∑ j ∈ Finset.range r, Nat.choose n (L + j) := by
    have hdisj : Set.PairwiseDisjoint (Finset.range r : Set ℕ) (fun j => U.powersetCard (L + j)) := by
      intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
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
      · rintro ⟨j, hj, hAU, hAcard⟩; exact ⟨hAU, by omega, by omega⟩
      · rintro ⟨hAU, h1, h2⟩; exact ⟨A.card - L, by omega, hAU, by omega⟩
    rw [← hbiU, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl (fun j _ => Finset.card_powersetCard (L + j) U)
  rw [← Finset.sum_congr rfl hchain_hit, hsum_part, hpow_card]

private lemma ok_ssubset_step (U : Finset ℕ) (f : Finset ℕ → ℚ)
    (hok : ∀ A ∈ U.powerset, ∀ i ∈ U, i ∉ A → f A + 1 ≤ f (insert i A)) :
    ∀ k : ℕ, ∀ A B : Finset ℕ, B ⊆ U → A ⊂ B → (B \ A).card = k → f A + 1 ≤ f B := by
  classical
  intro k
  induction k with
  | zero =>
    intro A B _ hss hc
    have hne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hss)
    have hpos := Finset.card_pos.mpr hne
    omega
  | succ k ih =>
    intro A B hBU hss hc
    have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
    have hAU : A ∈ U.powerset := Finset.mem_powerset.mpr (Finset.Subset.trans hss.1 hBU)
    have hstep : f A + 1 ≤ f (insert x A) := hok A hAU x (hBU hxB) hxA
    have hins_sub : insert x A ⊆ B := Finset.insert_subset hxB hss.1
    by_cases heq : insert x A = B
    · rw [← heq]; exact hstep
    · have hss' : insert x A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hins_sub, heq⟩
      have hsdiff : B \ insert x A = (B \ A).erase x := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have hc' : (B \ insert x A).card = k := by
        rw [hsdiff, Finset.card_erase_of_mem hx]; omega
      have h2 := ih (insert x A) B hBU hss' hc'
      linarith

private lemma lists_upper (M : Finset ℕ) (r : ℕ) (hr : r ≤ M.card + 1)
    (f : Finset ℕ → ℚ) (g : Fin r → ℚ)
    (hok : ∀ A ∈ M.powerset, ∀ i ∈ M, i ∉ A → f A + 1 ≤ f (insert i A)) :
    (M.powerset.filter (fun A => ∃ j, g j ≤ f A ∧ f A < g j + 1)).card ≤
      ∑ j ∈ Finset.range r, Nat.choose M.card ((M.card + 1 - r) / 2 + j) := by
  classical
  obtain ⟨D, hD_props, hD_part, hD_sum⟩ := scd_exists M
  have hchain_le : ∀ C ∈ D,
      (C.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1)).card ≤ min r C.card := by
    intro C hC
    rcases hD_props C hC with ⟨_, hCsub, hCchain, _⟩
    refine le_min ?_ (Finset.card_filter_le _ _)
    have hbiU : C.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1) =
        Finset.univ.biUnion (fun j : Fin r => C.filter (fun A => g j ≤ f A ∧ f A < g j + 1)) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hAC, j, hj⟩; exact ⟨j, hAC, hj⟩
      · rintro ⟨j, hAC, hj⟩; exact ⟨hAC, j, hj⟩
    have hcard_j : ∀ j : Fin r, (C.filter (fun A => g j ≤ f A ∧ f A < g j + 1)).card ≤ 1 := by
      intro j
      rw [Finset.card_le_one]
      intro A hA B' hB'
      by_contra hne
      have hAC := (Finset.mem_filter.mp hA).1
      have hBC := (Finset.mem_filter.mp hB').1
      have hfA := (Finset.mem_filter.mp hA).2
      have hfB := (Finset.mem_filter.mp hB').2
      rcases hCchain A hAC B' hBC with hsub | hsub
      · have hss : A ⊂ B' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hstep := ok_ssubset_step M f hok (B' \ A).card A B' (Finset.mem_powerset.mp (hCsub hBC)) hss rfl
        linarith
      · have hss : B' ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
        have hstep := ok_ssubset_step M f hok (A \ B').card B' A (Finset.mem_powerset.mp (hCsub hAC)) hss rfl
        linarith
    calc (C.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1)).card
        = (Finset.univ.biUnion (fun j : Fin r => C.filter (fun A => g j ≤ f A ∧ f A < g j + 1))).card := by
          rw [hbiU]
      _ ≤ ∑ j : Fin r, (C.filter (fun A => g j ≤ f A ∧ f A < g j + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin r, 1 := Finset.sum_le_sum (fun j _ => hcard_j j)
      _ = r := by simp
  have hH_part : (M.powerset.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1)).card =
      ∑ C ∈ D, (C.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1)).card := by
    have hdisj : Set.PairwiseDisjoint (D : Set (Finset (Finset ℕ)))
        (fun C => C.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1)) := by
      intro C₁ hC₁ C₂ hC₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro A h1 h2
      obtain ⟨C0, _, huniq⟩ := hD_part A ((hD_props C₁ hC₁).2.1 (Finset.mem_filter.mp h1).1)
      exact hne ((huniq C₁ ⟨hC₁, (Finset.mem_filter.mp h1).1⟩).trans
        (huniq C₂ ⟨hC₂, (Finset.mem_filter.mp h2).1⟩).symm)
    have hbiU : D.biUnion (fun C => C.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1)) =
        M.powerset.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1) := by
      ext A; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨C, hCD, hAC, h⟩; exact ⟨(hD_props C hCD).2.1 hAC, h⟩
      · rintro ⟨hAU, h⟩; obtain ⟨C, ⟨hCD, hAC⟩, _⟩ := hD_part A hAU; exact ⟨C, hCD, hAC, h⟩
    rw [← hbiU, Finset.card_biUnion hdisj]
  calc (M.powerset.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1)).card
      = ∑ C ∈ D, (C.filter (fun A => ∃ j : Fin r, g j ≤ f A ∧ f A < g j + 1)).card := hH_part
    _ ≤ ∑ C ∈ D, min r C.card := Finset.sum_le_sum hchain_le
    _ = ∑ j ∈ Finset.range r, Nat.choose M.card ((M.card + 1 - r) / 2 + j) := hD_sum r hr

theorem Conjectures.Goldbach.Hpz70mTranscript : (by
  classical
  exact
    ∀ (U : Finset ℕ) (n m r : ℕ) (A F : Fin n → Finset ℕ)
      (f : Finset ℕ → ℚ) (g : Fin n → Fin r → ℚ),
      r ≤ m+1 → (∀ i, A i ⊆ U ∧ F i ⊆ U ∧ Disjoint (A i) (F i)) →
      let C := fun i => U.powerset.filter (fun X => A i ⊆ X ∧ X ⊆ A i ∪ F i)
      (∀ X ∈ U.powerset, ∃! i, X ∈ C i) →
      (∀ X ∈ U.powerset, ∀ a ∈ U, a ∉ X → f X + 1 ≤ f (insert a X)) →
      let H := ∑ i, ((C i).filter (fun X => ∃ j, g i j ≤ f X ∧ f X < g i j + 1)).card
      let E := ∑ i, if (F i).card < m then (C i).card else 0
      let B := ∑ j ∈ Finset.range r, Nat.choose m ((m+1-r)/2+j)
      2^m * H ≤ 2^m * E + (2^U.card-E)*B) := by
  classical
  intro U n m r A F f g hr hAF C hpart hfok H E B
  have hC_card : ∀ i : Fin n, (C i).card = 2 ^ (F i).card := by
    intro i
    rcases hAF i with ⟨hAU, hFU, hdisj⟩
    rw [← Finset.card_powerset (F i)]
    symm
    apply Finset.card_bij (i := fun S _ => A i ∪ S)
    · intro S hS
      have hSF : S ⊆ F i := Finset.mem_powerset.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hAU (Finset.Subset.trans hSF hFU)),
        Finset.subset_union_left, Finset.union_subset_union_right hSF⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : S₁ ⊆ F i := Finset.mem_powerset.mp hS₁
      have h2 : S₂ ⊆ F i := Finset.mem_powerset.mp hS₂
      ext x
      have hx_iff : x ∈ A i ∪ S₁ ↔ x ∈ A i ∪ S₂ := by rw [heq]
      constructor
      · intro hx1
        have hxnotA : x ∉ A i := Finset.disjoint_right.mp hdisj (h1 hx1)
        rcases Finset.mem_union.mp (hx_iff.mp (Finset.mem_union_right _ hx1)) with hA | hS
        · exact False.elim (hxnotA hA)
        · exact hS
      · intro hx2
        have hxnotA : x ∉ A i := Finset.disjoint_right.mp hdisj (h2 hx2)
        rcases Finset.mem_union.mp (hx_iff.mpr (Finset.mem_union_right _ hx2)) with hA | hS
        · exact False.elim (hxnotA hA)
        · exact hS
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨_, hAX, hXAF⟩
      refine ⟨X \ A i, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hAX⟩
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxnotA⟩
      rcases Finset.mem_union.mp (hXAF hxX) with hA | hF
      · exact False.elim (hxnotA hA)
      · exact hF
  have hsum_C : (∑ i : Fin n, (C i).card) = 2 ^ U.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) C := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro X h1 h2
      have hXU : X ∈ U.powerset := (Finset.mem_filter.mp h1).1
      obtain ⟨i0, _, huniq⟩ := hpart X hXU
      exact hne ((huniq i₁ h1).trans (huniq i₂ h2).symm)
    have hbiU : Finset.univ.biUnion C = U.powerset := by
      ext X
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩; exact (Finset.mem_filter.mp hi).1
      · intro hXU; obtain ⟨i, hi, _⟩ := hpart X hXU; exact ⟨i, hi⟩
    rw [← Finset.card_biUnion hdisj, hbiU, Finset.card_powerset]
  have hEle : E ≤ 2 ^ U.card := by
    rw [← hsum_C]
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> omega
  have hrest_sum : 2 ^ U.card - E = ∑ i : Fin n, if m ≤ (F i).card then (C i).card else 0 := by
    have hadd : E + (∑ i : Fin n, if m ≤ (F i).card then (C i).card else 0) =
        ∑ i : Fin n, (C i).card := by
      dsimp only [E]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hlt : (F i).card < m
      · have hnot : ¬ (m ≤ (F i).card) := by omega
        simp [hlt, hnot]
      · have hge : m ≤ (F i).card := by omega
        simp [hlt, hge]
    omega
  have hper_i : ∀ i : Fin n,
      2 ^ m * ((C i).filter (fun X => ∃ j, g i j ≤ f X ∧ f X < g i j + 1)).card ≤
        2 ^ m * (if (F i).card < m then (C i).card else 0) +
        (if m ≤ (F i).card then (C i).card else 0) * B := by
    intro i
    by_cases hlt : (F i).card < m
    · have hnot : ¬ (m ≤ (F i).card) := by omega
      simp only [hlt, hnot, ↓reduceIte, zero_mul, add_zero]
      exact Nat.mul_le_mul_left (2 ^ m) (Finset.card_filter_le _ _)
    · have hge : m ≤ (F i).card := by omega
      simp only [hlt, hge, ↓reduceIte, mul_zero, zero_add]
      rcases hAF i with ⟨hAU, hFU, hdisj⟩
      obtain ⟨M, hMF, hMcard⟩ := Finset.exists_subset_card_eq hge
      set R : Finset ℕ := F i \ M
      have hRcard : R.card = (F i).card - m := by
        have h1 : R.card + M.card = (F i).card := Finset.card_sdiff_add_card_eq_card hMF
        omega
      have hMU : M ⊆ U := Finset.Subset.trans hMF hFU
      have hRU : R ⊆ U := Finset.Subset.trans (Finset.sdiff_subset) hFU
      have hdisj_MR : Disjoint M R := Finset.disjoint_sdiff
      have hdisj_AM : Disjoint (A i) M := Finset.disjoint_of_subset_right hMF hdisj
      have hdisj_AR : Disjoint (A i) R := Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj
      let fiber : Finset ℕ → Finset (Finset ℕ) := fun Y =>
        (M.powerset.filter (fun Z => ∃ j, g i j ≤ f (A i ∪ Y ∪ Z) ∧ f (A i ∪ Y ∪ Z) < g i j + 1)).image
          (fun Z => A i ∪ Y ∪ Z)
      have hfiber_le : ∀ Y ∈ R.powerset, (fiber Y).card ≤ B := by
        intro Y hY
        have hYR : Y ⊆ R := Finset.mem_powerset.mp hY
        have hYU : Y ⊆ U := Finset.Subset.trans hYR hRU
        have hdisj_YM : Disjoint Y M := Finset.disjoint_of_subset_left hYR hdisj_MR.symm
        let fY : Finset ℕ → ℚ := fun Z => f (A i ∪ Y ∪ Z)
        have hfYok : ∀ Z ∈ M.powerset, ∀ a ∈ M, a ∉ Z → fY Z + 1 ≤ fY (insert a Z) := by
          intro Z hZ a haM haZ
          have hZM : Z ⊆ M := Finset.mem_powerset.mp hZ
          have hsubU : A i ∪ Y ∪ Z ∈ U.powerset :=
            Finset.mem_powerset.mpr (Finset.union_subset (Finset.union_subset hAU hYU)
              (Finset.Subset.trans hZM hMU))
          have haNot : a ∉ A i ∪ Y ∪ Z := by
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · rcases Finset.mem_union.mp h1 with hA | hY'
              · exact Finset.disjoint_right.mp hdisj_AM haM hA
              · exact Finset.disjoint_right.mp hdisj_YM haM hY'
            · exact haZ h2
          have hins : insert a (A i ∪ Y ∪ Z) = A i ∪ Y ∪ insert a Z := by
            ext u; simp only [Finset.mem_insert, Finset.mem_union]; tauto
          dsimp only [fY]
          rw [← hins]
          exact hfok (A i ∪ Y ∪ Z) hsubU a (hMU haM) haNot
        have hup := lists_upper M r (by omega) fY (g i) hfYok
        rw [hMcard] at hup
        exact le_trans Finset.card_image_le hup
      have hcover : (C i).filter (fun X => ∃ j, g i j ≤ f X ∧ f X < g i j + 1) ⊆
          R.powerset.biUnion fiber := by
        intro X hX
        rcases Finset.mem_filter.mp hX with ⟨hXC, hhit⟩
        rcases Finset.mem_filter.mp hXC with ⟨_, hAX, hXAF⟩
        set Y := X ∩ R
        set Z := X ∩ M
        have hXeq : A i ∪ Y ∪ Z = X := by
          ext u
          simp only [Finset.mem_union, Finset.mem_inter, Y, Z, R, Finset.mem_sdiff]
          constructor
          · rintro ((huA | ⟨huX, _⟩) | ⟨huX, _⟩)
            · exact hAX huA
            · exact huX
            · exact huX
          · intro huX
            rcases Finset.mem_union.mp (hXAF huX) with huA | huF
            · exact Or.inl (Or.inl huA)
            · by_cases huM : u ∈ M
              · exact Or.inr ⟨huX, huM⟩
              · exact Or.inl (Or.inr ⟨huX, huF, huM⟩)
        refine Finset.mem_biUnion.mpr ⟨Y, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
        refine Finset.mem_image.mpr ⟨Z, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hXeq.symm ▸ hhit⟩, hXeq⟩
      have hcard_le : ((C i).filter (fun X => ∃ j, g i j ≤ f X ∧ f X < g i j + 1)).card ≤
          2 ^ R.card * B := by
        calc ((C i).filter (fun X => ∃ j, g i j ≤ f X ∧ f X < g i j + 1)).card
            ≤ (R.powerset.biUnion fiber).card := Finset.card_le_card hcover
          _ ≤ ∑ Y ∈ R.powerset, (fiber Y).card := Finset.card_biUnion_le
          _ ≤ ∑ _Y ∈ R.powerset, B := Finset.sum_le_sum hfiber_le
          _ = 2 ^ R.card * B := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_id]
      have hmul : 2 ^ m * ((C i).filter (fun X => ∃ j, g i j ≤ f X ∧ f X < g i j + 1)).card ≤
          2 ^ m * (2 ^ R.card * B) := Nat.mul_le_mul_left (2 ^ m) hcard_le
      have hpow_eq : 2 ^ m * 2 ^ R.card = (C i).card := by
        rw [← pow_add, hRcard, Nat.add_sub_of_le hge, hC_card i]
      rw [← mul_assoc, hpow_eq] at hmul
      exact hmul
  have hsum_all := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hper_i i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hrest_sum] at hsum_all
  exact hsum_all
