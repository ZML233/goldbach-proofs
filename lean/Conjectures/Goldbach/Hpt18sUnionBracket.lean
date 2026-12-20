import Mathlib

theorem Conjectures.Goldbach.Hpt18sUnionBracket : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (F : ℕ → Finset ℕ), (∀ i ∈ I, F i ⊆ X) →
      let keep := fun S : Finset ℕ =>
        ∀ i ∈ I, ¬ F i ⊆ (S.filter (fun j => j < i)).biUnion F

      ∀ k t : ℕ,
        let A := X.powersetCard k
        let N := ((A.filter (fun Y => ∀ i ∈ I, ¬ F i ⊆ Y)).card : ℤ)
        let B := ∑ S ∈ I.powerset.filter (fun S => keep S ∧ S.card ≤ t),
          (-1 : ℤ) ^ S.card * ((A.filter (fun Y => S.biUnion F ⊆ Y)).card : ℤ)
        0 ≤ (-1 : ℤ) ^ t * (B - N) ∧ (I.card ≤ t → B = N)) := by
  classical
  dsimp only
  intro X I F _hFX k t
  set keep : Finset ℕ → Prop := fun S => ∀ i ∈ I, ¬ F i ⊆ (S.filter (fun j => j < i)).biUnion F
  set A := X.powersetCard k
  set N : ℤ := ((A.filter (fun Y => ∀ i ∈ I, ¬ F i ⊆ Y)).card : ℤ)
  set K := I.powerset.filter (fun S => keep S ∧ S.card ≤ t)
  set B : ℤ := ∑ S ∈ K, (-1 : ℤ) ^ S.card * ((A.filter (fun Y => S.biUnion F ⊆ Y)).card : ℤ)
  set G : Finset ℕ → Finset ℕ := fun Y => I.filter (fun i => F i ⊆ Y)
  have hB_swap : B = ∑ Y ∈ A,
      ∑ S ∈ (G Y).powerset.filter (fun S => keep S ∧ S.card ≤ t), (-1 : ℤ) ^ S.card := by
    have h1 : ∀ S ∈ K,
        (-1 : ℤ) ^ S.card * ((A.filter (fun Y => S.biUnion F ⊆ Y)).card : ℤ) =
        ∑ Y ∈ A, if S.biUnion F ⊆ Y then (-1 : ℤ) ^ S.card else 0 := by
      intro S _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp only [B]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [K, G, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hSI, hkeep, hcard⟩, hbi⟩
      refine ⟨fun i hiS => Finset.mem_filter.mpr ⟨hSI hiS, ?_⟩, hkeep, hcard⟩
      intro x hx
      exact hbi (Finset.mem_biUnion.mpr ⟨i, hiS, hx⟩)
    · rintro ⟨hSG, hkeep, hcard⟩
      refine ⟨⟨fun i hiS => (Finset.mem_filter.mp (hSG hiS)).1, hkeep, hcard⟩, ?_⟩
      intro x hx
      obtain ⟨i, hiS, hxi⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp (hSG hiS)).2 hxi
  have hN_sum : N = ∑ Y ∈ A, if G Y = ∅ then (1 : ℤ) else 0 := by
    simp only [N]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext Y
    simp only [G, Finset.mem_filter, Finset.eq_empty_iff_forall_notMem]
    tauto
  have hY_eval : ∀ Y ∈ A,
      ((∑ S ∈ (G Y).powerset.filter (fun S => keep S ∧ S.card ≤ t), (-1 : ℤ) ^ S.card) -
        (if G Y = ∅ then (1 : ℤ) else 0)) =
      if hne : (G Y).Nonempty then
        (-1 : ℤ) ^ t *
          ((((G Y).erase ((G Y).max' hne)).powerset.filter (fun S => keep S ∧ S.card = t)).card : ℤ)
      else 0 := by
    intro Y _
    by_cases hne : (G Y).Nonempty
    · have hne_empty : G Y ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      simp only [hne, dite_true, hne_empty, ite_false, sub_zero]
      set m := (G Y).max' hne
      have hmG : m ∈ G Y := Finset.max'_mem (G Y) hne
      have hm_max : ∀ j ∈ G Y, j ≤ m := fun j hj => Finset.le_max' (G Y) j hj
      set G' := (G Y).erase m
      have hkeep_iff : ∀ S ⊆ G', keep (insert m S) ↔ keep S := by
        intro S hSG'
        have hSG : S ⊆ G Y := hSG'.trans (Finset.erase_subset m (G Y))
        have hinsG : insert m S ⊆ G Y := Finset.insert_subset_iff.mpr ⟨hmG, hSG⟩
        constructor
        · intro h i hi hsub
          apply h i hi
          refine hsub.trans ?_
          intro x hx
          obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
          have hjS := (Finset.mem_filter.mp hj).1
          have hji := (Finset.mem_filter.mp hj).2
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hjS, hji⟩, hxj⟩
        · intro h i hi hsub
          by_cases hiG : i ∈ G Y
          · apply h i hi
            refine hsub.trans ?_
            intro x hx
            obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
            have hjins := (Finset.mem_filter.mp hj).1
            have hji := (Finset.mem_filter.mp hj).2
            rcases Finset.mem_insert.mp hjins with rfl | hjS
            · have := hm_max i hiG
              omega
            · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjS, hji⟩, hxj⟩
          · have hnotY : ¬ F i ⊆ Y := fun hFY => hiG (Finset.mem_filter.mpr ⟨hi, hFY⟩)
            apply hnotY
            refine hsub.trans ?_
            intro x hx
            obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
            have hjG : j ∈ G Y := hinsG (Finset.mem_filter.mp hj).1
            exact (Finset.mem_filter.mp hjG).2 hxj
      set P := (G Y).powerset.filter (fun S => keep S ∧ S.card ≤ t)
      set P0 := P.filter (fun S => m ∉ S)
      set P1 := P.filter (fun S => m ∈ S)
      have hP_split : (∑ S ∈ P, (-1 : ℤ) ^ S.card) =
          (∑ S ∈ P0, (-1 : ℤ) ^ S.card) + ∑ S ∈ P1, (-1 : ℤ) ^ S.card := by
        exact (Finset.sum_filter_add_sum_filter_not P (fun S => m ∉ S) _).symm.trans (by
          congr 1; simp [P1])
      have hP0_eq : P0 = G'.powerset.filter (fun S => keep S ∧ S.card ≤ t) := by
        ext S
        simp only [P0, P, G', Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hSG, hkeep, hcard⟩, hmS⟩
          exact ⟨fun j hj => ⟨fun h => hmS (h ▸ hj), hSG hj⟩, hkeep, hcard⟩
        · rintro ⟨hSG', hkeep, hcard⟩
          exact ⟨⟨fun j hj => (hSG' hj).2, hkeep, hcard⟩, fun hmS => (hSG' hmS).1 rfl⟩
      have hP1_eq : P1 = (G'.powerset.filter (fun S => keep S ∧ S.card < t)).image (insert m) := by
        ext T
        simp only [P1, P, G', Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨⟨hTG, hkeepT, hcardT⟩, hmT⟩
          refine ⟨T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
          · exact Finset.erase_subset_erase m hTG
          · have hsubG' : T.erase m ⊆ G' := Finset.erase_subset_erase m hTG
            exact (hkeep_iff (T.erase m) hsubG').mp ((Finset.insert_erase hmT).symm ▸ hkeepT)
          · have hc := Finset.card_erase_of_mem hmT
            have hpos : 0 < T.card := Finset.card_pos.mpr ⟨m, hmT⟩
            omega
        · rintro ⟨S, ⟨hSG', hkeepS, hcardS⟩, rfl⟩
          have hmS : m ∉ S := fun h => (Finset.mem_erase.mp (hSG' h)).1 rfl
          refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hmG, hSG'.trans (Finset.erase_subset m (G Y))⟩,
            (hkeep_iff S hSG').mpr hkeepS, ?_⟩, Finset.mem_insert_self m S⟩
          rw [Finset.card_insert_of_notMem hmS]
          omega
      have hinj : Set.InjOn (insert m)
          ((G'.powerset.filter (fun S => keep S ∧ S.card < t) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
        intro S1 hS1 S2 hS2 heq
        have hm1 : m ∉ S1 := fun h => (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1) h)).1 rfl
        have hm2 : m ∉ S2 := fun h => (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS2).1) h)).1 rfl
        have h1 := congrArg (fun T => T.erase m) heq
        rw [Finset.erase_insert hm1, Finset.erase_insert hm2] at h1
        exact h1
      have hsum_P1 : (∑ T ∈ P1, (-1 : ℤ) ^ T.card) =
          -(∑ S ∈ G'.powerset.filter (fun S => keep S ∧ S.card < t), (-1 : ℤ) ^ S.card) := by
        rw [hP1_eq, Finset.sum_image hinj, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hmS : m ∉ S := fun h => (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) h)).1 rfl
        rw [Finset.card_insert_of_notMem hmS, pow_succ]
        ring
      have hP0_split :
          (∑ S ∈ P0, (-1 : ℤ) ^ S.card) =
          (∑ S ∈ G'.powerset.filter (fun S => keep S ∧ S.card < t), (-1 : ℤ) ^ S.card) +
          (∑ S ∈ G'.powerset.filter (fun S => keep S ∧ S.card = t), (-1 : ℤ) ^ S.card) := by
        rw [hP0_eq]
        have hdisj : Disjoint
            (G'.powerset.filter (fun S => keep S ∧ S.card < t))
            (G'.powerset.filter (fun S => keep S ∧ S.card = t)) := by
          rw [Finset.disjoint_left]
          intro S h1 h2
          have := (Finset.mem_filter.mp h1).2.2
          have := (Finset.mem_filter.mp h2).2.2
          omega
        have hunion :
            (G'.powerset.filter (fun S => keep S ∧ S.card < t)) ∪
            (G'.powerset.filter (fun S => keep S ∧ S.card = t)) =
            G'.powerset.filter (fun S => keep S ∧ S.card ≤ t) := by
          ext S
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, h2, by omega⟩
          · intro ⟨h1, h2, h3⟩
            rcases lt_or_eq_of_le h3 with hlt | heq
            · exact Or.inl ⟨h1, h2, hlt⟩
            · exact Or.inr ⟨h1, h2, heq⟩
        rw [← hunion, Finset.sum_union hdisj]
      rw [hP_split, hP0_split, hsum_P1]
      have hconst : (∑ S ∈ G'.powerset.filter (fun S => keep S ∧ S.card = t), (-1 : ℤ) ^ S.card) =
          (-1 : ℤ) ^ t * ((G'.powerset.filter (fun S => keep S ∧ S.card = t)).card : ℤ) := by
        have hpt : ∀ S ∈ G'.powerset.filter (fun S => keep S ∧ S.card = t),
            (-1 : ℤ) ^ S.card = (-1 : ℤ) ^ t := fun S hS => by rw [(Finset.mem_filter.mp hS).2.2]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
      linarith
    · have hempty : G Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp only [hne, dite_false, hempty, ite_true]
      have hkeep0 : keep ∅ := by
        intro i hi hsub
        have hnotY : ¬ F i ⊆ Y := by
          intro hFY
          have : i ∈ G Y := Finset.mem_filter.mpr ⟨hi, hFY⟩
          rw [hempty] at this
          exact Finset.notMem_empty i this
        have hF0 : F i = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have := hsub hx
          simp at this
        exact hnotY (hF0 ▸ Finset.empty_subset Y)
      have hfilt : (∅ : Finset ℕ).powerset.filter (fun S => keep S ∧ S.card ≤ t) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
        constructor
        · intro h; exact h.1
        · rintro rfl; exact ⟨rfl, hkeep0, Nat.zero_le t⟩
      rw [hfilt]
      simp
  have hBN : B - N = ∑ Y ∈ A,
      if hne : (G Y).Nonempty then
        (-1 : ℤ) ^ t *
          ((((G Y).erase ((G Y).max' hne)).powerset.filter (fun S => keep S ∧ S.card = t)).card : ℤ)
      else 0 := by
    rw [hB_swap, hN_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hY_eval
  constructor
  · rw [hBN, Finset.mul_sum]
    refine Finset.sum_nonneg fun Y _ => ?_
    by_cases hne : (G Y).Nonempty
    · simp only [hne, dite_true]
      have hsq : (-1 : ℤ) ^ t * ((-1 : ℤ) ^ t *
          ((((G Y).erase ((G Y).max' hne)).powerset.filter (fun S => keep S ∧ S.card = t)).card : ℤ)) =
          ((((G Y).erase ((G Y).max' hne)).powerset.filter (fun S => keep S ∧ S.card = t)).card : ℤ) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [hsq]
      exact Nat.cast_nonneg _
    · simp [hne]
  · intro hIt
    apply sub_eq_zero.mp
    rw [hBN]
    refine Finset.sum_eq_zero fun Y _ => ?_
    by_cases hne : (G Y).Nonempty
    · simp only [hne, dite_true]
      have hlt : ((G Y).erase ((G Y).max' hne)).card < t := by
        have hsub : G Y ⊆ I := Finset.filter_subset _ _
        have hle1 : (G Y).card ≤ I.card := Finset.card_le_card hsub
        have hpos : 0 < (G Y).card := Finset.card_pos.mpr hne
        have her : ((G Y).erase ((G Y).max' hne)).card = (G Y).card - 1 :=
          Finset.card_erase_of_mem (Finset.max'_mem (G Y) hne)
        omega
      have hempty : ((G Y).erase ((G Y).max' hne)).powerset.filter (fun S => keep S ∧ S.card = t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        have hsub : S ⊆ (G Y).erase ((G Y).max' hne) := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
        have hcard : S.card = t := (Finset.mem_filter.mp hS).2.2
        have := Finset.card_le_card hsub
        omega
      rw [hempty]
      simp
    · simp [hne]
