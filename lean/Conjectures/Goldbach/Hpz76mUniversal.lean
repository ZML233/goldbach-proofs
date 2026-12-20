import Mathlib

private lemma card_linear_1d_le (J : Finset ℕ) (c d : ℕ → ℝ) :
    letI := Classical.decPred (fun A : Finset ℕ => ∃ t : ℝ, A = J.filter fun i => 0 < c i + t * d i)
    (J.powerset.filter fun A => ∃ t : ℝ, A = J.filter fun i => 0 < c i + t * d i).card ≤
      1 + J.card := by
  classical
  let A_of : ℝ → Finset ℕ := fun t => J.filter fun i => 0 < c i + t * d i
  let roots : Finset ℝ := (J.filter fun i => d i ≠ 0).image fun i => -c i / d i
  have hroot_mem : ∀ i ∈ J, d i ≠ 0 → -c i / d i ∈ roots := fun i hi hd =>
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hd⟩, rfl⟩
  let C1 := J.powerset.filter fun A => ∃ t : ℝ, A = A_of t
  -- The sign of c i + t * d i is constant on any interval free of roots.
  have hsame_interval : ∀ t1 t2 : ℝ,
      (∀ r ∈ roots, ¬ (t1 < r ∧ r ≤ t2) ∧ ¬ (t2 < r ∧ r ≤ t1)) →
      (∀ r ∈ roots, t1 ≠ r ∧ t2 ≠ r) →
      A_of t1 = A_of t2 := by
    intro t1 t2 hno hne
    ext i
    simp only [A_of, Finset.mem_filter]
    refine and_congr_right fun hi => ?_
    by_cases hd : d i = 0
    · simp [hd]
    · let r := -c i / d i
      have hr : r ∈ roots := hroot_mem i hi hd
      have hne1 : t1 ≠ r := (hne r hr).1
      have hne2 : t2 ≠ r := (hne r hr).2
      have hno1 := (hno r hr).1
      have hno2 := (hno r hr).2
      have hside : (t1 < r ↔ t2 < r) := by
        constructor
        · intro h1; by_contra h2; exact hno1 ⟨h1, le_of_not_gt h2⟩
        · intro h2; by_contra h1; exact hno2 ⟨h2, le_of_not_gt h1⟩
      have heq1 : c i + t1 * d i = (t1 - r) * d i := by dsimp only [r]; field_simp; ring
      have heq2 : c i + t2 * d i = (t2 - r) * d i := by dsimp only [r]; field_simp; ring
      rw [heq1, heq2]
      rcases lt_or_gt_of_ne hd with hdneg | hdpos
      · constructor <;> intro h
        · have : t1 < r := by nlinarith
          have : t2 < r := hside.mp this
          nlinarith
        · have : t2 < r := by nlinarith
          have : t1 < r := hside.mpr this
          nlinarith
      · constructor <;> intro h
        · have : r < t1 := by nlinarith
          have : r < t2 := lt_of_le_of_ne (le_of_not_gt (mt hside.mpr (not_lt.mpr (le_of_lt this)))) hne2.symm
          nlinarith
        · have : r < t2 := by nlinarith
          have : r < t1 := lt_of_le_of_ne (le_of_not_gt (mt hside.mp (not_lt.mpr (le_of_lt this)))) hne1.symm
          nlinarith
  -- Count sets realized via induction on downward-closed subsets of roots.
  let mult : ℝ → ℕ := fun r => (J.filter fun i => d i ≠ 0 ∧ -c i / d i = r).card
  have hsum_mult : ∑ r ∈ roots, mult r ≤ J.card := by
    calc ∑ r ∈ roots, mult r
        = (J.filter fun i => d i ≠ 0).card := by
          have h := Finset.sum_fiberwise_of_maps_to (s := J.filter fun i => d i ≠ 0) (t := roots)
            (g := fun i => -c i / d i) (f := fun _ => (1 : ℕ))
            (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
          rw [← h]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [mult]
          congr 1; ext i; simp only [Finset.mem_filter]; tauto
      _ ≤ J.card := Finset.card_filter_le _ _
  -- Show that each root r contributes at most mult(r) new sets beyond the left-limit.
  suffices hbound : C1.card ≤ 1 + ∑ r ∈ roots, mult r by
    calc _ = C1.card := by congr 1
      _ ≤ 1 + ∑ r ∈ roots, mult r := hbound
      _ ≤ 1 + J.card := Nat.add_le_add_left hsum_mult 1
  -- Clean proof by induction on R.card for downward-closed subsets R ⊆ roots.
  have hgen : ∀ n : ℕ, ∀ R : Finset ℝ, R.card = n → R ⊆ roots →
      (∀ r1 ∈ roots, ∀ r2 ∈ R, r1 < r2 → r1 ∈ R) →
      (J.powerset.filter fun A => ∃ t : ℝ, (∀ r ∈ roots, r ∉ R → t < r) ∧ A = A_of t).card ≤
        1 + ∑ r ∈ R, mult r := by
    intro n
    induction n with
    | zero =>
      intro R hR0 _ _
      have hempR : R = ∅ := Finset.card_eq_zero.mp hR0
      subst hempR
      by_cases hroots_ne : roots.Nonempty
      · let t0 := roots.min' hroots_ne - 1
        have hsub : (J.powerset.filter fun A => ∃ t : ℝ, (∀ r ∈ roots, r ∉ (∅ : Finset ℝ) → t < r) ∧ A = A_of t) ⊆ {A_of t0} := by
          intro A hA
          obtain ⟨t, ht, rfl⟩ := (Finset.mem_filter.mp hA).2
          rw [Finset.mem_singleton]
          refine hsame_interval t t0 ?_ ?_
          · intro r hr
            have h1 := ht r hr (Finset.notMem_empty r)
            have h2 : t0 < r := by dsimp only [t0]; linarith [roots.min'_le r hr]
            exact ⟨fun h => not_lt_of_ge h.2 h2, fun h => not_lt_of_ge h.2 h1⟩
          · intro r hr
            exact ⟨ne_of_lt (ht r hr (Finset.notMem_empty r)),
              ne_of_lt (by dsimp only [t0]; linarith [roots.min'_le r hr])⟩
        calc _ ≤ ({A_of t0} : Finset _).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
          _ ≤ 1 + ∑ r ∈ (∅ : Finset ℝ), mult r := by simp
      · have hemp : roots = ∅ := Finset.not_nonempty_iff_eq_empty.mp hroots_ne
        have hsub : (J.powerset.filter fun A => ∃ t : ℝ, (∀ r ∈ roots, r ∉ (∅ : Finset ℝ) → t < r) ∧ A = A_of t) ⊆ {A_of 0} := by
          intro A hA
          obtain ⟨t, _, rfl⟩ := (Finset.mem_filter.mp hA).2
          rw [Finset.mem_singleton]
          exact hsame_interval t 0 (fun r hr => by simp [hemp] at hr) (fun r hr => by simp [hemp] at hr)
        calc _ ≤ ({A_of 0} : Finset _).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
          _ ≤ 1 + ∑ r ∈ (∅ : Finset ℝ), mult r := by simp
    | succ n ih =>
      intro R hRcard hRsub hRdown
      have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      let rm := R.max' hRne
      have hrmR : rm ∈ R := R.max'_mem hRne
      have hrm_roots : rm ∈ roots := hRsub hrmR
      let R' := R.erase rm
      have hR'card : R'.card = n := by rw [Finset.card_erase_of_mem hrmR, hRcard]; omega
      have hR'sub : R' ⊆ roots := (Finset.erase_subset _ _).trans hRsub
      have hR'down : ∀ r1 ∈ roots, ∀ r2 ∈ R', r1 < r2 → r1 ∈ R' := by
        intro r1 hr1 r2 hr2 hlt
        have hr2R : r2 ∈ R := (Finset.mem_erase.mp hr2).2
        have hne_rm : r1 ≠ rm := ne_of_lt (lt_of_lt_of_le hlt (R.le_max' r2 hr2R))
        exact Finset.mem_erase.mpr ⟨hne_rm, hRdown r1 hr1 r2 hr2R hlt⟩
      have hIH := ih R' hR'card hR'sub hR'down
      let S_all := J.powerset.filter fun A => ∃ t : ℝ, (∀ r ∈ roots, r ∉ R → t < r) ∧ A = A_of t
      let S_lt := J.powerset.filter fun A => ∃ t : ℝ, (∀ r ∈ roots, r ∉ R' → t < r) ∧ A = A_of t
      -- Choose t_lo strictly between R' and rm, and t_hi strictly between rm and roots \ R.
      have hex_lo : ∃ t_lo : ℝ, t_lo < rm ∧ (∀ r ∈ R', r < t_lo) := by
        by_cases hne' : R'.Nonempty
        · refine ⟨(R'.max' hne' + rm) / 2, ?_, ?_⟩
          · have hlt : R'.max' hne' < rm :=
              lt_of_le_of_ne (R.le_max' _ (Finset.mem_erase.mp (R'.max'_mem hne')).2)
                (Finset.mem_erase.mp (R'.max'_mem hne')).1
            linarith
          · intro r hr
            have hle := R'.le_max' r hr
            have hlt : R'.max' hne' < rm :=
              lt_of_le_of_ne (R.le_max' _ (Finset.mem_erase.mp (R'.max'_mem hne')).2)
                (Finset.mem_erase.mp (R'.max'_mem hne')).1
            linarith
        · exact ⟨rm - 1, by linarith, fun r hr => absurd ⟨r, hr⟩ hne'⟩
      have hex_hi : ∃ t_hi : ℝ, rm < t_hi ∧ (∀ r ∈ roots, r ∉ R → t_hi < r) := by
        let above := roots \ R
        by_cases hane : above.Nonempty
        · have hm_lt : rm < above.min' hane := by
            have hm := Finset.mem_sdiff.mp (above.min'_mem hane)
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact hm.2 (heq ▸ hrmR)
            · exact hm.2 (hRdown _ hm.1 rm hrmR hlt)
          refine ⟨(rm + above.min' hane) / 2, by linarith, fun r hr hnotR => ?_⟩
          have hmin := above.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hnotR⟩)
          linarith
        · exact ⟨rm + 1, by linarith, fun r hr hnotR => absurd ⟨r, Finset.mem_sdiff.mpr ⟨hr, hnotR⟩⟩ hane⟩
      obtain ⟨t_lo, htlo_lt, htlo_gt⟩ := hex_lo
      obtain ⟨t_hi, hthi_gt, hthi_lt⟩ := hex_hi
      have hS_lt_in : A_of t_lo ∈ S_lt := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ⟨t_lo, ?_, rfl⟩⟩
        intro r hr hnotR'
        have hnotR_or : r = rm ∨ r ∉ R := by
          by_cases h : r = rm
          · left; exact h
          · right; exact fun hR => hnotR' (Finset.mem_erase.mpr ⟨h, hR⟩)
        rcases hnotR_or with rfl | hnotR
        · exact htlo_lt
        · by_contra hle; push Not at hle
          exact hnotR (hRdown r hr rm hrmR (lt_of_le_of_lt hle htlo_lt))
      have hS_all_sub : S_all ⊆ S_lt ∪ {A_of rm, A_of t_hi} := by
        intro A hA
        obtain ⟨t, ht, rfl⟩ := (Finset.mem_filter.mp hA).2
        by_cases h1 : t < rm
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ⟨t, ?_, rfl⟩⟩)
          intro r hr hnotR'
          by_cases heq : r = rm
          · exact heq ▸ h1
          · exact ht r hr (fun hR => hnotR' (Finset.mem_erase.mpr ⟨heq, hR⟩))
        · by_cases h2 : t = rm
          · rw [h2]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · have hgt : rm < t := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
            have heq : A_of t = A_of t_hi := by
              refine hsame_interval t t_hi ?_ ?_
              · intro r hr
                by_cases hR : r ∈ R
                · have hle := R.le_max' r hR
                  exact ⟨fun h => by linarith, fun h => by linarith⟩
                · have ha := ht r hr hR
                  have hb := hthi_lt r hr hR
                  exact ⟨fun h => by linarith, fun h => by linarith⟩
              · intro r hr
                by_cases hR : r ∈ R
                · have hle := R.le_max' r hR
                  exact ⟨by linarith, by linarith⟩
                · exact ⟨ne_of_lt (ht r hr hR), ne_of_lt (hthi_lt r hr hR)⟩
            rw [heq]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      -- Bound how many NEW sets {A_of rm, A_of t_hi} adds over S_lt (which contains A_of t_lo).
      have hroot_at_rm := Finset.mem_image.mp hrm_roots
      obtain ⟨i0, hi0_mem, hi0_eq⟩ := hroot_at_rm
      have hi0J : i0 ∈ J := (Finset.mem_filter.mp hi0_mem).1
      have hi0d : d i0 ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
      have hmult_pos : 1 ≤ mult rm :=
        Finset.one_le_card.mpr ⟨i0, Finset.mem_filter.mpr ⟨hi0J, hi0d, hi0_eq⟩⟩
      have hval_sign : ∀ i ∈ J,
          (i ∈ A_of t_lo ↔ (0 < c i + rm * d i) ∨ (c i + rm * d i = 0 ∧ d i < 0)) ∧
          (i ∈ A_of t_hi ↔ (0 < c i + rm * d i) ∨ (c i + rm * d i = 0 ∧ 0 < d i)) := by
        intro i hiJ
        by_cases hd : d i = 0
        · simp [A_of, hiJ, hd]
        · let ri := -c i / d i
          have hri : ri ∈ roots := hroot_mem i hiJ hd
          have hlin : ∀ t : ℝ, c i + t * d i = (t - ri) * d i := fun t => by dsimp only [ri]; field_simp; ring
          by_cases heq_r : ri = rm
          · have hzero : c i + rm * d i = 0 := by rw [hlin rm, heq_r, sub_self, zero_mul]
            constructor
            · simp only [A_of, Finset.mem_filter, hiJ, true_and, hzero, lt_self_iff_false, false_or, hlin t_lo, heq_r]
              constructor
              · intro h; nlinarith
              · intro h; nlinarith
            · simp only [A_of, Finset.mem_filter, hiJ, true_and, hzero, lt_self_iff_false, false_or, hlin t_hi, heq_r]
              constructor
              · intro h; nlinarith
              · intro h; nlinarith
          · have hne0 : c i + rm * d i ≠ 0 := by
              rw [hlin rm]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm heq_r)) hd
            have hsame_lo : 0 < c i + t_lo * d i ↔ 0 < c i + rm * d i := by
              rw [hlin t_lo, hlin rm]
              by_cases hR : ri ∈ R'
              · have := htlo_gt ri hR
                have := R.le_max' ri (Finset.mem_erase.mp hR).2
                rcases lt_or_gt_of_ne hd with hdn | hdp <;> constructor <;> intro h <;> nlinarith
              · have hnotR : ri ∉ R := fun h => hR (Finset.mem_erase.mpr ⟨heq_r, h⟩)
                have hgt : rm < ri := by
                  by_contra hle; push Not at hle
                  exact hnotR (hRdown ri hri rm hrmR (lt_of_le_of_ne hle heq_r))
                rcases lt_or_gt_of_ne hd with hdn | hdp <;> constructor <;> intro h <;> nlinarith
            have hsame_hi : 0 < c i + t_hi * d i ↔ 0 < c i + rm * d i := by
              rw [hlin t_hi, hlin rm]
              by_cases hR : ri ∈ R
              · have hlt_r : ri < rm := lt_of_le_of_ne (R.le_max' ri hR) heq_r
                rcases lt_or_gt_of_ne hd with hdn | hdp <;> constructor <;> intro h <;> nlinarith
              · have := hthi_lt ri hri hR
                rcases lt_or_gt_of_ne hd with hdn | hdp <;> constructor <;> intro h <;> nlinarith
            simp [A_of, hiJ, hne0, hsame_lo, hsame_hi]
      have hnew_le : (({A_of rm, A_of t_hi} : Finset _) \ S_lt).card ≤ mult rm := by
        by_cases hpos_ex : ∃ i ∈ J, d i ≠ 0 ∧ -c i / d i = rm ∧ 0 < d i
        · by_cases hneg_ex : ∃ i ∈ J, d i ≠ 0 ∧ -c i / d i = rm ∧ d i < 0
          · -- Both positive and negative slopes at rm, so mult rm ≥ 2!
            obtain ⟨i1, hi1J, hi1d, hi1r, hi1p⟩ := hpos_ex
            obtain ⟨i2, hi2J, hi2d, hi2r, hi2n⟩ := hneg_ex
            have hne12 : i1 ≠ i2 := fun h => by subst h; linarith
            have hm2 : 2 ≤ mult rm := by
              have hsub : {i1, i2} ⊆ J.filter fun i => d i ≠ 0 ∧ -c i / d i = rm := by
                intro i hi; rcases Finset.mem_insert.mp hi with rfl | h
                · exact Finset.mem_filter.mpr ⟨hi1J, hi1d, hi1r⟩
                · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨hi2J, hi2d, hi2r⟩
              calc 2 = ({i1, i2} : Finset ℕ).card := (Finset.card_pair hne12).symm
                _ ≤ mult rm := Finset.card_le_card hsub
            calc _ ≤ ({A_of rm, A_of t_hi} : Finset _).card := Finset.card_le_card Finset.sdiff_subset
              _ ≤ 2 := Finset.card_le_two
              _ ≤ mult rm := hm2
          · -- Only positive slopes at rm, so A_of rm = A_of t_lo ∈ S_lt!
            have heq_rm : A_of rm = A_of t_lo := by
              ext i
              simp only [A_of, Finset.mem_filter]
              refine and_congr_right fun hiJ => ?_
              have hlo := (hval_sign i hiJ).1
              simp only [A_of, Finset.mem_filter, hiJ, true_and] at hlo
              rw [hlo]
              constructor
              · intro h; left; exact h
              · rintro (h | ⟨hz, hdn⟩)
                · exact h
                · exfalso; apply hneg_ex
                  refine ⟨i, hiJ, ne_of_lt hdn, ?_, hdn⟩
                  have : d i ≠ 0 := ne_of_lt hdn
                  field_simp; linarith
            have hsub1 : ({A_of rm, A_of t_hi} : Finset _) \ S_lt ⊆ {A_of t_hi} := by
              intro A hA
              have hnot := (Finset.mem_sdiff.mp hA).2
              rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hA).1 with rfl | h
              · rw [heq_rm] at hnot; exact absurd hS_lt_in hnot
              · exact h
            calc _ ≤ ({A_of t_hi} : Finset _).card := Finset.card_le_card hsub1
              _ = 1 := Finset.card_singleton _
              _ ≤ mult rm := hmult_pos
        · -- Only negative slopes at rm, so A_of rm = A_of t_hi!
          have heq_rm : A_of rm = A_of t_hi := by
            ext i
            simp only [A_of, Finset.mem_filter]
            refine and_congr_right fun hiJ => ?_
            have hhi := (hval_sign i hiJ).2
            simp only [A_of, Finset.mem_filter, hiJ, true_and] at hhi
            rw [hhi]
            constructor
            · intro h; left; exact h
            · rintro (h | ⟨hz, hdp⟩)
              · exact h
              · exfalso; apply hpos_ex
                refine ⟨i, hiJ, ne_of_gt hdp, ?_, hdp⟩
                have : d i ≠ 0 := ne_of_gt hdp
                field_simp; linarith
          have hsub1 : ({A_of rm, A_of t_hi} : Finset _) \ S_lt ⊆ {A_of t_hi} := by
            intro A hA
            rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hA).1 with rfl | h
            · rw [heq_rm]; exact Finset.mem_singleton_self _
            · exact h
          calc _ ≤ ({A_of t_hi} : Finset _).card := Finset.card_le_card hsub1
            _ = 1 := Finset.card_singleton _
            _ ≤ mult rm := hmult_pos
      have hcard_union : (S_lt ∪ {A_of rm, A_of t_hi}).card =
          S_lt.card + (({A_of rm, A_of t_hi} : Finset _) \ S_lt).card := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      have hsum_ins : ∑ r ∈ R, mult r = mult rm + ∑ r ∈ R', mult r :=
        (Finset.add_sum_erase R mult hrmR).symm
      calc S_all.card ≤ (S_lt ∪ {A_of rm, A_of t_hi}).card := Finset.card_le_card hS_all_sub
        _ = S_lt.card + (({A_of rm, A_of t_hi} : Finset _) \ S_lt).card := hcard_union
        _ ≤ (1 + ∑ r ∈ R', mult r) + mult rm := Nat.add_le_add hIH hnew_le
        _ = 1 + ∑ r ∈ R, mult r := by omega
  have hfull := hgen roots.card roots rfl (Finset.Subset.refl _) (fun _ h1 _ _ _ => h1)
  have : C1 = J.powerset.filter fun A => ∃ t : ℝ, (∀ r ∈ roots, r ∉ roots → t < r) ∧ A = A_of t := by
    ext A; simp only [C1, Finset.mem_filter]
    exact and_congr_right fun _ => exists_congr fun _ =>
      ⟨fun h => ⟨fun _ hr hn => absurd hr hn, h⟩, fun h => h.2⟩
  rw [this]
  exact hfull

private lemma card_affine_2d_le (I : Finset ℕ) (a b : ℕ → ℝ) :
    letI := Classical.decPred (fun A : Finset ℕ => ∃ t p : ℝ, A = I.filter fun i => p < a i + t * b i)
    (I.powerset.filter fun A => ∃ t p : ℝ, A = I.filter fun i => p < a i + t * b i).card ≤
      1 + I.card + Nat.choose I.card 2 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    calc ((∅ : Finset ℕ).powerset.filter _).card
        ≤ (∅ : Finset ℕ).powerset.card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ ≤ 1 + 0 + Nat.choose 0 2 := by simp
  | insert x J hxJ ih =>
    let CJ := J.powerset.filter fun A => ∃ t p : ℝ, A = J.filter fun i => p < a i + t * b i
    let Cins := (insert x J).powerset.filter fun A =>
      ∃ t p : ℝ, A = (insert x J).filter fun i => p < a i + t * b i
    let S_both := CJ.filter fun A => A ∈ Cins ∧ insert x A ∈ Cins
    have hcard_le : Cins.card ≤ CJ.card + S_both.card := by
      let S_only0 := CJ.filter fun A => A ∈ Cins ∧ insert x A ∉ Cins
      let S_only1 := CJ.filter fun A => A ∉ Cins ∧ insert x A ∈ Cins
      have hmap : Cins ⊆ (S_both ∪ S_only0) ∪ (S_only1.image (insert x) ∪ S_both.image (insert x)) := by
        intro B hB
        have hBsub : B ⊆ insert x J := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
        obtain ⟨t, p, hBeq⟩ := (Finset.mem_filter.mp hB).2
        let A := B.erase x
        have hAJ : A ⊆ J := fun i hi => (Finset.mem_insert.mp (hBsub (Finset.mem_erase.mp hi).2)).resolve_left (Finset.mem_erase.mp hi).1
        have hA_in_CJ : A ∈ CJ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAJ, ⟨t, p, ?_⟩⟩
          ext i
          simp only [A, Finset.mem_erase, Finset.mem_filter, hBeq]
          constructor
          · rintro ⟨hne, hi_ins, hlt⟩; exact ⟨(Finset.mem_insert.mp hi_ins).resolve_left hne, hlt⟩
          · rintro ⟨hiJ, hlt⟩; exact ⟨fun h => hxJ (h ▸ hiJ), Finset.mem_insert_of_mem hiJ, hlt⟩
        by_cases hxB : x ∈ B
        · have hBins : insert x A = B := Finset.insert_erase hxB
          by_cases hA_cins : A ∈ Cins
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A,
              Finset.mem_filter.mpr ⟨hA_in_CJ, hA_cins, hBins.symm ▸ hB⟩, hBins⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A,
              Finset.mem_filter.mpr ⟨hA_in_CJ, hA_cins, hBins.symm ▸ hB⟩, hBins⟩))
        · have hAeq : A = B := Finset.erase_eq_of_notMem hxB
          rw [← hAeq] at hB ⊢
          by_cases h1 : insert x A ∈ Cins
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hA_in_CJ, hB, h1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hA_in_CJ, hB, h1⟩))
      have hd1 : Disjoint S_both S_only0 := by
        rw [Finset.disjoint_left]; intro A h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hd2 : Disjoint (S_both ∪ S_only0) S_only1 := by
        rw [Finset.disjoint_left]; intro A h1 h2
        rcases Finset.mem_union.mp h1 with h | h
        · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h).2.1
        · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h).2.1
      have hpart : S_both.card + S_only0.card + S_only1.card ≤ CJ.card := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
        refine Finset.card_le_card fun A hA => ?_
        rcases Finset.mem_union.mp hA with h | h
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        · exact (Finset.mem_filter.mp h).1
      calc Cins.card
          ≤ ((S_both ∪ S_only0) ∪ (S_only1.image (insert x) ∪ S_both.image (insert x))).card := Finset.card_le_card hmap
        _ ≤ (S_both ∪ S_only0).card + (S_only1.image (insert x) ∪ S_both.image (insert x)).card := Finset.card_union_le _ _
        _ ≤ (S_both.card + S_only0.card) + ((S_only1.image (insert x)).card + (S_both.image (insert x)).card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ ≤ (S_both.card + S_only0.card) + (S_only1.card + S_both.card) :=
            Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
        _ ≤ CJ.card + S_both.card := by omega
    have hS_both_sub : S_both ⊆ J.powerset.filter fun A =>
        ∃ t : ℝ, A = J.filter fun i => 0 < (a i - a x) + t * (b i - b x) := by
      intro A hA
      have hACJ : A ∈ CJ := (Finset.mem_filter.mp hA).1
      have hA0 : A ∈ Cins := (Finset.mem_filter.mp hA).2.1
      have hA1 : insert x A ∈ Cins := (Finset.mem_filter.mp hA).2.2
      have hAJ : A ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp hACJ).1
      obtain ⟨t1, p1, heq1⟩ := (Finset.mem_filter.mp hA0).2
      obtain ⟨t2, p2, heq2⟩ := (Finset.mem_filter.mp hA1).2
      have hx0 : ¬ (p1 < a x + t1 * b x) := by
        intro hlt
        have : x ∈ A := by
          rw [heq1]; exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self x J, hlt⟩
        exact hxJ (hAJ this)
      have hx1 : p2 < a x + t2 * b x := by
        have : x ∈ insert x A := Finset.mem_insert_self x A
        rw [heq2] at this
        exact (Finset.mem_filter.mp this).2
      let g1 := p1 - (a x + t1 * b x)
      let g2 := (a x + t2 * b x) - p2
      have hg1 : 0 ≤ g1 := by dsimp only [g1]; linarith
      have hg2 : 0 < g2 := by dsimp only [g2]; linarith
      let lam := g1 / (g1 + g2)
      have hlam0 : 0 ≤ lam := div_nonneg hg1 (by linarith)
      have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let t := (1 - lam) * t1 + lam * t2
      let p := (1 - lam) * p1 + lam * p2
      have hp_eq : p = a x + t * b x := by
        have hden : g1 + g2 ≠ 0 := by linarith
        dsimp only [p, t, lam]
        field_simp [hden]
        dsimp only [g1, g2]
        ring
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAJ, ⟨t, ?_⟩⟩
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro hiA
        have h1 : p1 < a i + t1 * b i := by
          have : i ∈ A := hiA; rw [heq1] at this; exact (Finset.mem_filter.mp this).2
        have h2 : p2 < a i + t2 * b i := by
          have : i ∈ insert x A := Finset.mem_insert_of_mem hiA
          rw [heq2] at this; exact (Finset.mem_filter.mp this).2
        refine ⟨hAJ hiA, ?_⟩
        have hlin : p < a i + t * b i := by
          dsimp only [p, t]
          nlinarith
        linarith
      · rintro ⟨hiJ, hpos⟩
        by_contra hnot
        have h1 : a i + t1 * b i ≤ p1 := by
          by_contra hgt; push Not at hgt
          exact hnot (by rw [heq1]; exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hiJ, hgt⟩)
        have h2 : a i + t2 * b i ≤ p2 := by
          by_contra hgt; push Not at hgt
          have : i ∈ insert x A := by rw [heq2]; exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hiJ, hgt⟩
          exact hnot ((Finset.mem_insert.mp this).resolve_left (fun h => hxJ (h ▸ hiJ)))
        have hlin : a i + t * b i ≤ p := by
          dsimp only [p, t]; nlinarith
        linarith
    have hS_both_le : S_both.card ≤ 1 + J.card := by
      have h := card_linear_1d_le J (fun i => a i - a x) (fun i => b i - b x)
      exact (Finset.card_le_card hS_both_sub).trans (by convert h)
    have hchoose : Nat.choose (J.card + 1) 2 = Nat.choose J.card 2 + J.card := by
      rw [Nat.choose_succ_succ]; simp [add_comm]
    rw [Finset.card_insert_of_notMem hxJ, hchoose]
    linarith

private lemma concave_supporting_affine {g : ℝ × ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) (x0 : ℝ × ℝ) :
    ∃ p t : ℝ, ∀ x : ℝ × ℝ, g x ≤ g x0 + p * (x.1 - x0.1) - t * (x.2 - x0.2) := by
  have hconv : ConvexOn ℝ Set.univ (fun x => -g x) := hg.neg
  let epi : Set ((ℝ × ℝ) × ℝ) := {z | -g z.1 < z.2}
  have hepi_conv : Convex ℝ epi := by
    intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 u v hu hv huv
    simp only [epi, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at h1 h2 ⊢
    have hle := hconv.2 (Set.mem_univ x1) (Set.mem_univ x2) hu hv huv
    calc -g (u • x1 + v • x2)
        ≤ u * (-g x1) + v * (-g x2) := by simpa [smul_eq_mul] using hle
      _ < u * y1 + v * y2 := by
        by_cases hu0 : u = 0
        · subst hu0; have hv1 : v = 1 := by linarith
          subst hv1; simp [h2]
        · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          nlinarith
  have hepi_open : IsOpen epi := by
    have hcont : Continuous (fun x => -g x) := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
    exact isOpen_lt (hcont.comp continuous_fst) continuous_snd
  have hnot_mem : (x0, -g x0) ∉ epi := by simp [epi]
  obtain ⟨f, hlt⟩ := geometric_hahn_banach_point_open hepi_conv hepi_open hnot_mem
  let c := f ((0, 0), 1)
  have hc_pos : 0 < c := by
    have hmem : (x0, -g x0 + 1) ∈ epi := by simp [epi]
    have h1 := hlt (x0, -g x0 + 1) hmem
    have hdiff : f (x0, -g x0 + 1) - f (x0, -g x0) = c := by
      have : ((x0, -g x0 + 1) : (ℝ × ℝ) × ℝ) - (x0, -g x0) = ((0, 0), 1) := by ext <;> simp
      rw [← map_sub, this]
    linarith
  refine ⟨f ((1, 0), 0) / c, -f ((0, 1), 0) / c, fun x => ?_⟩
  have hsub_le : ∀ ε : ℝ, 0 < ε → f (x0, -g x0) < f (x, -g x + ε) := fun ε hε =>
    hlt (x, -g x + ε) (by simp [epi, hε])
  have hle : f (x0, -g x0) ≤ f (x, -g x) := by
    by_contra hgt; push Not at hgt
    let δ := f (x0, -g x0) - f (x, -g x)
    have hε : 0 < δ / (2 * c) := div_pos (by linarith) (by linarith)
    have h1 := hsub_le (δ / (2 * c)) hε
    have hdiff : f (x, -g x + δ / (2 * c)) - f (x, -g x) = (δ / (2 * c)) * c := by
      have : ((x, -g x + δ / (2 * c)) : (ℝ × ℝ) × ℝ) - (x, -g x) = (δ / (2 * c)) • ((0, 0), 1) := by
        ext <;> simp
      rw [← map_sub, this, map_smul, smul_eq_mul]
    have : (δ / (2 * c)) * c = δ / 2 := by field_simp
    linarith
  have hdecomp : ((x, -g x) : (ℝ × ℝ) × ℝ) - (x0, -g x0) =
      (x.1 - x0.1) • ((1, 0), 0) + (x.2 - x0.2) • ((0, 1), 0) + (-g x + g x0) • ((0, 0), 1) := by
    ext <;> simp [sub_eq_add_neg, add_comm]
  have hlin : 0 ≤ (x.1 - x0.1) * f ((1, 0), 0) + (x.2 - x0.2) * f ((0, 1), 0) + (-g x + g x0) * c := by
    have : 0 ≤ f (((x, -g x) : (ℝ × ℝ) × ℝ) - (x0, -g x0)) := by rw [map_sub]; linarith
    rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul] at this
    simpa [smul_eq_mul] using this
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hmul : c * g x ≤ c * g x0 + f ((1, 0), 0) * (x.1 - x0.1) + f ((0, 1), 0) * (x.2 - x0.2) := by
    linarith
  have hdiv := (div_le_div_iff_of_pos_right hc_pos).mpr hmul
  have hl : c * g x / c = g x := by field_simp [hc_ne]
  have hr : (c * g x0 + f ((1, 0), 0) * (x.1 - x0.1) + f ((0, 1), 0) * (x.2 - x0.2)) / c =
      g x0 + (f ((1, 0), 0) / c) * (x.1 - x0.1) - (-f ((0, 1), 0) / c) * (x.2 - x0.2) := by
    field_simp [hc_ne]; ring
  rw [hl, hr] at hdiv
  exact hdiv

theorem Conjectures.Goldbach.Hpz76mUniversal : (by
  classical
  exact
    ∀ (I : Finset ℕ) (a b : ℕ → ℝ),
      let C := I.powerset.filter fun A => ∃ t p : ℝ, A = I.filter fun i => p < a i + t*b i
      let ok := fun (g : ℝ × ℝ → ℝ) (A : Finset ℕ) =>
        (∑ i ∈ A, a i) ≤ g ((A.card:ℝ), ∑ i ∈ A, b i)
      C.card ≤ 1 + I.card + Nat.choose I.card 2 ∧
        ∀ F ⊆ I.powerset,
          ((∀ g : ℝ × ℝ → ℝ, ConcaveOn ℝ Set.univ g →
            (∀ A ∈ F, ok g A) → ∀ A ⊆ I, ok g A) ↔ C ⊆ F)) := by
  classical
  intro I a b C ok
  refine ⟨card_affine_2d_le I a b, fun F hFsub => ⟨?_, ?_⟩⟩
  · -- Necessity: if F certifies every concave g, then C ⊆ F.
    intro hcert A hAC
    by_contra hA_notF
    have hAsub : A ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hAC).1
    obtain ⟨t, p, hAeq⟩ := (Finset.mem_filter.mp hAC).2
    -- Shift p slightly up so no element of I ties with p.
    have hex_p' : ∃ p' : ℝ, ∀ i ∈ I, (i ∈ A → p' < a i + t * b i) ∧ (i ∉ A → a i + t * b i < p') := by
      by_cases hAne : A.Nonempty
      · let gaps := A.image fun i => a i + t * b i - p
        have hgne : gaps.Nonempty := hAne.image _
        let δ := gaps.min' hgne
        have hδ_pos : 0 < δ := by
          obtain ⟨i, hiA, heq⟩ := Finset.mem_image.mp (gaps.min'_mem hgne)
          have hlt : p < a i + t * b i := by
            have : i ∈ A := hiA; rw [hAeq] at this; exact (Finset.mem_filter.mp this).2
          linarith
        refine ⟨p + δ / 2, fun i hiI => ⟨?_, ?_⟩⟩
        · intro hiA
          have hge : δ ≤ a i + t * b i - p :=
            gaps.min'_le _ (Finset.mem_image.mpr ⟨i, hiA, rfl⟩)
          linarith
        · intro hnot
          have hle : a i + t * b i ≤ p := by
            by_contra hgt; push Not at hgt
            exact hnot (by rw [hAeq]; exact Finset.mem_filter.mpr ⟨hiI, hgt⟩)
          linarith
      · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
        refine ⟨p + 1, fun i hiI => ⟨fun h => by simp [hAempty] at h, fun _ => ?_⟩⟩
        have hle : a i + t * b i ≤ p := by
          by_contra hgt; push Not at hgt
          have : i ∈ A := by rw [hAeq]; exact Finset.mem_filter.mpr ⟨hiI, hgt⟩
          simp [hAempty] at this
        linarith
    obtain ⟨p', hp'⟩ := hex_p'
    -- Pick margin ε > 0 smaller than |a i + t*b i - p'| for all i ∈ I.
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ I, ε ≤ |a i + t * b i - p'| := by
      by_cases hIne : I.Nonempty
      · let absGaps := I.image fun i => |a i + t * b i - p'|
        have hne : absGaps.Nonempty := hIne.image _
        refine ⟨absGaps.min' hne, ?_, fun i hiI => absGaps.min'_le _ (Finset.mem_image.mpr ⟨i, hiI, rfl⟩)⟩
        obtain ⟨i, hiI, heq⟩ := Finset.mem_image.mp (absGaps.min'_mem hne)
        rw [← heq]
        by_cases hiA : i ∈ A
        · exact abs_pos.mpr (ne_of_gt (by linarith [(hp' i hiI).1 hiA]))
        · exact abs_pos.mpr (ne_of_lt (by linarith [(hp' i hiI).2 hiA]))
      · exact ⟨1, by norm_num, fun i hiI => absurd ⟨i, hiI⟩ hIne⟩
    obtain ⟨ε, hε_pos, hε_le⟩ := hex_eps
    let s : ℕ → ℝ := fun i => a i + t * b i - p'
    let M : ℝ := ∑ i ∈ A, s i
    let g : ℝ × ℝ → ℝ := fun z => M - ε / 2 + p' * z.1 - t * z.2
    have hg_conc : ConcaveOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
      dsimp only [g, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      have : u * (M - ε / 2) + v * (M - ε / 2) = M - ε / 2 := by rw [← add_mul, huv, one_mul]
      linarith
    have hscore_eq : ∀ B ⊆ I,
        (∑ i ∈ B, a i) - g ((B.card : ℝ), ∑ i ∈ B, b i) = (∑ i ∈ B, s i) - M + ε / 2 := by
      intro B _
      dsimp only [g, s]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have hF_ok : ∀ B ∈ F, ok g B := by
      intro B hBF
      have hBsub : B ⊆ I := Finset.mem_powerset.mp (hFsub hBF)
      have hBneA : B ≠ A := fun h => hA_notF (h ▸ hBF)
      have hdiff_ne : ((B \ A) ∪ (A \ B)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro heq
        apply hBneA
        ext i
        constructor
        · intro hiB; by_contra hiA
          have : i ∈ (B \ A) ∪ (A \ B) := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiB, hiA⟩)
          simp [heq] at this
        · intro hiA; by_contra hiB
          have : i ∈ (B \ A) ∪ (A \ B) := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hiA, hiB⟩)
          simp [heq] at this
      have hgap : ∑ i ∈ B, s i ≤ M - ε := by
        have hdecomp : M - ∑ i ∈ B, s i = (∑ i ∈ A \ B, s i) + ∑ i ∈ B \ A, (-s i) := by
          have hA_split : ∑ i ∈ A, s i = (∑ i ∈ A ∩ B, s i) + ∑ i ∈ A \ B, s i := by
            rw [← Finset.sum_union (Disjoint.mono_left Finset.inter_subset_right Finset.disjoint_sdiff),
              Finset.union_comm, Finset.sdiff_union_inter]
          have hB_split : ∑ i ∈ B, s i = (∑ i ∈ B ∩ A, s i) + ∑ i ∈ B \ A, s i := by
            rw [← Finset.sum_union (Disjoint.mono_left Finset.inter_subset_right Finset.disjoint_sdiff),
              Finset.union_comm, Finset.sdiff_union_inter]
          rw [Finset.inter_comm B A] at hB_split
          simp only [Finset.sum_neg_distrib]
          linarith
        have hpos_all : ∀ i ∈ (A \ B) ∪ (B \ A), 0 ≤ if i ∈ A \ B then s i else -s i := by
          intro i hi
          rcases Finset.mem_union.mp hi with h | h
          · rw [ite_eq_left h]
            have hiA := (Finset.mem_sdiff.mp h).1
            linarith [(hp' i (hAsub hiA)).1 hiA]
          · have hnot : i ∉ A \ B := fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp h).1
            rw [ite_eq_right hnot]
            have hiB := (Finset.mem_sdiff.mp h).1
            have hniA := (Finset.mem_sdiff.mp h).2
            linarith [(hp' i (hBsub hiB)).2 hniA]
        obtain ⟨i0, hi0⟩ := hdiff_ne
        have hle_i0 : ε ≤ if i0 ∈ A \ B then s i0 else -s i0 := by
          rcases Finset.mem_union.mp hi0 with h | h
          · have hnot : i0 ∉ A \ B := fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp h).1
            rw [ite_eq_right hnot]
            have hiB := (Finset.mem_sdiff.mp h).1
            have hniA := (Finset.mem_sdiff.mp h).2
            have hneg : s i0 < 0 := by linarith [(hp' i0 (hBsub hiB)).2 hniA]
            have habs := hε_le i0 (hBsub hiB)
            rw [abs_of_neg hneg] at habs
            exact habs
          · rw [ite_eq_left h]
            have hiA := (Finset.mem_sdiff.mp h).1
            have hpos : 0 < s i0 := by linarith [(hp' i0 (hAsub hiA)).1 hiA]
            have habs := hε_le i0 (hAsub hiA)
            rw [abs_of_pos hpos] at habs
            exact habs
        have hdisj : Disjoint (A \ B) (B \ A) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        have hsum_eq : (∑ i ∈ (A \ B) ∪ (B \ A), if i ∈ A \ B then s i else -s i) =
            (∑ i ∈ A \ B, s i) + ∑ i ∈ B \ A, (-s i) := by
          rw [Finset.sum_union hdisj]
          congr 1
          · exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
          · exact Finset.sum_congr rfl fun i hi => ite_eq_right (fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp hi).1)
        have hi0' : i0 ∈ (A \ B) ∪ (B \ A) := by
          rcases Finset.mem_union.mp hi0 with h | h
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ h
        have hge : ε ≤ (∑ i ∈ (A \ B) ∪ (B \ A), if i ∈ A \ B then s i else -s i) :=
          hle_i0.trans (Finset.single_le_sum hpos_all hi0')
        linarith
      dsimp only [ok]
      have hsc := hscore_eq B hBsub
      linarith
    have hA_ok := hcert g hg_conc hF_ok A hAsub
    dsimp only [ok] at hA_ok
    have hsc := hscore_eq A hAsub
    linarith
  · -- Sufficiency: if C ⊆ F, then F certifies every concave g.
    intro hCF g hg_conc hF_ok A0 hA0sub
    by_contra hviol
    dsimp only [ok] at hviol
    push Not at hviol
    let x0 : ℝ × ℝ := ((A0.card : ℝ), ∑ i ∈ A0, b i)
    obtain ⟨p, t, hsup⟩ := concave_supporting_affine hg_conc x0
    let Astar := I.filter fun i => p < a i + t * b i
    have hAstar_C : Astar ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ⟨t, p, rfl⟩⟩
    have hAstar_ok : ok g Astar := hF_ok Astar (hCF hAstar_C)
    have hmax : (∑ i ∈ A0, (a i + t * b i - p)) ≤ ∑ i ∈ Astar, (a i + t * b i - p) := by
      have h1 : ∑ i ∈ A0, (a i + t * b i - p) ≤ ∑ i ∈ A0 ∩ Astar, (a i + t * b i - p) := by
        have hsplit : ∑ i ∈ A0, (a i + t * b i - p) =
            (∑ i ∈ A0 ∩ Astar, (a i + t * b i - p)) + ∑ i ∈ A0 \ Astar, (a i + t * b i - p) := by
          rw [← Finset.sum_union (Disjoint.mono_left Finset.inter_subset_right Finset.disjoint_sdiff),
            Finset.union_comm, Finset.sdiff_union_inter]
        rw [hsplit]
        have hdiff_le : ∑ i ∈ A0 \ Astar, (a i + t * b i - p) ≤ 0 := by
          refine Finset.sum_nonpos fun i hi => ?_
          have hiI := hA0sub (Finset.mem_sdiff.mp hi).1
          have hnot := (Finset.mem_sdiff.mp hi).2
          have : ¬ (p < a i + t * b i) := fun hlt =>
            hnot (Finset.mem_filter.mpr ⟨hiI, hlt⟩)
          linarith
        linarith
      have h2 : ∑ i ∈ A0 ∩ Astar, (a i + t * b i - p) ≤ ∑ i ∈ Astar, (a i + t * b i - p) := by
        have hsplit : ∑ i ∈ Astar, (a i + t * b i - p) =
            (∑ i ∈ Astar ∩ A0, (a i + t * b i - p)) + ∑ i ∈ Astar \ A0, (a i + t * b i - p) := by
          rw [← Finset.sum_union (Disjoint.mono_left Finset.inter_subset_right Finset.disjoint_sdiff),
            Finset.union_comm, Finset.sdiff_union_inter]
        rw [hsplit, Finset.inter_comm Astar A0]
        have hdiff_ge : 0 ≤ ∑ i ∈ Astar \ A0, (a i + t * b i - p) := by
          refine Finset.sum_nonneg fun i hi => ?_
          have hlt := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
          linarith
        linarith
      exact h1.trans h2
    have hsup_star := hsup ((Astar.card : ℝ), ∑ i ∈ Astar, b i)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hmax
    dsimp only [ok] at hAstar_ok
    dsimp only [x0] at hsup_star
    linarith
