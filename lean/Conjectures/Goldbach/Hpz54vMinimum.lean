import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Based on Le Cao, PRIME-POWER-BINS.md:
https://github.com/fchvvjchvccj-cmyk/gdbhmath/blob/7bddaaa40d8954ca7ef9bfb68ac73c4b9611abdc/docs/assets/PRIME-POWER-BINS.md
-/

theorem Conjectures.Goldbach.Hpz54vMinimum : (by
  classical
  exact
    ∀ (L R : Finset ℕ) (m n : ℕ) (w : ℕ → ℚ), m ≤ L.card → n ≤ R.card →
      let lo := m+n-(L ∪ R).card
      let hi := min (min m n) (L ∩ R).card
      let k := ((L ∩ R).filter (fun i => w i < 0)).card
      ∃ A ⊆ L, ∃ B ⊆ R, A.card = m ∧ B.card = n ∧
        (A ∩ B).card = max lo (min hi k) ∧
        ∀ C ⊆ L, ∀ D ⊆ R, C.card = m → D.card = n →
          (∑ i ∈ A ∩ B, w i) ≤ ∑ i ∈ C ∩ D, w i) := by
  classical
  intro L R m n w hmL hnR lo hi k
  let r := max lo (min hi k)
  have hlo_hi : lo ≤ hi := by
    have hcardU : (L ∪ R).card + (L ∩ R).card = L.card + R.card := Finset.card_union_add_card_inter L R
    have hLU : L.card ≤ (L ∪ R).card := Finset.card_le_card Finset.subset_union_left
    have hRU : R.card ≤ (L ∪ R).card := Finset.card_le_card Finset.subset_union_right
    dsimp [lo, hi]
    omega
  have hr_lo : lo ≤ r := le_max_left _ _
  have hmin_le_hi : min hi k ≤ hi := min_le_left _ _
  have hr_le_hi : r ≤ hi := max_le hlo_hi hmin_le_hi
  have hr_LR : r ≤ (L ∩ R).card := hr_le_hi.trans (min_le_right _ _)
  have hr_m : r ≤ m := hr_le_hi.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_n : r ≤ n := hr_le_hi.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hPne : ((L ∩ R).powersetCard r).Nonempty := by
    obtain ⟨E, hELR, hEr⟩ := Finset.exists_subset_card_eq hr_LR
    exact ⟨E, Finset.mem_powersetCard.mpr ⟨hELR, hEr⟩⟩
  obtain ⟨E, hEP, hEmin⟩ := Finset.exists_min_image ((L ∩ R).powersetCard r) (fun S => ∑ i ∈ S, w i) hPne
  obtain ⟨hELR, hEr⟩ := Finset.mem_powersetCard.mp hEP
  let M := (L ∩ R) \ E
  have hMcard : M.card = (L ∩ R).card - r := by
    dsimp [M]; rw [← hEr]; exact Finset.card_sdiff_of_subset hELR
  have hLcard_split : L.card = (L \ R).card + (L ∩ R).card := by
    have hdisj : Disjoint (L \ R) (L ∩ R) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hu : (L \ R) ∪ (L ∩ R) = L := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    conv_lhs => rw [← hu]
    exact Finset.card_union_of_disjoint hdisj
  have hRcard_split : R.card = (R \ L).card + (L ∩ R).card := by
    have hdisj : Disjoint (R \ L) (L ∩ R) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
    have hu : (R \ L) ∪ (L ∩ R) = R := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    conv_lhs => rw [← hu]
    exact Finset.card_union_of_disjoint hdisj
  have hUcard : (L ∪ R).card = (L \ R).card + (R \ L).card + (L ∩ R).card := by
    have := Finset.card_union_add_card_inter L R
    omega
  let a1 := min (m - r) (L \ R).card
  let a2 := (m - r) - a1
  have ha1_le : a1 ≤ (L \ R).card := min_le_right _ _
  have ha2_le_M : a2 ≤ M.card := by
    dsimp [a1, a2]
    omega
  obtain ⟨A1, hA1_sub, hA1_card⟩ := Finset.exists_subset_card_eq ha1_le
  obtain ⟨M1, hM1_sub, hM1_card⟩ := Finset.exists_subset_card_eq ha2_le_M
  let M2 := M \ M1
  have hM2_card : M2.card = M.card - a2 := by
    dsimp [M2]; rw [Finset.card_sdiff_of_subset hM1_sub, hM1_card]
  have hsum_avail : (m - r) + (n - r) ≤ (L \ R).card + (R \ L).card + M.card := by
    dsimp [lo] at hr_lo
    omega
  let b1 := min (n - r) (R \ L).card
  let b2 := (n - r) - b1
  have hb1_le : b1 ≤ (R \ L).card := min_le_right _ _
  have hb2_le_M2 : b2 ≤ M2.card := by
    dsimp [b1, b2]
    omega
  obtain ⟨B1, hB1_sub, hB1_card⟩ := Finset.exists_subset_card_eq hb1_le
  obtain ⟨M2', hM2'_sub, hM2'_card⟩ := Finset.exists_subset_card_eq hb2_le_M2
  let A := E ∪ A1 ∪ M1
  let B := E ∪ B1 ∪ M2'
  have hAL : A ⊆ L := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_union.mp hx1 with hxE | hxA1
      · exact (Finset.mem_inter.mp (hELR hxE)).1
      · exact (Finset.mem_sdiff.mp (hA1_sub hxA1)).1
    · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hM1_sub hx2)).1).1
  have hBR : B ⊆ R := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_union.mp hx1 with hxE | hxB1
      · exact (Finset.mem_inter.mp (hELR hxE)).2
      · exact (Finset.mem_sdiff.mp (hB1_sub hxB1)).1
    · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hM2'_sub hx2)).1).1).2
  have hd_EA1 : Disjoint E A1 := by
    rw [Finset.disjoint_left]; intro x hxE hxA1
    exact (Finset.mem_sdiff.mp (hA1_sub hxA1)).2 (Finset.mem_inter.mp (hELR hxE)).2
  have hd_EM1 : Disjoint (E ∪ A1) M1 := by
    rw [Finset.disjoint_left]; intro x hx1 hxM1
    rcases Finset.mem_union.mp hx1 with hxE | hxA1
    · exact (Finset.mem_sdiff.mp (hM1_sub hxM1)).2 hxE
    · exact (Finset.mem_sdiff.mp (hA1_sub hxA1)).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hM1_sub hxM1)).1).2
  have hAC : A.card = m := by
    dsimp [A]
    rw [Finset.card_union_of_disjoint hd_EM1, Finset.card_union_of_disjoint hd_EA1, hEr, hA1_card, hM1_card]
    dsimp [a1, a2]
    omega
  have hd_EB1 : Disjoint E B1 := by
    rw [Finset.disjoint_left]; intro x hxE hxB1
    exact (Finset.mem_sdiff.mp (hB1_sub hxB1)).2 (Finset.mem_inter.mp (hELR hxE)).1
  have hd_EM2' : Disjoint (E ∪ B1) M2' := by
    rw [Finset.disjoint_left]; intro x hx1 hxM2'
    rcases Finset.mem_union.mp hx1 with hxE | hxB1
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hM2'_sub hxM2')).1).2 hxE
    · exact (Finset.mem_sdiff.mp (hB1_sub hxB1)).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hM2'_sub hxM2')).1).1).1
  have hBC : B.card = n := by
    dsimp [B]
    rw [Finset.card_union_of_disjoint hd_EM2', Finset.card_union_of_disjoint hd_EB1, hEr, hB1_card, hM2'_card]
    dsimp [b1, b2]
    omega
  have hAB_eq : A ∩ B = E := by
    ext x
    simp only [A, B, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hxE | hxA1) | hxM1, (hxE2 | hxB1) | hxM2'⟩
      · exact hxE
      · exact hxE
      · exact hxE
      · exact hxE2
      · exfalso; exact (Finset.mem_sdiff.mp (hA1_sub hxA1)).2 (Finset.mem_sdiff.mp (hB1_sub hxB1)).1
      · exfalso; exact (Finset.mem_sdiff.mp (hA1_sub hxA1)).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hM2'_sub hxM2')).1).1).2
      · exact hxE2
      · exfalso; exact (Finset.mem_sdiff.mp (hB1_sub hxB1)).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hM1_sub hxM1)).1).1
      · exfalso; exact (Finset.mem_sdiff.mp (hM2'_sub hxM2')).2 hxM1
    · intro hxE
      exact ⟨Or.inl (Or.inl hxE), Or.inl (Or.inl hxE)⟩
  refine ⟨A, hAL, B, hBR, hAC, hBC, ?_, ?_⟩
  · rw [hAB_eq, hEr]
  · intro C hCL D hDR hCC hDC
    rw [hAB_eq]
    let F := C ∩ D
    have hFLR : F ⊆ L ∩ R := Finset.inter_subset_inter hCL hDR
    have hF_lo : lo ≤ F.card := by
      have hU : (C ∪ D).card ≤ (L ∪ R).card := Finset.card_le_card (Finset.union_subset_union hCL hDR)
      have hCU := Finset.card_union_add_card_inter C D
      dsimp [lo, F]
      omega
    have hF_hi : F.card ≤ hi := by
      have h1 : F.card ≤ m := hCC ▸ Finset.card_le_card Finset.inter_subset_left
      have h2 : F.card ≤ n := hDC ▸ Finset.card_le_card Finset.inter_subset_right
      have h3 : F.card ≤ (L ∩ R).card := Finset.card_le_card hFLR
      dsimp [hi]
      exact le_min (le_min h1 h2) h3
    rcases lt_trichotomy F.card r with hlt | heq | hgt
    · have hrk : r ≤ k := by dsimp [r]; omega
      let Neg := (L ∩ R).filter (fun i => w i < 0)
      have hNeg_sub : Neg ⊆ L ∩ R := Finset.filter_subset _ _
      have hNeg_diff : r - F.card ≤ (Neg \ F).card := by
        have h1 : (Neg ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
        have h2 : (Neg \ F).card + (Neg ∩ F).card = Neg.card := Finset.card_sdiff_add_card_inter Neg F
        have hNeg_card : Neg.card = k := rfl
        rw [hNeg_card] at h2
        omega
      obtain ⟨G, hG_sub, hG_card⟩ := Finset.exists_subset_card_eq hNeg_diff
      have hd_FG : Disjoint F G := by
        rw [Finset.disjoint_left]; intro x hxF hxG
        exact (Finset.mem_sdiff.mp (hG_sub hxG)).2 hxF
      have hFG_LR : F ∪ G ⊆ L ∩ R :=
        Finset.union_subset hFLR (hG_sub.trans (Finset.sdiff_subset.trans hNeg_sub))
      have hFG_card : (F ∪ G).card = r := by
        rw [Finset.card_union_of_disjoint hd_FG, hG_card]; omega
      have hmin1 := hEmin (F ∪ G) (Finset.mem_powersetCard.mpr ⟨hFG_LR, hFG_card⟩)
      have hG_le0 : ∑ i ∈ G, w i ≤ 0 := Finset.sum_nonpos fun i hi =>
        le_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hG_sub hi)).1).2
      rw [Finset.sum_union hd_FG] at hmin1
      linarith
    · exact hEmin F (Finset.mem_powersetCard.mpr ⟨hFLR, heq⟩)
    · have hkr : k ≤ r := by
        have hm1 : min hi k < hi := lt_of_le_of_lt (le_max_right lo _) (lt_of_lt_of_le hgt hF_hi)
        rw [min_lt_iff] at hm1
        rcases hm1 with h | h
        · exact False.elim (lt_irrefl hi h)
        · exact le_trans (le_of_eq (min_eq_right (le_of_lt h)).symm) (le_max_right lo _)
      let FNeg := F.filter (fun i => w i < 0)
      have hFNeg_le : FNeg.card ≤ k := by
        dsimp [k, FNeg]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hFLR)
      have hFNeg_sub : FNeg ⊆ F := Finset.filter_subset _ _
      have hFdiff : r - FNeg.card ≤ (F \ FNeg).card := by
        have := Finset.card_sdiff_add_card_inter F FNeg
        have h1 : F ∩ FNeg = FNeg := Finset.inter_eq_right.mpr hFNeg_sub
        rw [h1] at this
        omega
      obtain ⟨G, hG_sub, hG_card⟩ := Finset.exists_subset_card_eq hFdiff
      have hd_FNegG : Disjoint FNeg G := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (hG_sub hx2)).2 hx1
      have hF0_sub : FNeg ∪ G ⊆ F := Finset.union_subset hFNeg_sub (hG_sub.trans Finset.sdiff_subset)
      have hF0_card : (FNeg ∪ G).card = r := by
        rw [Finset.card_union_of_disjoint hd_FNegG, hG_card]; omega
      have hmin1 := hEmin (FNeg ∪ G) (Finset.mem_powersetCard.mpr ⟨hF0_sub.trans hFLR, hF0_card⟩)
      have hrest_ge0 : 0 ≤ ∑ i ∈ F \ (FNeg ∪ G), w i := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hiF : i ∈ F := (Finset.mem_sdiff.mp hi).1
        have hinot : i ∉ FNeg := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
        by_contra hlt0
        exact hinot (Finset.mem_filter.mpr ⟨hiF, lt_of_not_ge hlt0⟩)
      have hFsplit : ∑ i ∈ F, w i = (∑ i ∈ FNeg ∪ G, w i) + ∑ i ∈ F \ (FNeg ∪ G), w i := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hF0_sub]
      linarith
