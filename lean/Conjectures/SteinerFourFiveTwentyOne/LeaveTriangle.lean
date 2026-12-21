import Mathlib

namespace Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux

private lemma exists_three {α : Type*} [DecidableEq α] {S : Finset α} (hS : 3 ≤ S.card) :
    ∃ A B C : α, A ∈ S ∧ B ∈ S ∧ C ∈ S ∧ A ≠ B ∧ B ≠ C ∧ C ≠ A := by
  have h0 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA⟩ := h0
  let S1 := S.erase A
  have hS1_card : S1.card + 1 = S.card := Finset.card_erase_add_one hA
  have h1 : S1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hB1⟩ := h1
  let S2 := S1.erase B
  have hS2_card : S2.card + 1 = S1.card := Finset.card_erase_add_one hB1
  have h2 : S2.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨C, hC2⟩ := h2
  obtain ⟨hBA, hBS⟩ := Finset.mem_erase.mp hB1
  obtain ⟨hCB, hCS1⟩ := Finset.mem_erase.mp hC2
  obtain ⟨hCA, hCS⟩ := Finset.mem_erase.mp hCS1
  exact ⟨A, B, C, hA, hBS, hCS, hBA.symm, hCB.symm, hCA⟩

private lemma inter_card_ne_four {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hX : X.card = 4) (hY : Y.card = 4) (hne : X ≠ Y) : (X ∩ Y).card ≠ 4 := by
  intro h4
  have h1 : X ∩ Y = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have h2 : X ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (h1.symm.trans h2)

private lemma inter_card_eq_three_of_superset {α : Type*} [DecidableEq α] {T X Y : Finset α}
    (hT : T.card = 3) (hX : X.card = 4) (hY : Y.card = 4)
    (hTX : T ⊆ X) (hTY : T ⊆ Y) (hne : X ≠ Y) : (X ∩ Y).card = 3 := by
  have hlo : 3 ≤ (X ∩ Y).card := by
    rw [← hT]
    exact Finset.card_le_card (Finset.subset_inter hTX hTY)
  have hhi : (X ∩ Y).card ≤ 4 := by
    rw [← hX]
    exact Finset.card_le_card Finset.inter_subset_left
  have hne4 : (X ∩ Y).card ≠ 4 := inter_card_ne_four hX hY hne
  omega

private lemma inter_card_eq_three_of_subset {α : Type*} [DecidableEq α] {F X Y : Finset α}
    (hF : F.card = 5) (hX : X.card = 4) (hY : Y.card = 4)
    (hXF : X ⊆ F) (hYF : Y ⊆ F) (hne : X ≠ Y) : (X ∩ Y).card = 3 := by
  have hu : (X ∪ Y).card ≤ 5 := by
    rw [← hF]
    exact Finset.card_le_card (Finset.union_subset hXF hYF)
  have hsum : (X ∪ Y).card + (X ∩ Y).card = X.card + Y.card :=
    Finset.card_union_add_card_inter X Y
  have hhi : (X ∩ Y).card ≤ 4 := by
    rw [← hX]
    exact Finset.card_le_card Finset.inter_subset_left
  have hne4 : (X ∩ Y).card ≠ 4 := inter_card_ne_four hX hY hne
  omega

end Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux

theorem Conjectures.SteinerFourFiveTwentyOne.LeaveTriangle : (by
    classical
    exact
      ∀ L : Finset (Finset (Fin 21)), (∀ Q ∈ L, Q.card = 4) →
      ((∃ A ∈ L, ∃ B ∈ L, ∃ C ∈ L,
          (A ∩ B).card = 3 ∧ (B ∩ C).card = 3 ∧ (C ∩ A).card = 3) ↔
        (∃ T : Finset (Fin 21), T.card = 3 ∧ 3 ≤ (L.filter (fun Q => T ⊆ Q)).card) ∨
        (∃ F : Finset (Fin 21), F.card = 5 ∧ 3 ≤ (L.filter (fun Q => Q ⊆ F)).card))) := by
  classical
  intro L hL
  constructor
  · rintro ⟨A, hAL, B, hBL, C, hCL, hAB, hBC, hCA⟩
    have hA4 : A.card = 4 := hL A hAL
    have hB4 : B.card = 4 := hL B hBL
    have hC4 : C.card = 4 := hL C hCL
    have hAB_ne : A ≠ B := by
      rintro rfl
      rw [Finset.inter_self, hA4] at hAB
      omega
    have hBC_ne : B ≠ C := by
      rintro rfl
      rw [Finset.inter_self, hB4] at hBC
      omega
    have hCA_ne : C ≠ A := by
      rintro rfl
      rw [Finset.inter_self, hC4] at hCA
      omega
    have htriple_card : ({A, B, C} : Finset (Finset (Fin 21))).card = 3 := by
      have hA_not : A ∉ ({B, C} : Finset (Finset (Fin 21))) := by
        simp [hAB_ne, hCA_ne.symm]
      have hB_not : B ∉ ({C} : Finset (Finset (Fin 21))) := by
        simp [hBC_ne]
      simp [hA_not, hB_not]
    let D := A ∩ B
    by_cases hDC : D ⊆ C
    · left
      refine ⟨D, hAB, ?_⟩
      rw [← htriple_card]
      apply Finset.card_le_card
      intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ1
      · exact Finset.mem_filter.mpr ⟨hAL, Finset.inter_subset_left⟩
      · rcases Finset.mem_insert.mp hQ1 with rfl | hQ2
        · exact Finset.mem_filter.mpr ⟨hBL, Finset.inter_subset_right⟩
        · rw [Finset.mem_singleton.mp hQ2]
          exact Finset.mem_filter.mpr ⟨hCL, hDC⟩
    · right
      let F := A ∪ B
      have hD3 : D.card = 3 := hAB
      have hF5 : F.card = 5 := by
        have hsum : F.card + (A ∩ B).card = A.card + B.card :=
          Finset.card_union_add_card_inter A B
        omega
      have hCD_le2 : (C ∩ D).card ≤ 2 := by
        have hle3 : (C ∩ D).card ≤ 3 := by
          rw [← hD3]
          exact Finset.card_le_card Finset.inter_subset_right
        have hne3 : (C ∩ D).card ≠ 3 := by
          intro h3
          have heq : C ∩ D = D :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          apply hDC
          intro x hx
          rw [← heq] at hx
          exact (Finset.mem_inter.mp hx).1
        omega
      have hCF : C ⊆ F := by
        have hinter_eq : (C ∩ A) ∩ (C ∩ B) = C ∩ D := by
          ext x
          simp only [D, Finset.mem_inter]
          tauto
        have hCB : (C ∩ B).card = 3 := by
          rw [Finset.inter_comm]
          exact hBC
        have hsum : ((C ∩ A) ∪ (C ∩ B)).card + ((C ∩ A) ∩ (C ∩ B)).card =
            (C ∩ A).card + (C ∩ B).card :=
          Finset.card_union_add_card_inter (C ∩ A) (C ∩ B)
        rw [hinter_eq, hCA, hCB] at hsum
        have hsubC : (C ∩ A) ∪ (C ∩ B) ⊆ C :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hle4 : ((C ∩ A) ∪ (C ∩ B)).card ≤ 4 := by
          rw [← hC4]
          exact Finset.card_le_card hsubC
        have heqC : (C ∩ A) ∪ (C ∩ B) = C :=
          Finset.eq_of_subset_of_card_le hsubC (by omega)
        intro x hx
        rw [← heqC] at hx
        rcases Finset.mem_union.mp hx with hxA | hxB
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp hxA).2
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp hxB).2
      refine ⟨F, hF5, ?_⟩
      rw [← htriple_card]
      apply Finset.card_le_card
      intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ1
      · exact Finset.mem_filter.mpr ⟨hAL, Finset.subset_union_left⟩
      · rcases Finset.mem_insert.mp hQ1 with rfl | hQ2
        · exact Finset.mem_filter.mpr ⟨hBL, Finset.subset_union_right⟩
        · rw [Finset.mem_singleton.mp hQ2]
          exact Finset.mem_filter.mpr ⟨hCL, hCF⟩
  · rintro (⟨T, hT3, hcard⟩ | ⟨F, hF5, hcard⟩)
    · obtain ⟨A, B, C, hA, hB, hC, hAB_ne, hBC_ne, hCA_ne⟩ :=
        Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux.exists_three hcard
      obtain ⟨hAL, hTA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hBL, hTB⟩ := Finset.mem_filter.mp hB
      obtain ⟨hCL, hTC⟩ := Finset.mem_filter.mp hC
      refine ⟨A, hAL, B, hBL, C, hCL, ?_, ?_, ?_⟩
      · exact Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux.inter_card_eq_three_of_superset
          hT3 (hL A hAL) (hL B hBL) hTA hTB hAB_ne
      · exact Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux.inter_card_eq_three_of_superset
          hT3 (hL B hBL) (hL C hCL) hTB hTC hBC_ne
      · exact Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux.inter_card_eq_three_of_superset
          hT3 (hL C hCL) (hL A hAL) hTC hTA hCA_ne
    · obtain ⟨A, B, C, hA, hB, hC, hAB_ne, hBC_ne, hCA_ne⟩ :=
        Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux.exists_three hcard
      obtain ⟨hAL, hAF⟩ := Finset.mem_filter.mp hA
      obtain ⟨hBL, hBF⟩ := Finset.mem_filter.mp hB
      obtain ⟨hCL, hCF⟩ := Finset.mem_filter.mp hC
      refine ⟨A, hAL, B, hBL, C, hCL, ?_, ?_, ?_⟩
      · exact Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux.inter_card_eq_three_of_subset
          hF5 (hL A hAL) (hL B hBL) hAF hBF hAB_ne
      · exact Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux.inter_card_eq_three_of_subset
          hF5 (hL B hBL) (hL C hCL) hBF hCF hBC_ne
      · exact Conjectures.SteinerFourFiveTwentyOne.LeaveTriangleAux.inter_card_eq_three_of_subset
          hF5 (hL C hCL) (hL A hAL) hCF hAF hCA_ne
