import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators

private lemma card_union_four {α : Type*} [DecidableEq α] (a b c d : Finset α)
    (hab : Disjoint a b) (hac : Disjoint a c) (had : Disjoint a d)
    (hbc : Disjoint b c) (hbd : Disjoint b d) (hcd : Disjoint c d) :
    (a ∪ b ∪ c ∪ d).card = a.card + b.card + c.card + d.card := by
  have habc : Disjoint (a ∪ b) c := by
    rw [Finset.disjoint_left]
    intro x hx hxc
    rcases Finset.mem_union.1 hx with hxa | hxb
    · exact (Finset.disjoint_left.mp hac) hxa hxc
    · exact (Finset.disjoint_left.mp hbc) hxb hxc
  have habcd : Disjoint (a ∪ b ∪ c) d := by
    rw [Finset.disjoint_left]
    intro x hx hxd
    rcases Finset.mem_union.1 hx with hxab | hxc
    · rcases Finset.mem_union.1 hxab with hxa | hxb
      · exact (Finset.disjoint_left.mp had) hxa hxd
      · exact (Finset.disjoint_left.mp hbd) hxb hxd
    · exact (Finset.disjoint_left.mp hcd) hxc hxd
  calc
    (a ∪ b ∪ c ∪ d).card = (a ∪ b ∪ c).card + d.card :=
      Finset.card_union_of_disjoint habcd
    _ = ((a ∪ b).card + c.card) + d.card := by rw [Finset.card_union_of_disjoint habc]
    _ = (a.card + b.card + c.card) + d.card := by rw [Finset.card_union_of_disjoint hab]
    _ = a.card + b.card + c.card + d.card := rfl

theorem Conjectures.Goldbach.Hph18aThreeRows : (by
  classical
  exact
    ∀ S A B : Finset ℤ, A ⊆ S → B ⊆ S →
    ∀ c u v t : ℕ,
    ((∃ C : Finset ℤ, C ⊆ S ∧ C.card = c ∧ (A ∩ C).card = u ∧
      (B ∩ C).card = v ∧ (A ∩ B ∩ C).card = t) ↔
    t ≤ (A ∩ B).card ∧ t ≤ u ∧ t ≤ v ∧
    u ≤ t + (A \ B).card ∧ v ≤ t + (B \ A).card ∧
    u + v ≤ c + t ∧ c + t ≤ u + v + (S \ (A ∪ B)).card)) := by
  classical
  intro S A B hAS hBS c u v t
  set R1 : Finset ℤ := A ∩ B with h1
  set R2 : Finset ℤ := A \ B with h2
  set R3 : Finset ℤ := B \ A with h3
  set R4 : Finset ℤ := S \ (A ∪ B) with h4
  have R1subA : R1 ⊆ A := by rw [h1]; exact Finset.inter_subset_left
  have R1subB : R1 ⊆ B := by rw [h1]; exact Finset.inter_subset_right
  have R1subS : R1 ⊆ S := subset_trans R1subA hAS
  have R2subA : R2 ⊆ A := by rw [h2]; exact Finset.sdiff_subset
  have R2subS : R2 ⊆ S := subset_trans R2subA hAS
  have R3subB : R3 ⊆ B := by rw [h3]; exact Finset.sdiff_subset
  have R3subS : R3 ⊆ S := subset_trans R3subB hBS
  have R4subS : R4 ⊆ S := by rw [h4]; exact Finset.sdiff_subset
  have h12 : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [h2] at hx2
    exact (Finset.mem_sdiff.1 hx2).2 (R1subB hx1)
  have h13 : Disjoint R1 R3 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    rw [h3] at hx3
    exact (Finset.mem_sdiff.1 hx3).2 (R1subA hx1)
  have h14 : Disjoint R1 R4 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx4
    rw [h4] at hx4
    exact (Finset.mem_sdiff.1 hx4).2 (Finset.mem_union.2 (Or.inl (R1subA hx1)))
  have h23 : Disjoint R2 R3 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    rw [h2] at hx2
    rw [h3] at hx3
    exact (Finset.mem_sdiff.1 hx2).2 (R3subB hx3)
  have h24 : Disjoint R2 R4 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx4
    rw [h2] at hx2
    rw [h4] at hx4
    exact (Finset.mem_sdiff.1 hx4).2 (Finset.mem_union.2 (Or.inl (Finset.mem_sdiff.1 hx2).1))
  have h34 : Disjoint R3 R4 := by
    rw [Finset.disjoint_left]
    intro x hx3 hx4
    rw [h3] at hx3
    rw [h4] at hx4
    exact (Finset.mem_sdiff.1 hx4).2 (Finset.mem_union.2 (Or.inr (Finset.mem_sdiff.1 hx3).1))
  have S_union : R1 ∪ R2 ∪ R3 ∪ R4 = S := by
    apply Finset.Subset.antisymm
    · intro x hx
      rcases Finset.mem_union.1 hx with hx123 | hx4
      · rcases Finset.mem_union.1 hx123 with hx12 | hx3
        · rcases Finset.mem_union.1 hx12 with hx1 | hx2
          · exact R1subS hx1
          · exact R2subS hx2
        · exact R3subS hx3
      · exact R4subS hx4
    · intro x hxS
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
        simp [h1, h2, h3, h4, hxA, hxB, hxS]
  have decomp : ∀ C : Finset ℤ, C ⊆ S →
      C.card = (C ∩ R1).card + (C ∩ R2).card + (C ∩ R3).card + (C ∩ R4).card ∧
      (A ∩ C).card = (C ∩ R1).card + (C ∩ R2).card ∧
      (B ∩ C).card = (C ∩ R1).card + (C ∩ R3).card ∧
      (A ∩ B ∩ C).card = (C ∩ R1).card := by
    intro C hCS
    have hC_split : C = (C ∩ R1) ∪ (C ∩ R2) ∪ (C ∩ R3) ∪ (C ∩ R4) := by
      ext x
      constructor
      · intro hx
        have hxU : x ∈ R1 ∪ R2 ∪ R3 ∪ R4 := by
          rw [S_union]
          exact hCS hx
        simp only [Finset.mem_union, Finset.mem_inter] at hxU ⊢
        tauto
      · intro hx
        simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢
        tauto
    have d12 : Disjoint (C ∩ R1) (C ∩ R2) :=
      h12.mono Finset.inter_subset_right Finset.inter_subset_right
    have d13 : Disjoint (C ∩ R1) (C ∩ R3) :=
      h13.mono Finset.inter_subset_right Finset.inter_subset_right
    have d14 : Disjoint (C ∩ R1) (C ∩ R4) :=
      h14.mono Finset.inter_subset_right Finset.inter_subset_right
    have d23 : Disjoint (C ∩ R2) (C ∩ R3) :=
      h23.mono Finset.inter_subset_right Finset.inter_subset_right
    have d24 : Disjoint (C ∩ R2) (C ∩ R4) :=
      h24.mono Finset.inter_subset_right Finset.inter_subset_right
    have d34 : Disjoint (C ∩ R3) (C ∩ R4) :=
      h34.mono Finset.inter_subset_right Finset.inter_subset_right
    have hC4 : C.card = (C ∩ R1).card + (C ∩ R2).card + (C ∩ R3).card + (C ∩ R4).card := by
      conv_lhs => rw [hC_split]
      exact card_union_four _ _ _ _ d12 d13 d14 d23 d24 d34
    have hACeq : A ∩ C = (C ∩ R1) ∪ (C ∩ R2) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, h1, h2]
      tauto
    have hAu : (A ∩ C).card = (C ∩ R1).card + (C ∩ R2).card := by
      rw [hACeq, Finset.card_union_of_disjoint d12]
    have hBCeq : B ∩ C = (C ∩ R1) ∪ (C ∩ R3) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, h1, h3]
      tauto
    have hBv : (B ∩ C).card = (C ∩ R1).card + (C ∩ R3).card := by
      rw [hBCeq, Finset.card_union_of_disjoint d13]
    have hABCeq : A ∩ B ∩ C = C ∩ R1 := by
      ext x
      simp only [Finset.mem_inter, h1]
      tauto
    have hABt : (A ∩ B ∩ C).card = (C ∩ R1).card := by rw [hABCeq]
    exact ⟨hC4, hAu, hBv, hABt⟩
  constructor
  · rintro ⟨C, hCS, hCc, hAu, hBv, hABt⟩
    obtain ⟨hC4, hAC4, hBC4, hABC4⟩ := decomp C hCS
    have htx : t = (C ∩ R1).card := by rw [← hABt, hABC4]
    have hx1R1 : (C ∩ R1).card ≤ R1.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hx2R2 : (C ∩ R2).card ≤ R2.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hx3R3 : (C ∩ R3).card ≤ R3.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hx4R4 : (C ∩ R4).card ≤ R4.card :=
      Finset.card_le_card Finset.inter_subset_right
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htx]
      exact hx1R1
    · rw [htx, ← hAu, hAC4]
      omega
    · rw [htx, ← hBv, hBC4]
      omega
    · rw [← hAu, hAC4, ← htx]
      omega
    · rw [← hBv, hBC4, ← htx]
      omega
    · rw [← hAu, ← hBv, hBC4, hAC4, ← htx, ← hCc, hC4]
      omega
    · rw [← hAu, ← hBv, hBC4, hAC4, ← htx, ← hCc, hC4]
      omega
  · rintro ⟨ht1, htu, htv, hu2, hv3, huv, hcu⟩
    have htu' : t ≤ u := htu
    have htv' : t ≤ v := htv
    have hx2le : u - t ≤ R2.card := by omega
    have hx3le : v - t ≤ R3.card := by omega
    have hx4le : c + t - u - v ≤ R4.card := by omega
    obtain ⟨S1, hS1sub, hS1card⟩ := Finset.exists_subset_card_eq (s := R1) (n := t) ht1
    obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq (s := R2) (n := u - t) hx2le
    obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq (s := R3) (n := v - t) hx3le
    obtain ⟨S4, hS4sub, hS4card⟩ := Finset.exists_subset_card_eq (s := R4) (n := c + t - u - v) hx4le
    let C : Finset ℤ := S1 ∪ S2 ∪ S3 ∪ S4
    have hCsub : C ⊆ S := by
      intro x hx
      rcases Finset.mem_union.1 hx with hx123 | hx4
      · rcases Finset.mem_union.1 hx123 with hx12 | hx3
        · rcases Finset.mem_union.1 hx12 with hx1 | hx2
          · exact R1subS (hS1sub hx1)
          · exact R2subS (hS2sub hx2)
        · exact R3subS (hS3sub hx3)
      · exact R4subS (hS4sub hx4)
    have hCinter1 : C ∩ R1 = S1 := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.1 hx with ⟨hxC, hxR1⟩
        rcases Finset.mem_union.1 hxC with hx123 | hx4
        · rcases Finset.mem_union.1 hx123 with hx12 | hx3
          · rcases Finset.mem_union.1 hx12 with hx1 | hx2
            · exact hx1
            · exfalso
              exact (Finset.disjoint_left.mp h12) hxR1 (hS2sub hx2)
          · exfalso
            exact (Finset.disjoint_left.mp h13) hxR1 (hS3sub hx3)
        · exfalso
          exact (Finset.disjoint_left.mp h14) hxR1 (hS4sub hx4)
      · intro hx
        exact Finset.mem_inter.2 ⟨Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hx))))), hS1sub hx⟩
    have hCinter2 : C ∩ R2 = S2 := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.1 hx with ⟨hxC, hxR2⟩
        rcases Finset.mem_union.1 hxC with hx123 | hx4
        · rcases Finset.mem_union.1 hx123 with hx12 | hx3
          · rcases Finset.mem_union.1 hx12 with hx1 | hx2
            · exfalso
              exact (Finset.disjoint_left.mp h12) (hS1sub hx1) hxR2
            · exact hx2
          · exfalso
            exact (Finset.disjoint_left.mp h23) hxR2 (hS3sub hx3)
        · exfalso
          exact (Finset.disjoint_left.mp h24) hxR2 (hS4sub hx4)
      · intro hx
        exact Finset.mem_inter.2 ⟨Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hx))))), hS2sub hx⟩
    have hCinter3 : C ∩ R3 = S3 := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.1 hx with ⟨hxC, hxR3⟩
        rcases Finset.mem_union.1 hxC with hx123 | hx4
        · rcases Finset.mem_union.1 hx123 with hx12 | hx3
          · rcases Finset.mem_union.1 hx12 with hx1 | hx2
            · exfalso
              exact (Finset.disjoint_left.mp h13) (hS1sub hx1) hxR3
            · exfalso
              exact (Finset.disjoint_left.mp h23) (hS2sub hx2) hxR3
          · exact hx3
        · exfalso
          exact (Finset.disjoint_left.mp h34) hxR3 (hS4sub hx4)
      · intro hx
        exact Finset.mem_inter.2 ⟨Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hx))), hS3sub hx⟩
    have hCinter4 : C ∩ R4 = S4 := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.1 hx with ⟨hxC, hxR4⟩
        rcases Finset.mem_union.1 hxC with hx123 | hx4
        · rcases Finset.mem_union.1 hx123 with hx12 | hx3
          · rcases Finset.mem_union.1 hx12 with hx1 | hx2
            · exfalso
              exact (Finset.disjoint_left.mp h14) (hS1sub hx1) hxR4
            · exfalso
              exact (Finset.disjoint_left.mp h24) (hS2sub hx2) hxR4
          · exfalso
            exact (Finset.disjoint_left.mp h34) (hS3sub hx3) hxR4
        · exact hx4
      · intro hx
        exact Finset.mem_inter.2 ⟨Finset.mem_union.2 (Or.inr hx), hS4sub hx⟩
    obtain ⟨hC4, hAC4, hBC4, hABC4⟩ := decomp C hCsub
    have hCc : C.card = c := by
      rw [hC4, hCinter1, hCinter2, hCinter3, hCinter4, hS1card, hS2card, hS3card, hS4card]
      omega
    have hAu : (A ∩ C).card = u := by
      rw [hAC4, hCinter1, hCinter2, hS1card, hS2card]
      omega
    have hBv : (B ∩ C).card = v := by
      rw [hBC4, hCinter1, hCinter3, hS1card, hS3card]
      omega
    have hABt : (A ∩ B ∩ C).card = t := by
      rw [hABC4, hCinter1, hS1card]
    exact ⟨C, hCsub, hCc, hAu, hBv, hABt⟩
