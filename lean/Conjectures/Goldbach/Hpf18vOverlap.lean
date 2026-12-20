import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

open scoped BigOperators

private lemma exists_alloc {ι : Type*} (P : Finset ι) (lo hi : ι → ℕ)
    (hl : ∀ i ∈ P, lo i ≤ hi i) (t : ℕ)
    (hlo : ∑ i ∈ P, lo i ≤ t) (hhi : t ≤ ∑ i ∈ P, hi i) :
    ∃ x : ι → ℕ, (∀ i ∈ P, lo i ≤ x i ∧ x i ≤ hi i) ∧ ∑ i ∈ P, x i = t := by
  classical
  induction P using Finset.induction_on generalizing t with
  | empty =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro i hi
        simp at hi
      · simp only [Finset.sum_empty]
        exact (le_antisymm hhi hlo).symm
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha] at hlo hhi
      have hsum_le : ∑ i ∈ s, lo i ≤ ∑ i ∈ s, hi i :=
        Finset.sum_le_sum (fun i hi => hl i (Finset.mem_insert_of_mem hi))
      have ha_le : lo a ≤ hi a := hl a (Finset.mem_insert_self a s)
      let xa := max (lo a) (t - ∑ i ∈ s, hi i)
      have hxa_lo : lo a ≤ xa := le_max_left _ _
      have hxa_hi : xa ≤ hi a := by
        apply max_le ha_le
        omega
      have hr_lo : ∑ i ∈ s, lo i ≤ t - xa := by
        have h1 : xa ≤ t - ∑ i ∈ s, lo i := by
          apply max_le
          · omega
          · omega
        omega
      have hr_hi : t - xa ≤ ∑ i ∈ s, hi i := by
        have : t - ∑ i ∈ s, hi i ≤ xa := le_max_right _ _
        omega
      have hxa_le_t : xa ≤ t := by omega
      obtain ⟨x, hx, hxsum⟩ := ih (fun i hi => hl i (Finset.mem_insert_of_mem hi)) (t - xa) hr_lo hr_hi
      refine ⟨fun i => if i = a then xa else x i, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | his
        · simp [hxa_lo, hxa_hi]
        · have hne : i ≠ a := fun h => ha (h ▸ his)
          simp [hne, hx i his]
      · rw [Finset.sum_insert ha]
        have hsum_eq : ∑ i ∈ s, (if i = a then xa else x i) = ∑ i ∈ s, x i := by
          apply Finset.sum_congr rfl
          intro i his
          have hne : i ≠ a := fun h => ha (h ▸ his)
          simp [hne]
        rw [hsum_eq]
        simp only [if_pos rfl]
        rw [hxsum]
        exact Nat.add_sub_cancel' hxa_le_t

private lemma exists_block_subset (D A B : Finset ℕ) (x : ℕ)
    (hxlo : (A ∩ D).card + (B ∩ D).card - D.card ≤ x)
    (hxhi : x ≤ min (A ∩ D).card (B ∩ D).card) :
    ∃ C, C ⊆ D ∧ C.card = (B ∩ D).card ∧ (A ∩ C).card = x := by
  classical
  set a := (A ∩ D).card with ha
  set b := (B ∩ D).card with hb
  have hx_le_a : x ≤ a := le_trans hxhi (min_le_left _ _)
  have hx_le_b : x ≤ b := le_trans hxhi (min_le_right _ _)
  have ha_le_s : a ≤ D.card := by
    rw [ha]
    exact Finset.card_le_card (Finset.inter_subset_right)
  have hb_le_s : b ≤ D.card := by
    rw [hb]
    exact Finset.card_le_card (Finset.inter_subset_right)
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq (s := A ∩ D) (n := x) hx_le_a
  have hcard_DA : (D \ A).card = D.card - a := by
    simpa [ha] using (Finset.card_sdiff (s := A) (t := D))
  have hbx : b - x ≤ (D \ A).card := by
    rw [hcard_DA]
    omega
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq (s := D \ A) (n := b - x) hbx
  refine ⟨X ∪ Y, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.1 hz with hzX | hzY
    · exact (Finset.mem_inter.1 (hXsub hzX)).2
    · exact (Finset.mem_sdiff.1 (hYsub hzY)).1
  · have hXYdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro z hzX hzY
      have hzA : z ∈ A := (Finset.mem_inter.1 (hXsub hzX)).1
      have hznotA : z ∉ A := (Finset.mem_sdiff.1 (hYsub hzY)).2
      exact hznotA hzA
    rw [Finset.card_union_of_disjoint hXYdisj, hXcard, hYcard]
    omega
  · have hAinter : A ∩ (X ∪ Y) = X := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_inter.1 hz with ⟨hzA, hzXY⟩
        rcases Finset.mem_union.1 hzXY with hzX | hzY
        · exact hzX
        · exfalso
          exact (Finset.mem_sdiff.1 (hYsub hzY)).2 hzA
      · intro hz
        exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (hXsub hz)).1, Finset.mem_union.2 (Or.inl hz)⟩
    rw [hAinter, hXcard]

theorem Conjectures.Goldbach.Hpf18vOverlap : (by
  classical
  exact
    ∀ S : Finset ℕ,
    let part := fun P : Finset (Finset ℕ) =>
      P.biUnion id = S ∧ (∀ B ∈ P, B.Nonempty) ∧
        ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
    ∀ P : Finset (Finset ℕ), part P →
    ∀ A B : Finset ℕ, A ⊆ S → B ⊆ S →
    ∀ t : ℕ,
    ((∃ C : Finset ℕ, C ⊆ S ∧ (∀ D ∈ P, (C ∩ D).card = (B ∩ D).card) ∧ (A ∩ C).card = t) ↔
      (∑ D ∈ P, ((A ∩ D).card + (B ∩ D).card - D.card)) ≤ t ∧
      t ≤ ∑ D ∈ P, min (A ∩ D).card (B ∩ D).card)) := by
  classical
  dsimp only
  intro S P hpart A B hAS hBS t
  obtain ⟨hcover, hneD, hdisj⟩ := hpart
  have hDsub : ∀ D ∈ P, D ⊆ S := by
    intro D hD z hz
    rw [← hcover]
    exact Finset.mem_biUnion.2 ⟨D, hD, by simpa using hz⟩
  constructor
  · rintro ⟨C, hCS, hCcard, hAC⟩
    have hAcard_sum : (A ∩ C).card = ∑ D ∈ P, (A ∩ C ∩ D).card := by
      have hunion : A ∩ C = P.biUnion (fun D => A ∩ C ∩ D) := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_inter.1 hx with ⟨hxA, hxC⟩
          have hxS : x ∈ S := hCS hxC
          rw [← hcover] at hxS
          obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.1 hxS
          exact Finset.mem_biUnion.2 ⟨D, hD, by
            exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hxA, hxC⟩, by simpa using hxD⟩⟩
        · intro hx
          obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.1 hx
          exact (Finset.mem_inter.1 hxD).1
      conv_lhs => rw [hunion]
      exact Finset.card_biUnion (fun D hD D' hD' hne => by
        change Disjoint (A ∩ C ∩ D) (A ∩ C ∩ D')
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.disjoint_left.mp (hdisj D hD D' hD' hne))
          (Finset.mem_inter.1 hx).2 (Finset.mem_inter.1 hx').2)
    have hblock : ∀ D ∈ P,
        ((A ∩ D).card + (B ∩ D).card - D.card) ≤ (A ∩ C ∩ D).card ∧
        (A ∩ C ∩ D).card ≤ min (A ∩ D).card (B ∩ D).card := by
      intro D hD
      have hCDcard : (C ∩ D).card = (B ∩ D).card := hCcard D hD
      constructor
      · have hUsub : (A ∩ D) ∪ (C ∩ D) ⊆ D := by
          intro z hz
          rcases Finset.mem_union.1 hz with hzA | hzC
          · exact (Finset.mem_inter.1 hzA).2
          · exact (Finset.mem_inter.1 hzC).2
        have hUle : ((A ∩ D) ∪ (C ∩ D)).card ≤ D.card := Finset.card_le_card hUsub
        have hid := Finset.card_union_add_card_inter (A ∩ D) (C ∩ D)
        have hinter : (A ∩ C ∩ D) = (A ∩ D) ∩ (C ∩ D) := by
          ext z
          simp only [Finset.mem_inter]
          constructor
          · rintro ⟨⟨hzA, hzC⟩, hzD⟩
            exact ⟨⟨hzA, hzD⟩, ⟨hzC, hzD⟩⟩
          · rintro ⟨⟨hzA, hzD⟩, ⟨hzC, _⟩⟩
            exact ⟨⟨hzA, hzC⟩, hzD⟩
        rw [hinter, ← hCDcard]
        omega
      · have h1 : (A ∩ C ∩ D).card ≤ (A ∩ D).card := by
          apply Finset.card_le_card
          intro z hz
          rcases Finset.mem_inter.1 hz with ⟨hzAC, hzD⟩
          exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hzAC).1, hzD⟩
        have h2 : (A ∩ C ∩ D).card ≤ (B ∩ D).card := by
          have hsub : A ∩ C ∩ D ⊆ C ∩ D := by
            intro z hz
            rcases Finset.mem_inter.1 hz with ⟨hzAC, hzD⟩
            exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hzAC).2, hzD⟩
          calc (A ∩ C ∩ D).card ≤ (C ∩ D).card := Finset.card_le_card hsub
            _ = (B ∩ D).card := hCDcard
        exact le_min h1 h2
    have hsum_t : ∑ D ∈ P, (A ∩ C ∩ D).card = t := by
      rw [← hAcard_sum, hAC]
    constructor
    · exact le_trans (Finset.sum_le_sum (fun D hD => (hblock D hD).1)) (le_of_eq hsum_t)
    · rw [← hsum_t]
      exact Finset.sum_le_sum (fun D hD => (hblock D hD).2)
  · rintro ⟨htlo, hthi⟩
    have hlo_le_hi : ∀ D ∈ P,
        ((A ∩ D).card + (B ∩ D).card - D.card) ≤ min (A ∩ D).card (B ∩ D).card := by
      intro D hD
      have ha : (A ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
      have hb : (B ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
      apply le_min <;> omega
    obtain ⟨x, hx, hxsum⟩ := exists_alloc P
      (fun D => (A ∩ D).card + (B ∩ D).card - D.card)
      (fun D => min (A ∩ D).card (B ∩ D).card) hlo_le_hi t htlo hthi
    have hblock : ∀ D ∈ P, ∃ C, C ⊆ D ∧ C.card = (B ∩ D).card ∧ (A ∩ C).card = x D := by
      intro D hD
      exact exists_block_subset D A B (x D) (hx D hD).1 (hx D hD).2
    let CD : Finset ℕ → Finset ℕ := fun D =>
      if hD : D ∈ P then Classical.choose (hblock D hD) else ∅
    have hCDsub : ∀ D ∈ P, CD D ⊆ D := by
      intro D hD
      simp only [CD, dif_pos hD]
      exact (Classical.choose_spec (hblock D hD)).1
    have hCDcard : ∀ D ∈ P, (CD D).card = (B ∩ D).card := by
      intro D hD
      simp only [CD, dif_pos hD]
      exact (Classical.choose_spec (hblock D hD)).2.1
    have hCDA : ∀ D ∈ P, (A ∩ CD D).card = x D := by
      intro D hD
      simp only [CD, dif_pos hD]
      exact (Classical.choose_spec (hblock D hD)).2.2
    let C : Finset ℕ := P.biUnion CD
    refine ⟨C, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.1 hz
      exact hDsub D hD (hCDsub D hD hzD)
    · intro D hD
      have hCinter : C ∩ D = CD D := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_inter.1 hz with ⟨hzC, hzD⟩
          obtain ⟨D', hD', hzCD'⟩ := Finset.mem_biUnion.1 hzC
          have hzD' : z ∈ D' := hCDsub D' hD' hzCD'
          by_cases hD'eq : D' = D
          · rwa [hD'eq] at hzCD'
          · exfalso
            exact (Finset.disjoint_left.mp (hdisj D' hD' D hD hD'eq)) hzD' hzD
        · intro hz
          exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨D, hD, hz⟩, hCDsub D hD hz⟩
      rw [hCinter, hCDcard D hD]
    · have hAunion : A ∩ C = P.biUnion (fun D => A ∩ CD D) := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_inter.1 hz with ⟨hzA, hzC⟩
          obtain ⟨D, hD, hzCD⟩ := Finset.mem_biUnion.1 hzC
          exact Finset.mem_biUnion.2 ⟨D, hD, Finset.mem_inter.2 ⟨hzA, hzCD⟩⟩
        · intro hz
          obtain ⟨D, hD, hzACD⟩ := Finset.mem_biUnion.1 hz
          exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hzACD).1,
            Finset.mem_biUnion.2 ⟨D, hD, (Finset.mem_inter.1 hzACD).2⟩⟩
      have hAcard : (A ∩ C).card = ∑ D ∈ P, (A ∩ CD D).card := by
        conv_lhs => rw [hAunion]
        exact Finset.card_biUnion (fun D hD D' hD' hne => by
          change Disjoint (A ∩ CD D) (A ∩ CD D')
          rw [Finset.disjoint_left]
          intro z hz hz'
          exact (Finset.disjoint_left.mp (hdisj D hD D' hD' hne))
            (hCDsub D hD (Finset.mem_inter.1 hz).2)
            (hCDsub D' hD' (Finset.mem_inter.1 hz').2))
      rw [hAcard]
      calc ∑ D ∈ P, (A ∩ CD D).card = ∑ D ∈ P, x D :=
            Finset.sum_congr rfl (fun D hD => hCDA D hD)
        _ = t := hxsum
