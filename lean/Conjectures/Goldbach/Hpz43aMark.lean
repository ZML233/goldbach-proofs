import Mathlib

theorem Conjectures.Goldbach.Hpz43aMark : (by
  classical
  exact
    ∀ (A B I : Finset ℕ) (E : ℕ → Finset ℕ) (a b k : ℕ),
      Disjoint A B → (∀ i ∈ I, E i ⊆ A ∪ B) →
      let C := fun (V : Finset ℕ) (m : ℕ) (U : Finset ℕ) =>
        if (V ∩ U).card ≤ m then (V \ U).card.choose (m - (V ∩ U).card) else 0
      (∑ X ∈ A.powersetCard a, ∑ Y ∈ B.powersetCard b,
        ((I.filter (fun i => E i ⊆ X ∪ Y)).card.choose k)) =
        ∑ S ∈ I.powersetCard k, C A a (S.biUnion E) * C B b (S.biUnion E)) := by
  classical
  intro A B I E a b k hAB hE C
  have hcount : ∀ (V U : Finset ℕ) (m : ℕ),
      ((V.powersetCard m).filter (fun X => V ∩ U ⊆ X)).card = C V m U := by
    intro V U m
    dsimp only [C]
    split_ifs with hle
    · rw [← Finset.card_powersetCard]
      refine Finset.card_bij (fun X _ => X \ (V ∩ U)) ?_ ?_ ?_
      · intro X hX
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hX
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxnot⟩
          have hxV : x ∈ V := hX.1.1 hxX
          refine Finset.mem_sdiff.mpr ⟨hxV, fun hxU => hxnot (Finset.mem_inter.mpr ⟨hxV, hxU⟩)⟩
        · rw [Finset.card_sdiff_of_subset hX.2, hX.1.2]
      · intro X1 hX1 X2 hX2 heq
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hX1 hX2
        rw [← Finset.sdiff_union_of_subset hX1.2, ← Finset.sdiff_union_of_subset hX2.2, heq]
      · intro Z hZ
        rcases Finset.mem_powersetCard.mp hZ with ⟨hZsub, hZcard⟩
        refine ⟨Z ∪ (V ∩ U), ?_, ?_⟩
        · have hdisj : Disjoint Z (V ∩ U) := by
            rw [Finset.disjoint_left]
            intro x hxZ hxVU
            exact (Finset.mem_sdiff.mp (hZsub hxZ)).2 (Finset.mem_inter.mp hxVU).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_right⟩
          · intro x hx
            rcases Finset.mem_union.mp hx with hxZ | hxVU
            · exact (Finset.mem_sdiff.mp (hZsub hxZ)).1
            · exact (Finset.mem_inter.mp hxVU).1
          · rw [Finset.card_union_of_disjoint hdisj, hZcard]
            omega
        · have hdisj : Disjoint Z (V ∩ U) := by
            rw [Finset.disjoint_left]
            intro x hxZ hxVU
            exact (Finset.mem_sdiff.mp (hZsub hxZ)).2 (Finset.mem_inter.mp hxVU).2
          exact Finset.union_sdiff_cancel_right hdisj
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun X hX hsub => ?_)
      have hcard : (V ∩ U).card ≤ X.card := Finset.card_le_card hsub
      rw [(Finset.mem_powersetCard.mp hX).2] at hcard
      exact hle hcard
  have hterm : ∀ X ∈ A.powersetCard a, ∀ Y ∈ B.powersetCard b,
      ((I.filter (fun i => E i ⊆ X ∪ Y)).card.choose k) =
        ∑ S ∈ I.powersetCard k, if S.biUnion E ⊆ X ∪ Y then 1 else 0 := by
    intro X _ Y _
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff, Finset.mem_biUnion]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨fun i hi => (h1 hi).1, h2⟩, ?_⟩
      intro x ⟨i, hi, hxi⟩
      exact (h1 hi).2 hxi
    · intro ⟨⟨hSI, hScard⟩, hbi⟩
      refine ⟨fun i hi => ⟨hSI hi, fun x hxi => hbi ⟨i, hi, hxi⟩⟩, hScard⟩
  calc (∑ X ∈ A.powersetCard a, ∑ Y ∈ B.powersetCard b,
          ((I.filter (fun i => E i ⊆ X ∪ Y)).card.choose k))
      = ∑ X ∈ A.powersetCard a, ∑ Y ∈ B.powersetCard b,
          ∑ S ∈ I.powersetCard k, if S.biUnion E ⊆ X ∪ Y then 1 else 0 := by
          refine Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => hterm X hX Y hY
    _ = ∑ X ∈ A.powersetCard a, ∑ S ∈ I.powersetCard k, ∑ Y ∈ B.powersetCard b,
          if S.biUnion E ⊆ X ∪ Y then 1 else 0 := by
          refine Finset.sum_congr rfl fun X _ => Finset.sum_comm
    _ = ∑ S ∈ I.powersetCard k, ∑ X ∈ A.powersetCard a, ∑ Y ∈ B.powersetCard b,
          if S.biUnion E ⊆ X ∪ Y then 1 else 0 := Finset.sum_comm
    _ = ∑ S ∈ I.powersetCard k, C A a (S.biUnion E) * C B b (S.biUnion E) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSI : S ⊆ I := (Finset.mem_powersetCard.mp hS).1
          have hUsub : S.biUnion E ⊆ A ∪ B := by
            intro x hx
            rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
            exact hE i (hSI hi) hxi
          rw [← hcount A (S.biUnion E) a, ← hcount B (S.biUnion E) b,
              Finset.card_filter, Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun X hX => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y hY => ?_
          have hXA : X ⊆ A := (Finset.mem_powersetCard.mp hX).1
          have hYB : Y ⊆ B := (Finset.mem_powersetCard.mp hY).1
          have hiff : S.biUnion E ⊆ X ∪ Y ↔ A ∩ S.biUnion E ⊆ X ∧ B ∩ S.biUnion E ⊆ Y := by
            constructor
            · intro hsub
              refine ⟨fun x hx => ?_, fun x hx => ?_⟩
              · rcases Finset.mem_inter.mp hx with ⟨hxA, hxU⟩
                rcases Finset.mem_union.mp (hsub hxU) with hxX | hxY
                · exact hxX
                · exact absurd (hYB hxY) (Finset.disjoint_left.mp hAB hxA)
              · rcases Finset.mem_inter.mp hx with ⟨hxB, hxU⟩
                rcases Finset.mem_union.mp (hsub hxU) with hxX | hxY
                · exact absurd hxB (Finset.disjoint_left.mp hAB (hXA hxX))
                · exact hxY
            · intro ⟨h1, h2⟩ x hxU
              rcases Finset.mem_union.mp (hUsub hxU) with hxA | hxB
              · exact Finset.mem_union_left Y (h1 (Finset.mem_inter.mpr ⟨hxA, hxU⟩))
              · exact Finset.mem_union_right X (h2 (Finset.mem_inter.mpr ⟨hxB, hxU⟩))
          by_cases h1 : A ∩ S.biUnion E ⊆ X <;> by_cases h2 : B ∩ S.biUnion E ⊆ Y <;>
            simp [hiff, h1, h2]
