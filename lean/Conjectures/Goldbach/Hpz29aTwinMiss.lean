import Mathlib

theorem Conjectures.Goldbach.Hpz29aTwinMiss : (by
  classical
  exact
    ∀ (A B P Q : Finset ℕ) (u v k l : ℕ), u < v →
      let safe := fun x y : ℕ => x+y ≠ u ∧ x+y ≠ v
      let miss := fun X Y : Finset ℕ => ∀ x ∈ X, ∀ y ∈ Y, safe x y
      miss A B →
      let L := P.filter (fun p => ∀ b ∈ B, safe p b)
      let R := Q.filter (fun q => ∀ a ∈ A, safe a q)
      let N := fun p => R.filter (fun q => p+q = u ∨ p+q = v)
      (((P.powersetCard k) ×ˢ (Q.powersetCard l)).filter
        (fun z => miss (A ∪ z.1) (B ∪ z.2))).card =
        ∑ X ∈ L.powersetCard k, Nat.choose (R.card - (X.biUnion N).card) l) := by
  classical
  intro A B P Q u v k l _ safe miss hAB L R N
  have hiff : ∀ X ∈ P.powersetCard k, ∀ Y ∈ Q.powersetCard l,
      miss (A ∪ X) (B ∪ Y) ↔ X ∈ L.powersetCard k ∧ Y ∈ (R \ X.biUnion N).powersetCard l := by
    intro X hX Y hY
    rcases Finset.mem_powersetCard.mp hX with ⟨hXP, hXk⟩
    rcases Finset.mem_powersetCard.mp hY with ⟨hYQ, hYl⟩
    simp only [Finset.mem_powersetCard, hXk, hYl, and_true]
    constructor
    · intro hmiss
      constructor
      · intro x hx
        exact Finset.mem_filter.mpr ⟨hXP hx, fun b hb =>
          hmiss x (Finset.mem_union_right A hx) b (Finset.mem_union_left Y hb)⟩
      · intro y hy
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hYQ hy, fun a ha =>
          hmiss a (Finset.mem_union_left X ha) y (Finset.mem_union_right B hy)⟩, ?_⟩
        intro hyN
        rcases Finset.mem_biUnion.mp hyN with ⟨x, hx, hyNx⟩
        have hsum := (Finset.mem_filter.mp hyNx).2
        have hs := hmiss x (Finset.mem_union_right A hx) y (Finset.mem_union_right B hy)
        rcases hsum with h1 | h2
        · exact hs.1 h1
        · exact hs.2 h2
    · rintro ⟨hXL, hYR⟩ x hx y hy
      rcases Finset.mem_union.mp hx with hxA | hxX <;>
      rcases Finset.mem_union.mp hy with hyB | hyY
      · exact hAB x hxA y hyB
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hYR hyY)).1).2 x hxA
      · exact (Finset.mem_filter.mp (hXL hxX)).2 y hyB
      · have hyS := Finset.mem_sdiff.mp (hYR hyY)
        constructor <;> intro heq <;>
          exact hyS.2 (Finset.mem_biUnion.mpr ⟨x, hxX, Finset.mem_filter.mpr ⟨hyS.1, by simp [heq]⟩⟩)
  have hLsub : L.powersetCard k ⊆ P.powersetCard k :=
    Finset.powersetCard_mono (Finset.filter_subset _ P)
  calc (((P.powersetCard k) ×ˢ (Q.powersetCard l)).filter
        (fun z => miss (A ∪ z.1) (B ∪ z.2))).card
      = ∑ z ∈ (P.powersetCard k) ×ˢ (Q.powersetCard l),
          if miss (A ∪ z.1) (B ∪ z.2) then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ X ∈ P.powersetCard k, ∑ Y ∈ Q.powersetCard l,
          if miss (A ∪ X) (B ∪ Y) then 1 else 0 := Finset.sum_product _ _ _
    _ = ∑ X ∈ P.powersetCard k,
          if X ∈ L.powersetCard k then ((R \ X.biUnion N).powersetCard l).card else 0 := by
        refine Finset.sum_congr rfl fun X hX => ?_
        by_cases hXL : X ∈ L.powersetCard k
        · simp only [hXL, ↓reduceIte]
          have hsub : (R \ X.biUnion N).powersetCard l ⊆ Q.powersetCard l :=
            Finset.powersetCard_mono (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ Q))
          calc ∑ Y ∈ Q.powersetCard l, (if miss (A ∪ X) (B ∪ Y) then 1 else 0)
              = ∑ Y ∈ Q.powersetCard l, if Y ∈ (R \ X.biUnion N).powersetCard l then 1 else 0 := by
                refine Finset.sum_congr rfl fun Y hY => ?_
                have h := hiff X hX Y hY
                by_cases h1 : miss (A ∪ X) (B ∪ Y)
                · simp [h1, (h.mp h1).2]
                · have h2 : Y ∉ (R \ X.biUnion N).powersetCard l := fun hy => h1 (h.mpr ⟨hXL, hy⟩)
                  simp [h1, h2]
            _ = ((Q.powersetCard l).filter (fun Y => Y ∈ (R \ X.biUnion N).powersetCard l)).card := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            _ = ((R \ X.biUnion N).powersetCard l).card := by
                congr 1; ext Y; simp only [Finset.mem_filter]
                exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        · simp only [hXL, ↓reduceIte]
          refine Finset.sum_eq_zero fun Y hY => ?_
          have hnot : ¬ miss (A ∪ X) (B ∪ Y) := fun hm => hXL ((hiff X hX Y hY).mp hm).1
          simp [hnot]
    _ = ∑ X ∈ L.powersetCard k, ((R \ X.biUnion N).powersetCard l).card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext X; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hLsub h, h⟩⟩
    _ = ∑ X ∈ L.powersetCard k, Nat.choose (R.card - (X.biUnion N).card) l := by
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.card_powersetCard]
        have hsub : X.biUnion N ⊆ R := by
          intro q hq
          rcases Finset.mem_biUnion.mp hq with ⟨p, _, hqp⟩
          exact (Finset.mem_filter.mp hqp).1
        rw [Finset.card_sdiff_of_subset hsub]
