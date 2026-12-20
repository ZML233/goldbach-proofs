import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz53aForbidden : (by
  classical
  exact
    ∀ (R C : Finset ℕ) (G : ℕ → Finset ℕ) (F : Finset (Finset ℕ)) (k t : ℕ),
      (∀ i ∈ R, G i ⊆ C) →
      t * C.card.choose k +
        (∑ i ∈ R, ∑ B ∈ F.filter (fun B => B ⊆ G i ∧ B.card ≤ k),
          ((G i).card - B.card).choose (k-B.card)) <
          (∑ i ∈ R, (G i).card.choose k) →
      ∃ S ∈ C.powersetCard k, (∀ B ∈ F, ¬ B ⊆ S) ∧
        t < (R.filter (fun i => S ⊆ G i)).card) := by
  classical
  intro R C G F k t hg h
  let ok := fun S : Finset ℕ => ∀ B ∈ F, ¬ B ⊆ S
  by_contra hn
  have good : (∑ i ∈ R, (((G i).powersetCard k).filter ok).card) ≤ t * C.card.choose k := by
    let T := (C.powersetCard k).filter ok
    have ident (i : ℕ) (hi : i ∈ R) :
        ((G i).powersetCard k).filter ok = T.filter (fun S => S ⊆ G i) := by
      ext S
      simp only [T, mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨⟨⟨h.1.1.trans (hg i hi),h.1.2⟩,h.2⟩,h.1.1⟩,
        fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩
    calc
      _ = ∑ i ∈ R, ∑ S ∈ T, if S ⊆ G i then 1 else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [ident i hi, sum_boole, Nat.cast_id]
      _ ≤ ∑ _S ∈ T, t := by
        rw [sum_comm]
        refine sum_le_sum fun S hs => ?_
        rw [sum_boole, Nat.cast_id]
        exact le_of_not_gt fun ht => hn ⟨S,(mem_filter.mp hs).1,(mem_filter.mp hs).2,ht⟩
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, mul_comm, ← card_powersetCard]
        exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  have bad (U : Finset ℕ) :
      ((U.powersetCard k).filter (fun S => ¬ok S)).card ≤
        ∑ B ∈ F.filter (fun B => B ⊆ U ∧ B.card ≤ k), (U.card-B.card).choose (k-B.card) := by
    let D := F.filter (fun B => B ⊆ U ∧ B.card ≤ k)
    let fam := fun B => (U.powersetCard k).filter (fun S => B ⊆ S)
    have sub : (U.powersetCard k).filter (fun S => ¬ok S) ⊆ D.biUnion fam := by
      intro S hs
      obtain ⟨hs,hn'⟩ := mem_filter.mp hs
      unfold ok at hn'
      push Not at hn'
      obtain ⟨B,hb,hsb⟩ := hn'
      obtain ⟨hu,hk⟩ := mem_powersetCard.mp hs
      exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hb,hsb.trans hu,(card_le_card hsb).trans hk.le⟩,
        mem_filter.mpr ⟨hs,hsb⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
    intro B hb
    have hbu := (mem_filter.mp hb).2.1
    rw [← card_sdiff_of_subset hbu, ← card_powersetCard]
    refine card_le_card_of_injOn (fun S => S \ B) ?_ ?_
    · intro S hs
      obtain ⟨hS,hbs⟩ := mem_filter.mp hs
      obtain ⟨hu,hk⟩ := mem_powersetCard.mp hS
      refine mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
        ⟨hu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩, ?_⟩
      rw [card_sdiff_of_subset hbs,hk]
    · intro S hs T ht e
      exact (sdiff_union_of_subset (mem_filter.mp hs).2).symm.trans
        ((congrArg (fun X => X ∪ B) e).trans (sdiff_union_of_subset (mem_filter.mp ht).2))
  apply (not_le.mpr h)
  refine le_trans ?_ (Nat.add_le_add good (sum_le_sum fun i _ => bad (G i)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [card_filter_add_card_filter_not, card_powersetCard]
