import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz44vCharge : (by
  classical
  exact
    ∀ (I P : Finset ℕ) (A : Finset (Finset ℕ)) (f : ℕ → Finset ℕ) (u v : ℕ → ℚ),
      (∀ i ∈ I, f i ⊆ P) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) →
      (∀ i ∈ I, 0 ≤ u i) → (∀ p ∈ P, 0 ≤ v p) →
      (∀ i ∈ I, ((A.filter (fun e => ¬ Disjoint e (f i))).card : ℚ) ≤
        u i + ∑ p ∈ f i, v p) →
      ((A.filter (fun e => ¬ Disjoint e (I.biUnion f))).card : ℚ) ≤
        (∑ i ∈ I, u i) + ∑ p ∈ P, v p) := by
  classical
  intro I P A f u v hf hd _ hv he
  let C := fun i => A.filter (fun e => ¬ Disjoint e (f i))
  have hs : A.filter (fun e => ¬ Disjoint e (I.biUnion f)) ⊆ I.biUnion C := by
    intro e h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hb
    obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp'
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,not_disjoint_iff.mpr ⟨p,hp,hpi⟩⟩⟩
  have hc := (card_le_card hs).trans (card_biUnion_le (s := I) (t := C))
  have hq : ((A.filter (fun e => ¬ Disjoint e (I.biUnion f))).card : ℚ) ≤
      ∑ i ∈ I, ((C i).card : ℚ) := by exact_mod_cast hc
  apply le_trans (hq.trans (sum_le_sum he))
  rw [sum_add_distrib]
  have hp : I.biUnion f ⊆ P := by
    intro p h
    obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp h
    exact hf i hi hpi
  have pair : (I : Set ℕ).PairwiseDisjoint f := fun _ hi _ hj h => hd _ hi _ hj h
  rw [← sum_biUnion pair]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hp (fun p h _ => hv p h))
