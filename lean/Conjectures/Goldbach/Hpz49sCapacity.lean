import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.Goldbach.Hpz49sCapacity : (by
  classical
  exact
    ∀ (p : Finset ℕ) (Q : Finset (Finset ℕ)),
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint x y) →
      (Q.filter (fun q => ¬ Disjoint p q)).card +
        (∑ q ∈ Q, ((p ∩ q).card - 1)) = p.card - (p \ Q.biUnion id).card) := by
  classical
  intro p Q hQdisj
  have hcard_eq : (Q.filter (fun q => ¬ Disjoint p q)).card =
      ∑ q ∈ Q, if ¬ Disjoint p q then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard_eq, ← Finset.sum_add_distrib]
  have hterm : ∑ q ∈ Q, ((if ¬ Disjoint p q then 1 else 0) + ((p ∩ q).card - 1)) =
      ∑ q ∈ Q, (p ∩ q).card := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : Disjoint p q
    · have hemp : p ∩ q = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h
      simp [h, hemp]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      have hne : (p ∩ q).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact h (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
      have hpos : 0 < (p ∩ q).card := Finset.card_pos.mpr hne
      omega
  rw [hterm]
  have hbi : (Q.biUnion (fun q => p ∩ q)).card = ∑ q ∈ Q, (p ∩ q).card := by
    refine Finset.card_biUnion ?_
    intro x hx y hy hxy
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hQdisj x hx y hy hxy)
  have hset : Q.biUnion (fun q => p ∩ q) = p ∩ Q.biUnion id := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_inter, id_eq]
    constructor
    · rintro ⟨q, hqQ, hap, haq⟩
      exact ⟨hap, q, hqQ, haq⟩
    · rintro ⟨hap, q, hqQ, haq⟩
      exact ⟨q, hqQ, hap, haq⟩
  rw [← hbi, hset]
  have hpart : (p \ Q.biUnion id).card + (p ∩ Q.biUnion id).card = p.card :=
    Finset.card_sdiff_add_card_inter p (Q.biUnion id)
  omega
