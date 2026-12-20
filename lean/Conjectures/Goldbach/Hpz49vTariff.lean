import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz49vTariff : (by
  classical
  exact
    ∀ (S I : Finset ℕ) (A : ℕ → Finset ℕ) (f k h : ℕ → ℕ → ℕ) (w p : ℕ → ℕ),
      (∀ i ∈ I, A i ⊆ S) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i ∈ I, ∀ z, ((A i).filter (fun x => f i x = z)).card ≤ k i z) →
      (∑ x ∈ I.biUnion A, w x) ≤ (∑ x ∈ S, p x) +
        ∑ i ∈ I, ∑ z ∈ S.image (f i), (k i z * h i z +
          ∑ x ∈ S.filter (fun x => f i x = z), (w x - (p x + h i z)))) := by
  classical
  intro S I A f k h w p hs hd hk
  let loss (i : ℕ) (x : ℕ) := w x - (p x + h i (f i x))
  have piece (i : ℕ) (hi : i ∈ I) :
      (∑ x ∈ A i, w x) ≤ (∑ x ∈ A i, p x) +
        ∑ z ∈ S.image (f i), (k i z * h i z +
          ∑ x ∈ S.filter (fun x => f i x = z), (w x - (p x + h i z))) := by
    have step (x : ℕ) (_ : x ∈ A i) :
        w x ≤ p x + (h i (f i x) + loss i x) := by unfold loss;omega
    have hl := sum_le_sum step
    rw [sum_add_distrib] at hl
    apply hl.trans
    apply Nat.add_le_add_left
    have hm : ∀ x ∈ A i, f i x ∈ S.image (f i) :=
      fun x hx => mem_image_of_mem _ (hs i hi hx)
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_le_sum fun z hz => ?_
    rw [sum_add_distrib]
    apply Nat.add_le_add
    · apply le_trans _ (Nat.mul_le_mul_right _ (hk i hi z))
      apply sum_le_card_nsmul
      intro x hx
      rw [(mem_filter.mp hx).2]
    · apply le_trans _ (sum_le_sum_of_subset (filter_subset_filter _ (hs i hi)))
      refine sum_le_sum fun x hx => ?_
      unfold loss
      rw [(mem_filter.mp hx).2]
  have hb : I.biUnion A ⊆ S := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact hs i hi hx
  have he : Set.PairwiseDisjoint (↑I : Set ℕ) A := fun _ hi _ hj h => hd _ hi _ hj h
  have ht := sum_le_sum piece
  rw [sum_add_distrib,← sum_biUnion he,← sum_biUnion he] at ht
  exact ht.trans (Nat.add_le_add_right (sum_le_sum_of_subset hb) _)
