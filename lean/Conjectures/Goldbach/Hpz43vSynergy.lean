import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz43vSynergy : (by
  classical
  exact
    ∀ (I E A B : Finset ℕ) (r : ℕ → ℚ) (w : ℕ → ℕ → ℚ),
      A ⊆ E → B ⊆ E → (∀ i ∈ I, 0 ≤ r i ∧ ∀ e ∈ E, 0 ≤ w i e) →
      let W := fun Q : Finset ℕ => ∑ i ∈ I, min (r i) (∑ e ∈ E \ Q, w i e)
      W (A ∪ B) + W (A ∩ B) ≤ W A + W B) := by
  classical
  intro I E A B r w hA hB hw W
  unfold W
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hu : E \ (A ∪ B) = (E \ A) ∩ (E \ B) := by
    ext e
    simp only [mem_sdiff, mem_inter, mem_union]
    tauto
  have hd : E \ (A ∩ B) = (E \ A) ∪ (E \ B) := by
    ext e
    simp only [mem_sdiff, mem_inter, mem_union]
    tauto
  rw [hu, hd]
  let S := E \ A
  let T := E \ B
  have he : (∑ e ∈ S ∪ T, w i e) + (∑ e ∈ S ∩ T, w i e) =
      (∑ e ∈ S, w i e) + ∑ e ∈ T, w i e := sum_union_inter
  have hs : (∑ e ∈ S ∩ T, w i e) ≤ ∑ e ∈ S, w i e :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun e h _ => (hw i hi).2 e (mem_sdiff.mp h).1)
  have ht : (∑ e ∈ S ∩ T, w i e) ≤ ∑ e ∈ T, w i e :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun e h _ => (hw i hi).2 e (mem_sdiff.mp h).1)
  unfold S T at he hs ht
  simp only [min_def]
  split_ifs <;> linarith
