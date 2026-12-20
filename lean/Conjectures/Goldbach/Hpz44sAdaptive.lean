import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.Rat

theorem Conjectures.Goldbach.Hpz44sAdaptive : (by
  classical
  exact
    ∀ (T J K : Finset ℕ) (P : ℕ → ℕ → Finset ℕ)
        (x : ℕ → ℕ → ℚ) (w : ℕ → ℚ) (B : ℚ),
      0 ≤ B → (∀ j ∈ J, 0 < w j) →
      (∀ t ∈ T, ∀ i ∈ K, P t i ⊆ J ∧ (∑ j ∈ P t i, w j) ≤ B) →
      (∀ t ∈ T, ∀ i ∈ K, ∀ k ∈ K, i ≠ k → Disjoint (P t i) (P t k)) →
      (∑ t ∈ T, ∑ i ∈ K, (∑ j ∈ P t i, x t j)^2) ≤
        B * ∑ j ∈ J, (∑ t ∈ T, (x t j)^2) / w j) := by
  classical
  intro T J K P x w B hb hw hs hd
  have sd (j) : (∑ t ∈ T, (x t j)^2) / w j = ∑ t ∈ T, (x t j)^2 / w j := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [sd]
  rw [Finset.sum_comm (s := J), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  let f := fun j => (x t j)^2 / w j
  have fn (j) (hj : j ∈ J) : 0 ≤ f j := div_nonneg (sq_nonneg _) (hw j hj).le
  have sub : K.biUnion (P t) ⊆ J := by
    intro j hj
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hj
    exact (hs t ht i hi).1 h
  have dis : (K : Set ℕ).PairwiseDisjoint (P t) := fun _ hi _ hj h => hd t ht _ hi _ hj h
  have e : (∑ j ∈ K.biUnion (P t), f j) ≤ ∑ j ∈ J, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => fn j hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e hb)
  rw [Finset.sum_biUnion dis, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨ss,b⟩ := hs t ht i hi
  rcases (P t i).eq_empty_or_nonempty with he|he
  · simp [he]
  have pos : ∀ j ∈ P t i, 0 < w j := fun j hj => hw j (ss hj)
  have a := (div_le_iff₀ (Finset.sum_pos pos he)).mp (Finset.sq_sum_div_le_sum_sq_div (P t i) (x t) pos)
  rw [mul_comm B]
  exact a.trans (mul_le_mul_of_nonneg_left b (Finset.sum_nonneg (fun j hj => fn j (ss hj))))
