import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.Hpw22mEdgeCharge : (by
  classical
  exact
    ∀ (H : ℕ → ℕ → ℚ) (X : Finset ℕ),
      (∀ i ∈ X, ∀ j ∈ X, H i j = H j i) →
      ∀ c : ℕ → ℕ → ℚ,
      (∀ i ∈ X, ∀ j ∈ X, 0 ≤ c i j) →
      (∀ i ∈ X, ∀ j ∈ X, i ≠ j → (H i j)^2 ≤ c i j * c j i) →
      (∀ i ∈ X, (∑ j ∈ X, c i j) ≤ H i i) →
      ∀ x : ℕ → ℚ, 0 ≤ ∑ i ∈ X, ∑ j ∈ X, x i * H i j * x j) := by
  classical
  intro H X hsym c hc0 hcsq hrow x
  have key : ∀ i ∈ X, ∀ j ∈ X, i ≠ j →
      2 * (x i * x j * H i j) ≥
        -(x i * x i * c i j + x j * x j * c j i) := by
    intro i hi j hj hij
    have hcij : 0 ≤ c i j := hc0 i hi j hj
    have hcji : 0 ≤ c j i := hc0 j hj i hi
    have hsq := hcsq i hi j hj hij
    have hAi : 0 ≤ x i * x i * c i j :=
      mul_nonneg (mul_self_nonneg (x i)) hcij
    have hBj : 0 ≤ x j * x j * c j i :=
      mul_nonneg (mul_self_nonneg (x j)) hcji
    have ht : (2 * (x i * x j * H i j))^2 ≤
        (x i * x i * c i j + x j * x j * c j i)^2 := by
      have e1 : (2 * (x i * x j * H i j))^2 =
          4 * (x i * x i) * (x j * x j) * (H i j)^2 := by ring
      have e2 : (x i * x i * c i j + x j * x j * c j i)^2 =
          4 * (x i * x i * c i j) * (x j * x j * c j i) +
            (x i * x i * c i j - x j * x j * c j i)^2 := by ring
      have h4 : 4 * (x i * x i) * (x j * x j) * (H i j)^2 ≤
          4 * (x i * x i) * (x j * x j) * (c i j * c j i) := by
        have hxx : 0 ≤ 4 * (x i * x i) * (x j * x j) := by
          have hxi : 0 ≤ x i * x i := mul_self_nonneg (x i)
          have hxj : 0 ≤ x j * x j := mul_self_nonneg (x j)
          positivity
        exact mul_le_mul_of_nonneg_left hsq hxx
      have hAB : 4 * (x i * x i * c i j) * (x j * x j * c j i) =
          4 * (x i * x i) * (x j * x j) * (c i j * c j i) := by ring
      have hsq2 : 0 ≤ (x i * x i * c i j - x j * x j * c j i)^2 := sq_nonneg _
      linarith [e1, e2, h4, hAB, hsq2, hAi, hBj]
    have habs : |2 * (x i * x j * H i j)| ≤
        x i * x i * c i j + x j * x j * c j i :=
      abs_le_of_sq_le_sq ht (by linarith [hAi, hBj])
    linarith [(abs_le.mp habs).1]
  have hsplit : (∑ i ∈ X, ∑ j ∈ X, x i * H i j * x j) =
      (∑ i ∈ X, x i * x i * H i i) +
        ∑ i ∈ X, ∑ j ∈ X.erase i, x i * x j * H i j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.add_sum_erase X (fun j => x i * H i j * x j) hi
    rw [← h]
    have hsum2 : (∑ j ∈ X.erase i, x i * H i j * x j) =
        ∑ j ∈ X.erase i, x i * x j * H i j := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum2]
    ring
  have hP2 : 2 * (∑ i ∈ X, ∑ j ∈ X.erase i, x i * x j * H i j) ≥
      -((∑ i ∈ X, ∑ j ∈ X.erase i, x i * x i * c i j) +
        (∑ i ∈ X, ∑ j ∈ X.erase i, x j * x j * c j i)) := by
    have step : ∀ i ∈ X,
        -((∑ j ∈ X.erase i, x i * x i * c i j) +
            (∑ j ∈ X.erase i, x j * x j * c j i)) ≤
          ∑ j ∈ X.erase i, 2 * (x i * x j * H i j) := by
      intro i hi
      have hsum := Finset.sum_le_sum (s := X.erase i)
        (f := fun j => -(x i * x i * c i j + x j * x j * c j i))
        (g := fun j => 2 * (x i * x j * H i j))
        (fun j hj => key i hi j (Finset.mem_of_mem_erase hj)
          (Ne.symm (Finset.mem_erase.mp hj).1))
      have hL : (∑ j ∈ X.erase i,
          -(x i * x i * c i j + x j * x j * c j i)) =
          -((∑ j ∈ X.erase i, x i * x i * c i j) +
            (∑ j ∈ X.erase i, x j * x j * c j i)) := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rw [hL] at hsum
      exact hsum
    have hsum := Finset.sum_le_sum (s := X) (fun i hi => step i hi)
    have hL : (∑ i ∈ X, -((∑ j ∈ X.erase i, x i * x i * c i j) +
          (∑ j ∈ X.erase i, x j * x j * c j i))) =
        -((∑ i ∈ X, ∑ j ∈ X.erase i, x i * x i * c i j) +
          (∑ i ∈ X, ∑ j ∈ X.erase i, x j * x j * c j i)) := by
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have hR : (∑ i ∈ X, ∑ j ∈ X.erase i, 2 * (x i * x j * H i j)) =
        2 * ∑ i ∈ X, ∑ j ∈ X.erase i, x i * x j * H i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    rw [hL, hR] at hsum
    exact hsum
  have hC1 : (∑ i ∈ X, ∑ j ∈ X.erase i, x i * x i * c i j) ≤
      ∑ i ∈ X, x i * x i * H i i := by
    apply Finset.sum_le_sum
    intro i hi
    have hx2 : 0 ≤ x i * x i := mul_self_nonneg _
    have h2 : (∑ j ∈ X.erase i, c i j) ≤ ∑ j ∈ X, c i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i X)
        (fun j hj _ => hc0 i hi j hj)
    have h3 : (∑ j ∈ X, c i j) ≤ H i i := hrow i hi
    calc (∑ j ∈ X.erase i, x i * x i * c i j)
        = x i * x i * ∑ j ∈ X.erase i, c i j := by rw [Finset.mul_sum]
      _ ≤ x i * x i * ∑ j ∈ X, c i j :=
          mul_le_mul_of_nonneg_left h2 hx2
      _ ≤ x i * x i * H i i := mul_le_mul_of_nonneg_left h3 hx2
  have hC2 : (∑ i ∈ X, ∑ j ∈ X.erase i, x j * x j * c j i) ≤
      ∑ i ∈ X, x i * x i * H i i := by
    have h1 : (∑ i ∈ X, ∑ j ∈ X.erase i, x j * x j * c j i) ≤
        ∑ i ∈ X, ∑ j ∈ X, x j * x j * c j i := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i X)
      intro j hj _
      exact mul_nonneg (mul_self_nonneg (x j)) (hc0 j hj i hi)
    have h2 : (∑ i ∈ X, ∑ j ∈ X, x j * x j * c j i) =
        ∑ j ∈ X, ∑ i ∈ X, x j * x j * c j i := Finset.sum_comm
    have h3 : (∑ j ∈ X, ∑ i ∈ X, x j * x j * c j i) ≤
        ∑ j ∈ X, x j * x j * H j j := by
      apply Finset.sum_le_sum
      intro j hj
      have hmul : (∑ i ∈ X, x j * x j * c j i) =
          x j * x j * ∑ i ∈ X, c j i := by rw [Finset.mul_sum]
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (hrow j hj) (mul_self_nonneg (x j))
    exact h1.trans (h2.trans_le h3)
  have hA : (∑ i ∈ X, x i * x i * H i i) +
      ∑ i ∈ X, ∑ j ∈ X.erase i, x i * x j * H i j ≥ 0 := by
    linarith [hP2, hC1, hC2]
  rw [hsplit]
  linarith [hA]
