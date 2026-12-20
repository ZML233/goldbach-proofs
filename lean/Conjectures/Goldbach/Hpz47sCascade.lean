import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz47sCascade : (by
  classical
  exact
    ∀ (n : ℕ) (X k d L : ℕ → ℕ),
      (∀ i < n, k i * X i ≤ d i * X (i + 1) + L i) →
      (∏ i ∈ Finset.range n, k i) * X 0 ≤
        (∏ i ∈ Finset.range n, d i) * X n +
        ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, d i) *
          (∏ i ∈ Finset.Ico (j + 1) n, k i) * L j) := by
  intro n X k d L h
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have ih' : (∏ i ∈ Finset.range n, k i) * X 0 ≤
        (∏ i ∈ Finset.range n, d i) * X n +
        ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, d i) *
          (∏ i ∈ Finset.Ico (j + 1) n, k i) * L j :=
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hstep : k n * X n ≤ d n * X (n + 1) + L n := h n (Nat.lt_succ_self n)
    have hmul : k n * ((∏ i ∈ Finset.range n, k i) * X 0) ≤
        k n * ((∏ i ∈ Finset.range n, d i) * X n +
        ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, d i) *
          (∏ i ∈ Finset.Ico (j + 1) n, k i) * L j) :=
      Nat.mul_le_mul_left (k n) ih'
    have hlast : (∏ i ∈ Finset.range n, d i) * (k n * X n) ≤
        (∏ i ∈ Finset.range n, d i) * (d n * X (n + 1) + L n) :=
      Nat.mul_le_mul_left (∏ i ∈ Finset.range n, d i) hstep
    have hsum :
        k n * ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, d i) *
          (∏ i ∈ Finset.Ico (j + 1) n, k i) * L j =
        ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, d i) *
          (∏ i ∈ Finset.Ico (j + 1) (n + 1), k i) * L j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
      rw [Finset.prod_Ico_succ_top hj']
      ring
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ,
      Finset.Ico_self, Finset.prod_empty, mul_one]
    calc
      (∏ i ∈ Finset.range n, k i) * k n * X 0
          = k n * ((∏ i ∈ Finset.range n, k i) * X 0) := by ring
      _ ≤ k n * ((∏ i ∈ Finset.range n, d i) * X n +
            ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, d i) *
              (∏ i ∈ Finset.Ico (j + 1) n, k i) * L j) := hmul
      _ = (∏ i ∈ Finset.range n, d i) * (k n * X n) +
            k n * ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, d i) *
              (∏ i ∈ Finset.Ico (j + 1) n, k i) * L j := by ring
      _ ≤ (∏ i ∈ Finset.range n, d i) * (d n * X (n + 1) + L n) +
            ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, d i) *
              (∏ i ∈ Finset.Ico (j + 1) (n + 1), k i) * L j := by
          rw [hsum]
          exact Nat.add_le_add_right hlast _
      _ = (∏ i ∈ Finset.range n, d i) * d n * X (n + 1) +
            (∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, d i) *
              (∏ i ∈ Finset.Ico (j + 1) (n + 1), k i) * L j +
            (∏ i ∈ Finset.range n, d i) * L n) := by ring
