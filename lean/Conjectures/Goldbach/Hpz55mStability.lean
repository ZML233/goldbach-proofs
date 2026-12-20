import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz55mStability : (by
  classical
  exact
    ∀ (n : ℕ) (x y : ℕ → ℤ),
      (∀ i, i+1 < n → x i < x (i+1)) →
      let D := fun k => ∑ i ∈ Finset.range k, (x i - y i)
      D n = 0 → (∀ k ≤ n, 0 ≤ D k) →
      (∑ i ∈ Finset.range n, (y i - x i)^2) + 2 * (∑ k ∈ Finset.range n, D k) ≤
        (∑ i ∈ Finset.range n, (y i)^2) - ∑ i ∈ Finset.range n, (x i)^2) := by
  intro n x y hx D hn hd
  let F := fun i => x (i-1) * D i
  have zero : D 0 = 0 := by simp [D]
  have step (i : ℕ) (hi : i ∈ range n) :
      (y i - x i)^2 + 2 * D i ≤
        (y i)^2 - (x i)^2 + 2 * (F (i+1) - F i) := by
    have inc : D (i+1) = D i + (x i - y i) := sum_range_succ _ _
    have gap : D i ≤ (x i - x (i-1)) * D i := by
      cases i with
      | zero => simp [zero]
      | succ j =>
        have lt := hx j (mem_range.mp hi)
        exact le_mul_of_one_le_left (hd _ (mem_range.mp hi).le) (by simpa using
          (show 1 ≤ x (j+1) - x j by omega))
    unfold F
    rw [inc, Nat.add_sub_cancel]
    linarith only [gap]
  have total := sum_le_sum step
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_range_sub] at total
  simpa only [F, hn, zero, mul_zero, sub_zero, add_zero] using total
