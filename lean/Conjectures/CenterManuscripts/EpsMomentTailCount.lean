import Mathlib

open scoped BigOperators

theorem Conjectures.CenterManuscripts.EpsMomentTailCount :
    ∀ (N : ℕ) (a : ℕ → ℝ) (t : ℝ), 0 < t →
      (((Finset.Icc 1 N).filter (fun n => t ≤ |a n|)).card : ℝ) * t ^ 8 ≤
        ∑ n ∈ Finset.Icc 1 N, |a n| ^ 8 := by
  intro N a t ht
  classical
  set S := (Finset.Icc 1 N).filter (fun n => t ≤ |a n|) with hS
  have h1 : (S.card : ℝ) * t ^ 8 = ∑ n ∈ S, t ^ 8 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ n ∈ S, t ^ 8 ≤ ∑ n ∈ S, |a n| ^ 8 := by
    apply Finset.sum_le_sum
    intro n hn
    have h : t ≤ |a n| := (Finset.mem_filter.mp hn).2
    exact pow_le_pow_left₀ ht.le h 8
  have h3 : ∑ n ∈ S, |a n| ^ 8 ≤ ∑ n ∈ Finset.Icc 1 N, |a n| ^ 8 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; exact Finset.mem_of_mem_filter x hx
    · intro x hx hx'; exact pow_nonneg (abs_nonneg _) 8
  linarith
