import Mathlib

open Finset

theorem Conjectures.Goldbach.RoughSignedWeightComparison : (by
  classical
  exact ∀ (S T : Finset ℕ) (a b : ℕ → ℝ) (K h : ℝ),
    S ⊆ T → 1 ≤ K →
    (∀ n ∈ T, 0 ≤ b n) →
    (∀ n ∈ S, b n ≤ a n ∧ a n ≤ K * b n) →
    let W := ∑ n ∈ S, a n
    let U := ∑ n ∈ T, b n
    let J := ∑ n ∈ T \ S, b n
    let Δ := max (h-U) 0 - max (h-W) 0
    (-J ≤ Δ) ∧ K * Δ ≤ (K-1) * max h 0) := by
  classical
  intro S T a b K h hST hK hb hab
  let W := ∑ n ∈ S, a n
  let U := ∑ n ∈ T, b n
  let J := ∑ n ∈ T \ S, b n
  let V := ∑ n ∈ S, b n
  change -J ≤ max (h-U) 0 - max (h-W) 0 ∧
    K * (max (h-U) 0 - max (h-W) 0) ≤ (K-1) * max h 0
  have hsplit : J + V = U := Finset.sum_sdiff hST
  have hj : 0 ≤ J := Finset.sum_nonneg fun n hn => hb n (Finset.mem_sdiff.mp hn).1
  have hl : V ≤ W := Finset.sum_le_sum fun n hn => (hab n hn).1
  have hk : 0 ≤ K := by linarith
  have hw : W ≤ K * U := by
    calc
      W ≤ ∑ n ∈ S, K * b n := Finset.sum_le_sum fun n hn => (hab n hn).2
      _ = K * V := (Finset.mul_sum _ _ _).symm
      _ ≤ K * U := mul_le_mul_of_nonneg_left (by linarith) hk
  have h0 : 0 ≤ max (h-W) 0 := le_max_right _ _
  have h1 : h-W ≤ max (h-W) 0 := le_max_left _ _
  have h2 : 0 ≤ (K-1) * max h 0 :=
    mul_nonneg (sub_nonneg.mpr hK) (le_max_right _ _)
  constructor
  · have hm : max (h-W) 0 ≤ max (h-U) 0 + J := by
      apply max_le
      · linarith [le_max_left (h-U) 0]
      · exact add_nonneg (le_max_right _ _) hj
    linarith
  · rcases le_total (h-U) 0 with hu | hu
    · rw [max_eq_right hu]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr h0)) h2
    · rw [max_eq_left hu]
      have h3 := mul_le_mul_of_nonneg_left (le_max_left h 0) (sub_nonneg.mpr hK)
      have h4 := mul_le_mul_of_nonneg_right hK h0
      linarith only [h1, h3, h4, hw]
