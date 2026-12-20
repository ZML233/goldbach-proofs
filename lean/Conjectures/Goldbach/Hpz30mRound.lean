import Mathlib
open Finset
set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.Hpz30mRound : (by
  classical
  exact
    ∀ (I J G : Finset ℕ) (B : ℕ → Finset ℕ) (w : ℕ → ℕ → ℤ) (C : ℕ → ℤ) (d : ℕ),
      G ⊆ I → (∀ j ∈ J, B j ⊆ I ∧ 0 < C j) →
      (∀ i ∈ I, (J.filter fun j => i ∈ B j).card ≤ d) →
      (∀ j ∈ J, ∀ i ∈ B j, w j i ≤ if i ∈ G then C j else 0) →
      (∑ j ∈ J, max 0 (((∑ i ∈ B j, w j i) + C j - 1) / C j)) ≤
        (d : ℤ) * G.card) := by
  classical
  intro I J G B w C d hG hB deg hw
  have each (j) (hj : j ∈ J) :
      max 0 (((∑ i ∈ B j, w j i) + C j - 1) / C j) ≤ ((G ∩ B j).card:ℤ) := by
    have le := sum_le_sum (hw j hj)
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul] at le
    refine max_le (by omega) ?_
    apply Int.lt_add_one_iff.mp
    rw [Int.ediv_lt_iff_lt_mul (hB j hj).2]
    linarith
  apply le_trans (sum_le_sum each)
  calc
    _ = ∑ j ∈ J, ∑ i ∈ G, if i ∈ B j then (1:ℤ) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter,filter_mem_eq_inter]
      simp
    _ ≤ ∑ _i ∈ G, (d:ℤ) := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast deg i (hG hi)
    _ = _ := by simp [mul_comm]
