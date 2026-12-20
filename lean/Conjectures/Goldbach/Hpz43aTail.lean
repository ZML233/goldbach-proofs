import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz43aTail : (by
  classical
  exact
    ∀ (R : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℚ) (k : ℕ),
      (∑ j ∈ Finset.range (k+1), (-1 : ℚ)^j *
        ∑ x ∈ R, w x * ((m x).choose j : ℚ)) =
        (∑ x ∈ R.filter (fun x => m x = 0), w x) +
          (-1 : ℚ)^k * ∑ x ∈ R.filter (fun x => k < m x),
            w x * ((m x - 1).choose k : ℚ)) := by
  classical
  intro R m w k
  have aux (n j : ℕ) : (∑ i ∈ range (j+1), (-1:ℚ)^i * (n+1).choose i) =
      (-1:ℚ)^j * n.choose j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ', pow_succ, Nat.cast_add]
      ring
  simp only [mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  simp_rw [← mul_assoc, mul_comm _ (w x), mul_assoc, ← mul_sum]
  cases m x with
  | zero =>
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
      simp
    · simp
  | succ n =>
    rw [aux]
    by_cases h : k < n+1
    · simp [h]
    · simp [h, Nat.choose_eq_zero_of_lt (show n < k by omega)]
