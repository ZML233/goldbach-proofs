import Mathlib

theorem Conjectures.Goldbach.Hpz42aStars : (by
  classical
  exact
    ∀ (T : Finset ℕ) (d : ℕ → ℕ) (a r k : ℕ),
      0 < k → T.card * a + r ≤ ∑ i ∈ T, d i →
      T.card * a.choose k + r * a.choose (k-1) ≤ ∑ i ∈ T, (d i).choose k) := by
  classical
  intro T d a r k hk h
  cases k with
  | zero => omega
  | succ j =>
    have tangent (x : ℕ) :
        a.choose (j+1) + x * a.choose j ≤ x.choose (j+1) + a * a.choose j := by
      rcases le_total a x with hx | hx
      · induction x, hx using Nat.le_induction with
        | base => exact le_rfl
        | succ x hx ih =>
          rw [Nat.choose_succ_succ', Nat.add_mul, one_mul]
          have hl := Nat.choose_le_choose j hx
          omega
      · have aux (n : ℕ) (hn : x ≤ n) (ha : n ≤ a) :
            n.choose (j+1) + x * a.choose j ≤ x.choose (j+1) + n * a.choose j := by
          induction n, hn using Nat.le_induction with
          | base => exact le_rfl
          | succ n hn ih =>
            rw [Nat.choose_succ_succ', Nat.add_mul, one_mul]
            have le : n ≤ a := by omega
            have hl := Nat.choose_le_choose j le
            have hp := ih le
            omega
        exact aux a hx le_rfl
    have hs := Finset.sum_le_sum (s := T) (fun i _ => tangent (d i))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, smul_eq_mul, smul_eq_mul, ← Finset.sum_mul, ← mul_assoc] at hs
    have hh := Nat.mul_le_mul_right (a.choose j) h
    rw [Nat.add_mul] at hh
    rw [Nat.succ_sub_one]
    omega
