import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open scoped BigOperators

namespace Oeis.A333593

def nonmultipleProduct (p k : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ i ∈ (Finset.range k).filter (fun i => ¬ p ∣ i + 1), f (i + 1)

private theorem nonmultipleProduct_succ (p k : ℕ) (f : ℕ → ℕ) :
    nonmultipleProduct p (k + 1) f =
      nonmultipleProduct p k f * (if p ∣ k + 1 then 1 else f (k + 1)) := by
  simp only [nonmultipleProduct, Finset.prod_filter, Finset.prod_range_succ]
  by_cases h : p ∣ k + 1 <;> simp [h]

private theorem choose_add_succ_mul (M k : ℕ) :
    (M + (k + 1)).choose (k + 1) * (k + 1) = (M + (k + 1)) * (M + k).choose k := by
  simpa only [Nat.add_assoc] using (Nat.add_one_mul_choose_eq (M + k) k).symm

theorem shifted_choose_mul_pred (M j : ℕ) (hj : 0 < j) :
    j * (M + j - 1).choose j = M * (M + j - 1).choose (j - 1) := by
  have hsucc : j - 1 + 1 = j := by omega
  have hsub : M + j - 1 - (j - 1) = M := by omega
  rw [Nat.mul_comm j, Nat.mul_comm M]
  simpa only [hsucc, hsub] using Nat.choose_succ_right_eq (M + j - 1) (j - 1)

theorem choose_mul_nonmultipleProduct {p : ℕ} (hp : 0 < p) (m k : ℕ) :
    (p * m + k).choose k * nonmultipleProduct p k id =
      (m + k / p).choose (k / p) * nonmultipleProduct p k (fun j => p * m + j) := by
  induction k with
  | zero => simp [nonmultipleProduct]
  | succ k ih =>
    by_cases hd : p ∣ k + 1
    · have hdiv : (k + 1) / p = k / p + 1 := Nat.succ_div_of_dvd hd
      have hk : k + 1 = p * (k / p + 1) := by
        rw [← hdiv, Nat.mul_div_cancel' hd]
      have htop : p * m + (k + 1) = p * (m + (k / p + 1)) := by
        rw [hk, Nat.mul_add p m (k / p + 1)]
      have hmul : (p * m + (k + 1)).choose (k + 1) * (k / p + 1) =
          (m + (k / p + 1)) * (p * m + k).choose k := by
        apply Nat.eq_of_mul_eq_mul_left hp
        calc
          _ = (p * m + (k + 1)).choose (k + 1) * (p * (k / p + 1)) := by ac_rfl
          _ = (p * m + (k + 1)) * (p * m + k).choose k := by
            rw [← hk, choose_add_succ_mul]
          _ = _ := by rw [htop, Nat.mul_assoc]
      simp only [nonmultipleProduct_succ, hd, ite_true, mul_one, hdiv]
      have hpos : 0 < k / p + 1 := Nat.succ_pos _
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc
        _ = ((p * m + (k + 1)).choose (k + 1) * (k / p + 1)) *
            nonmultipleProduct p k id := by ac_rfl
        _ = (m + (k / p + 1)) * ((p * m + k).choose k * nonmultipleProduct p k id) := by
          rw [hmul, Nat.mul_assoc]
        _ = (m + (k / p + 1)) * ((m + k / p).choose (k / p) *
            nonmultipleProduct p k (fun j => p * m + j)) := by rw [ih]
        _ = _ := by rw [← Nat.mul_assoc, ← choose_add_succ_mul]; ac_rfl
    · have hdiv : (k + 1) / p = k / p := Nat.succ_div_of_not_dvd hd
      simp only [nonmultipleProduct_succ, hd, ite_false, hdiv, id_eq]
      calc
        _ = ((p * m + (k + 1)).choose (k + 1) * (k + 1)) *
            nonmultipleProduct p k id := by ac_rfl
        _ = (p * m + (k + 1)) * ((p * m + k).choose k * nonmultipleProduct p k id) := by
          rw [choose_add_succ_mul, Nat.mul_assoc]
        _ = _ := by rw [ih]; ac_rfl

private theorem shifted_choose_mul (M j : ℕ) (hj : 0 < M + j) :
    (M + j - 1).choose j * (M + j) = (M + j).choose j * M := by
  have hs : M + j - 1 + 1 = M + j := by omega
  have hsub : M + j - j = M := by omega
  simpa only [hs, hsub] using Nat.choose_mul_succ_eq (M + j - 1) j

theorem shifted_choose_mul_nonmultipleProduct {p : ℕ} (hp : 0 < p) (m j : ℕ) :
    (p * m + p * j - 1).choose (p * j) * nonmultipleProduct p (p * j) id =
      (m + j - 1).choose j * nonmultipleProduct p (p * j) (fun i => p * m + i) := by
  by_cases hj : j = 0
  · simp [hj, nonmultipleProduct]
  have hsum : 0 < m + j := by omega
  have hscale : p * m + p * j = p * (m + j) := (Nat.mul_add _ _ _).symm
  have hscaled : 0 < p * m + p * j := by rw [hscale]; exact Nat.mul_pos hp hsum
  have hlarge : (p * m + p * j - 1).choose (p * j) * (m + j) =
      (p * m + p * j).choose (p * j) * m := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      _ = (p * m + p * j - 1).choose (p * j) * (p * (m + j)) := by ac_rfl
      _ = (p * m + p * j).choose (p * j) * (p * m) := by
        rw [← hscale, shifted_choose_mul _ _ hscaled]
      _ = _ := by ac_rfl
  have hbinomial := choose_mul_nonmultipleProduct hp m (p * j)
  rw [Nat.mul_div_cancel_left j hp] at hbinomial
  apply Nat.eq_of_mul_eq_mul_left hsum
  calc
    _ = ((p * m + p * j - 1).choose (p * j) * (m + j)) *
        nonmultipleProduct p (p * j) id := by ac_rfl
    _ = m * ((p * m + p * j).choose (p * j) * nonmultipleProduct p (p * j) id) := by
      rw [hlarge]; ac_rfl
    _ = m * ((m + j).choose j * nonmultipleProduct p (p * j) (fun i => p * m + i)) := by
      rw [hbinomial]
    _ = _ := by
      rw [← Nat.mul_assoc, Nat.mul_comm m ((m + j).choose j), ← shifted_choose_mul _ _ hsum]
      ac_rfl

end Oeis.A333593
