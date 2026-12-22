import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open scoped BigOperators

namespace Oeis.A333593

theorem geometric_square_truncation {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (1 - z) ^ 2 * (∑ k ∈ Finset.range n, ((k : R) + 1) * z ^ k) =
      1 - ((n : R) + 1) * z ^ n + (n : R) * z ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [Nat.cast_succ, pow_succ]
    ring

theorem one_add_square_mul_truncated_inverse {R : Type*} [CommRing R] (z : R) (n : ℕ)
    (hz : z ^ n = 0) :
    (1 + z) ^ 2 * (∑ k ∈ Finset.range n, ((k : R) + 1) * (-z) ^ k) = 1 := by
  have hz' : (-z) ^ n = 0 := by rw [neg_pow, hz, mul_zero]
  have hnext : (-z) ^ (n + 1) = 0 := by rw [pow_succ, hz', zero_mul]
  simpa only [sub_neg_eq_add, hz', hnext, mul_zero, sub_zero, add_zero] using
    geometric_square_truncation (-z) n

end Oeis.A333593
