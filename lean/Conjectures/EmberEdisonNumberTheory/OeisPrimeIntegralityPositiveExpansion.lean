import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#1-the-key-identity
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityPositiveExpansion : (∀ {R : Type*} [CommRing R] (Y : PowerSeries R) (n k : ℕ),
  PowerSeries.coeff k (PowerSeries.X ^ n * (Y - PowerSeries.X ^ n) ^ n) =
    (Finset.range (n + 1)).sum (fun j =>
      ((-1 : R) ^ (n - j) * (n.choose j : R)) *
        if n * (n - j + 1) ≤ k then
          PowerSeries.coeff (k - n * (n - j + 1)) (Y ^ j)
        else 0)) := by
  intro R _ Y n k
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsign : -(PowerSeries.X ^ n : PowerSeries R) =
      PowerSeries.C (-1 : R) * PowerSeries.X ^ n := by simp
  have hchoose : (↑(n.choose j) : PowerSeries R) = PowerSeries.C (n.choose j : R) := by simp
  rw [hsign, mul_pow, ← map_pow, ← pow_mul, hchoose]
  have hproduct :
      PowerSeries.X ^ n *
          (Y ^ j * (PowerSeries.C ((-1 : R) ^ (n - j)) * PowerSeries.X ^ (n * (n - j))) *
            PowerSeries.C (n.choose j : R)) =
        PowerSeries.C ((-1 : R) ^ (n - j) * (n.choose j : R)) *
          (PowerSeries.X ^ (n * (n - j + 1)) * Y ^ j) := by
    rw [map_mul, Nat.mul_succ, pow_add]
    ac_rfl
  rw [hproduct, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
