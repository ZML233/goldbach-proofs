import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients

/-
SPDX-License-Identifier: Apache-2.0
Isolate the index minus one term in low degrees.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#4-p-composite--f--zx
-/

namespace A380681.Bilateral

open PowerSeries Finset

theorem diagonalCoeff_below : (∀ {R : Type*} [CommRing R] (p N : ℕ) (F : PowerSeries R),
  N + 1 < p →
  A380681.Bilateral.diagonalCoeff p N F =
    -PowerSeries.coeff (N + 1) (↑((A380681.Bilateral.shiftedUnit F 0)⁻¹ ^ p) : PowerSeries R)) := by
  intro R _ p N F hp
  have hpos : (∑ n ∈ range (N + 2), (-1 : R) ^ n * coeff (N + 1)
      (X ^ (p * n) * (F + X ^ n) ^ (p * n))) = 0 := by
    apply sum_eq_zero
    intro n _
    by_cases hn : n = 0
    · subst n
      simp [coeff_one]
    · have hmul : p ≤ p * n := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
      rw [coeff_X_pow_mul', if_neg (not_le_of_gt (hp.trans_le hmul)), mul_zero]
  have hneg : (∑ j ∈ range (N + 2), (-1 : R) ^ (j + 2) * coeff (N + 1)
      (X ^ (p * (j + 2) * (j + 1)) *
        (↑((shiftedUnit F (j + 1))⁻¹ ^ (p * (j + 2))) : PowerSeries R))) = 0 := by
    apply sum_eq_zero
    intro j _
    have hmul : p ≤ p * (j + 2) * (j + 1) :=
      (Nat.le_mul_of_pos_right p (by omega : 0 < j + 2)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < j + 1))
    rw [coeff_X_pow_mul', if_neg (not_le_of_gt (hp.trans_le hmul)), mul_zero]
  unfold diagonalCoeff
  rw [hpos, hneg, add_zero, zero_sub]

end A380681.Bilateral
