import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralitySubstitutedCancellation.SubstitutedCancellation

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityUnitParameter : (∀ (F : PowerSeries ℚ), A380681.Bilateral.diagonalCoeff 1 0 F = 0) := by
  intro F
  let u := fun m : ℕ => A380681.Bilateral.shiftedUnit F (m - 1)
  have hu (m : ℕ) (hm : 0 < m) : (u m : PowerSeries ℚ) = 1 + PowerSeries.X ^ m * F := by
    simp only [u, A380681.Bilateral.shiftedUnit_val, show m - 1 + 1 = m by omega]
  have h := A380681.SubstitutedCancellation.normalized F 1 2 3 (by omega) (by omega) u hu
  have hset : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [hset] at h
  simp [A380681.Bilateral.diagonalCoeff, Finset.sum_range_succ, u] at h ⊢
  linear_combination h
