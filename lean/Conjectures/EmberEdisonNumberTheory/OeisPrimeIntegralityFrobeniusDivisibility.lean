import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityFrobeniusDivisibility.FrobeniusDivisibility

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#3-p-prime--f--zx
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityFrobeniusDivisibility : (∀ (p : ℕ) [Fact p.Prime] (k A B : ℕ) (F : PowerSeries ℤ)
    (u : ℕ → (PowerSeries ℤ)ˣ),
  k + 1 ≤ A → k + 1 ≤ B →
  (∀ m, 0 < m → (u m : PowerSeries ℤ) = 1 + PowerSeries.X ^ m * F) →
  (p : ℤ) ∣ PowerSeries.coeff k
    ((Finset.range A).sum (fun n => (-1 : PowerSeries ℤ) ^ n * PowerSeries.X ^ (p * n) *
        (F + PowerSeries.X ^ n) ^ (p * n)) +
      (Finset.Icc 1 B).sum (fun m => (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (p * m * (m - 1)) *
        (↑(u m ^ (-((p : ℤ) * (m : ℤ)))) : PowerSeries ℤ)))) := by
  exact A380681.FrobeniusDivisibility.coeff_dvd
