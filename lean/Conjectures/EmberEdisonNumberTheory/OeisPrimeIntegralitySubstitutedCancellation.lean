import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralitySubstitutedCancellation.SubstitutedCancellation

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#1-the-key-identity
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralitySubstitutedCancellation : (∀ {R : Type*} [CommRing R] (Y : PowerSeries R) (k : ℕ)
    (u : ℕ → (PowerSeries R)ˣ),
  (∀ m, 0 < m → (u m : PowerSeries R) = 1 - PowerSeries.X ^ m * Y) →
  (Finset.range (k + 1)).sum (fun n =>
    PowerSeries.coeff k (PowerSeries.X ^ n * (Y - PowerSeries.X ^ n) ^ n)) +
  (Finset.Icc 1 (k + 1)).sum (fun m => (-1 : R) ^ m *
    PowerSeries.coeff k (PowerSeries.X ^ (m * (m - 1)) *
      (↑((u m)⁻¹ ^ m) : PowerSeries R))) = 0) := by
  exact A380681.SubstitutedCancellation.cancelled
