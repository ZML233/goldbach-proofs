import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityTruncation.Truncation

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityTruncation : (∀ {R : Type*} [CommRing R] (F G : PowerSeries R) (N : ℕ),
    (∀ i < N, PowerSeries.coeff i F = PowerSeries.coeff i G) →
    (∀ (e a k : ℕ) (B : PowerSeries R), k < N + e →
      PowerSeries.coeff k (PowerSeries.X ^ e * (F + B) ^ a) =
        PowerSeries.coeff k (PowerSeries.X ^ e * (G + B) ^ a)) ∧
    (∀ (e m a k : ℕ) (u v : (PowerSeries R)ˣ),
      (u : PowerSeries R) = 1 + PowerSeries.X ^ m * F →
      (v : PowerSeries R) = 1 + PowerSeries.X ^ m * G →
      k < N + m + e →
      PowerSeries.coeff k (PowerSeries.X ^ e * (↑((u⁻¹) ^ a) : PowerSeries R)) =
        PowerSeries.coeff k (PowerSeries.X ^ e * (↑((v⁻¹) ^ a) : PowerSeries R)))) := by
  exact A380681.Truncation.coeff_eq_of_eq_below
