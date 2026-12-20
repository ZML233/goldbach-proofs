import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityStableSums.StableSums

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityStableSums : (∀ {R : Type*} [CommRing R] (F G : PowerSeries R) (p N A B : ℕ),
  2 ≤ p →
  (∀ i < N, PowerSeries.coeff i F = PowerSeries.coeff i G) →
  ∀ u v : ℕ → (PowerSeries R)ˣ,
    (∀ j, (u j : PowerSeries R) = 1 + PowerSeries.X ^ (j + 2) * F) →
    (∀ j, (v j : PowerSeries R) = 1 + PowerSeries.X ^ (j + 2) * G) →
    (Finset.sum (Finset.range A) (fun n => (-1 : R) ^ n *
      PowerSeries.coeff (N + 1) (PowerSeries.X ^ (p * n) * (F + PowerSeries.X ^ n) ^ (p * n))) =
     Finset.sum (Finset.range A) (fun n => (-1 : R) ^ n *
      PowerSeries.coeff (N + 1) (PowerSeries.X ^ (p * n) * (G + PowerSeries.X ^ n) ^ (p * n)))) ∧
    (Finset.sum (Finset.range B) (fun j => (-1 : R) ^ (j + 2) *
      PowerSeries.coeff (N + 1) (PowerSeries.X ^ (p * (j + 2) * (j + 1)) *
        (↑(((u j)⁻¹) ^ (p * (j + 2))) : PowerSeries R))) =
     Finset.sum (Finset.range B) (fun j => (-1 : R) ^ (j + 2) *
      PowerSeries.coeff (N + 1) (PowerSeries.X ^ (p * (j + 2) * (j + 1)) *
        (↑(((v j)⁻¹) ^ (p * (j + 2))) : PowerSeries R))))) := by
  exact A380681.StableSums.sum_eq_of_eq_below
