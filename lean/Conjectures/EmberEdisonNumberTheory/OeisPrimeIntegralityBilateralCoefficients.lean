import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients : (∀ (R : Type*) [CommRing R], ∃ D : ℕ → ℕ → PowerSeries R → R,
  (∀ (p N : ℕ) (F : PowerSeries R) (u : (PowerSeries R)ˣ) (U : ℕ → (PowerSeries R)ˣ),
    (u : PowerSeries R) = 1 + PowerSeries.X * F →
    (∀ j, (U j : PowerSeries R) = 1 + PowerSeries.X ^ (j + 2) * F) →
    D p N F = Finset.sum (Finset.range (N + 2)) (fun n => (-1 : R) ^ n * PowerSeries.coeff (N + 1)
    (PowerSeries.X ^ (p * n) * (F + PowerSeries.X ^ n) ^ (p * n))) +
  Finset.sum (Finset.range (N + 2)) (fun j => (-1 : R) ^ (j + 2) * PowerSeries.coeff (N + 1)
    (PowerSeries.X ^ (p * (j + 2) * (j + 1)) *
      (↑(((U j)⁻¹) ^ (p * (j + 2))) : PowerSeries R))) -
  PowerSeries.coeff (N + 1) (↑((u⁻¹) ^ p) : PowerSeries R)) ∧
  (∀ (F G : PowerSeries R) (p N : ℕ), 2 ≤ p →
    (∀ i < N, PowerSeries.coeff i F = PowerSeries.coeff i G) →
    D p N F - D p N G = (p : R) * (PowerSeries.coeff N F - PowerSeries.coeff N G))) := by
  exact A380681.Bilateral.diagonalCoeff_spec
