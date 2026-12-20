import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityCoefficientStep.CoefficientStep

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityCoefficientStep : (∀ {R : Type*} [CommRing R] (F G : PowerSeries R) (p N A B : ℕ),
  2 ≤ p →
  (∀ i < N, PowerSeries.coeff i F = PowerSeries.coeff i G) →
  ∀ (u v : (PowerSeries R)ˣ) (U V : ℕ → (PowerSeries R)ˣ),
    (u : PowerSeries R) = 1 + PowerSeries.X * F →
    (v : PowerSeries R) = 1 + PowerSeries.X * G →
    (∀ j, (U j : PowerSeries R) = 1 + PowerSeries.X ^ (j + 2) * F) →
    (∀ j, (V j : PowerSeries R) = 1 + PowerSeries.X ^ (j + 2) * G) →
    let P : PowerSeries R → R := fun H => Finset.sum (Finset.range A) (fun n =>
      (-1 : R) ^ n * PowerSeries.coeff (N + 1)
        (PowerSeries.X ^ (p * n) * (H + PowerSeries.X ^ n) ^ (p * n)))
    let M : (ℕ → (PowerSeries R)ˣ) → R := fun W => Finset.sum (Finset.range B) (fun j =>
      (-1 : R) ^ (j + 2) * PowerSeries.coeff (N + 1)
        (PowerSeries.X ^ (p * (j + 2) * (j + 1)) *
          (↑(((W j)⁻¹) ^ (p * (j + 2))) : PowerSeries R)))
    P F + M U - PowerSeries.coeff (N + 1) (↑((u⁻¹) ^ p) : PowerSeries R) -
      (P G + M V - PowerSeries.coeff (N + 1) (↑((v⁻¹) ^ p) : PowerSeries R)) =
        (p : R) * (PowerSeries.coeff N F - PowerSeries.coeff N G)) := by
  exact A380681.CoefficientStep.difference_eq
