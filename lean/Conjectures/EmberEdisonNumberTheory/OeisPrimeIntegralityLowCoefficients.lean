import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLowCoefficients.LowCoefficients

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#4-p-composite--f--zx
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLowCoefficients : (∀ {R : Type*} [CommRing R] (p N : ℕ) (F : PowerSeries R),
  N + 1 < p →
  A380681.Bilateral.diagonalCoeff p N F =
    -PowerSeries.coeff (N + 1) (↑((A380681.Bilateral.shiftedUnit F 0)⁻¹ ^ p) : PowerSeries R)) := by
  exact A380681.Bilateral.diagonalCoeff_below
