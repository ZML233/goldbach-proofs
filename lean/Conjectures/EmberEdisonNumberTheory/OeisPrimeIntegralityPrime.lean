import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityPrime.IntegralSolution

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#3-p-prime--f--zx
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityPrime : (∀ (p : ℕ) [Fact p.Prime] (F : PowerSeries ℚ),
  (∀ n : ℕ, A380681.Bilateral.diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0) →
    ∃ A : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) A = F) := by
  exact A380681.Bilateral.integral_of_solution
