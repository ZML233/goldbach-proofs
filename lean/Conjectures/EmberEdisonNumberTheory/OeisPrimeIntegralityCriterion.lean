import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityRationalRecurrence
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityPrime
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityComposite
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityUnitParameter

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityCriterion : ((∀ F : PowerSeries ℚ, ¬
    (∀ n : ℕ, A380681.Bilateral.diagonalCoeff 1 n F = if n = 0 then (1 : ℚ) else 0)) ∧
  (∀ p : ℕ, 2 ≤ p →
    (∃! F : PowerSeries ℚ, (∀ n : ℕ, A380681.Bilateral.diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0)) ∧
    (∀ F : PowerSeries ℚ, (∀ n : ℕ, A380681.Bilateral.diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0) →
      (p.Prime ↔ ∃ A : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) A = F)))) := by
  constructor
  · intro F hF
    have hi := hF 0
    rw [Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityUnitParameter F] at hi
    norm_num at hi
  · intro p hp
    refine ⟨Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityRationalRecurrence p hp, ?_⟩
    intro F hF
    constructor
    · intro hprime
      letI : Fact p.Prime := ⟨hprime⟩
      exact Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityPrime p F hF
    · intro hint
      by_contra hnotprime
      exact Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityComposite p F hp hnotprime hF hint
