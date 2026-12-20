import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityUnitParameter
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityRationalRecurrence
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityPrime
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityComposite

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityComplete : ((¬ ∃ F : PowerSeries ℚ, ∀ n : ℕ,
    A380681.Bilateral.diagonalCoeff 1 n F = if n = 0 then (1 : ℚ) else 0) ∧
  ∀ p : ℕ, 2 ≤ p →
    (∃! F : PowerSeries ℚ, ∀ n : ℕ,
      A380681.Bilateral.diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0) ∧
    (∀ F : PowerSeries ℚ,
      (∀ n : ℕ, A380681.Bilateral.diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0) →
      ((∃ A : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) A = F) ↔ p.Prime))) := by
  constructor
  · rintro ⟨F, hF⟩
    have h := hF 0
    rw [Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityUnitParameter F, if_pos rfl] at h
    exact zero_ne_one h
  refine fun p hp => ⟨Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityRationalRecurrence p hp, ?_⟩
  intro F hF
  constructor
  · intro h
    by_contra hcomp
    exact Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityComposite p F hp hcomp hF h
  · intro h
    letI : Fact p.Prime := ⟨h⟩
    exact Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityPrime p F hF
