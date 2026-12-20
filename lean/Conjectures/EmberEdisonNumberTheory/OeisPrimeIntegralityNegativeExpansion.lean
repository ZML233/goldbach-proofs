import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityNegativeExpansion.NegativeExpansion

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#1-the-key-identity
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityNegativeExpansion : (∀ {R : Type*} [CommRing R] (Y : PowerSeries R) (m d k : ℕ),
    0 < m → ∀ u : (PowerSeries R)ˣ,
    (u : PowerSeries R) = 1 - PowerSeries.X ^ m * Y →
    PowerSeries.coeff k (↑((u⁻¹) ^ (d + 1)) : PowerSeries R) =
      (Finset.range (k + 1)).sum (fun j ↦
        ((d + j).choose d : R) *
          if m * j ≤ k then PowerSeries.coeff (k - m * j) (Y ^ j) else 0)) := by
  exact A380681.NegativeExpansion.coeff_inverse_pow
