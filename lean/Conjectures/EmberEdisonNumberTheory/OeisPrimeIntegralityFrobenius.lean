import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityFrobenius.PrimeFrobenius

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#3-p-prime--f--zx
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityFrobenius : (∀ (p : ℕ) [hp : Fact p.Prime] (F : PowerSeries ℤ),
      let r := PowerSeries.map (Int.castRingHom (ZMod p))
      let E := PowerSeries.expand p hp.out.ne_zero (r F)
      (∀ n : ℕ,
        r ((-1 : PowerSeries ℤ) ^ n * PowerSeries.X ^ (p * n) *
            (F + PowerSeries.X ^ n) ^ (p * n)) =
          (-1 : PowerSeries (ZMod p)) ^ n * PowerSeries.X ^ (p * n) *
            (E + PowerSeries.X ^ (n * p)) ^ n) ∧
      (∀ (m : ℕ) (u : (PowerSeries ℤ)ˣ),
        (u : PowerSeries ℤ) = 1 + PowerSeries.X ^ m * F →
        ∃ v : (PowerSeries (ZMod p))ˣ,
          (v : PowerSeries (ZMod p)) = 1 + PowerSeries.X ^ (m * p) * E ∧
          r ((-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (p * m * (m - 1)) *
            (↑(u ^ (-((p : ℤ) * (m : ℤ)))) : PowerSeries ℤ)) =
          (-1 : PowerSeries (ZMod p)) ^ m * PowerSeries.X ^ (p * m * (m - 1)) *
            (↑(v ^ (-(m : ℤ))) : PowerSeries (ZMod p)))) := by
  intro p hp F
  exact ⟨OEISPrimeFrobenius.nonnegative_summand p F,
    OEISPrimeFrobenius.shifted_negative_summand p F⟩
