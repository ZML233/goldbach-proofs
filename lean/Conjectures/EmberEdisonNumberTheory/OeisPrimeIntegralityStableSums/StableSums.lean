import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityTruncation.Truncation

/-
SPDX-License-Identifier: Apache-2.0
Apply the archived truncation estimates to both finite sums in the recurrence.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

namespace A380681.StableSums

open PowerSeries

theorem sum_eq_of_eq_below : (∀ {R : Type*} [CommRing R] (F G : PowerSeries R) (p N A B : ℕ),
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
  intro R _ F G p N A B hp h u v hu hv
  obtain ⟨hpos, hneg⟩ := A380681.Truncation.coeff_eq_of_eq_below F G N h
  constructor
  · apply Finset.sum_congr rfl
    intro n _
    apply congrArg (fun z : R => (-1 : R) ^ n * z)
    cases n with
    | zero => simp
    | succ n =>
      have he : 2 ≤ p * (n + 1) :=
        hp.trans (by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (Nat.succ_pos n))
      exact hpos (p * (n + 1)) (p * (n + 1)) (N + 1) (X ^ (n + 1)) (by omega)
  · apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun z : R => (-1 : R) ^ (j + 2) * z)
    exact hneg (p * (j + 2) * (j + 1)) (j + 2) (p * (j + 2)) (N + 1)
      (u j) (v j) (hu j) (hv j) (by omega)

end A380681.StableSums
