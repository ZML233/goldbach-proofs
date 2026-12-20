import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityStableSums
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLinearTerm

/-
SPDX-License-Identifier: Apache-2.0
Assemble the two archived coefficient estimates in the triangular recurrence.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

namespace A380681.CoefficientStep

open PowerSeries

theorem difference_eq : (∀ {R : Type*} [CommRing R] (F G : PowerSeries R) (p N A B : ℕ),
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
  intro R _ F G p N A B hp h u v U V hu hv hU hV
  dsimp only
  obtain ⟨hpos, hneg⟩ := Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityStableSums F G p N A B hp h U V hU hV
  rw [hpos, hneg]
  have hu' : (u : PowerSeries R) = 1 - X * (-F) := by
    simpa only [mul_neg, sub_neg_eq_add] using hu
  have hv' : (v : PowerSeries R) = 1 - X * (-G) := by
    simpa only [mul_neg, sub_neg_eq_add] using hv
  have h' : ∀ i < N, coeff i (-F) = coeff i (-G) := by
    intro i hi
    simp only [map_neg, h i hi]
  have hlin := Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLinearTerm (-F) (-G) (p - 1) N h' u v hu' hv'
  simp only [map_neg, show p - 1 + 1 = p by omega] at hlin
  linear_combination -hlin

end A380681.CoefficientStep
