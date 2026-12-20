import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityCoefficientStep

/-
SPDX-License-Identifier: Apache-2.0
Define the cutoff coefficient used in the bilateral recurrence.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

namespace A380681.Bilateral

open PowerSeries
variable {R : Type*} [CommRing R]

theorem shifted_isUnit (F : PowerSeries R) (m : ℕ) :
    IsUnit (1 + X ^ (m + 1) * F) :=
  isUnit_iff_constantCoeff.mpr (by simp)

noncomputable def shiftedUnit (F : PowerSeries R) (m : ℕ) : (PowerSeries R)ˣ :=
  (shifted_isUnit F m).unit

theorem shiftedUnit_val (F : PowerSeries R) (m : ℕ) :
    (shiftedUnit F m : PowerSeries R) = 1 + X ^ (m + 1) * F :=
  (shifted_isUnit F m).unit_spec

noncomputable def diagonalCoeff (p N : ℕ) (F : PowerSeries R) : R :=
  Finset.sum (Finset.range (N + 2)) (fun n => (-1 : R) ^ n * PowerSeries.coeff (N + 1)
    (PowerSeries.X ^ (p * n) * (F + PowerSeries.X ^ n) ^ (p * n))) +
  Finset.sum (Finset.range (N + 2)) (fun j => (-1 : R) ^ (j + 2) * PowerSeries.coeff (N + 1)
    (PowerSeries.X ^ (p * (j + 2) * (j + 1)) *
      (↑(((shiftedUnit F (j + 1))⁻¹) ^ (p * (j + 2))) : PowerSeries R))) -
  PowerSeries.coeff (N + 1) (↑(((shiftedUnit F 0)⁻¹) ^ p) : PowerSeries R)

theorem diagonalCoeff_sub (F G : PowerSeries R) (p N : ℕ) (hp : 2 ≤ p)
    (h : ∀ i < N, coeff i F = coeff i G) :
    diagonalCoeff p N F - diagonalCoeff p N G = (p : R) * (coeff N F - coeff N G) := by
  exact Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityCoefficientStep F G p N (N + 2) (N + 2) hp h
    (shiftedUnit F 0) (shiftedUnit G 0) (fun j => shiftedUnit F (j + 1))
    (fun j => shiftedUnit G (j + 1))
    (by simpa only [Nat.zero_add, pow_one] using shiftedUnit_val F 0)
    (by simpa only [Nat.zero_add, pow_one] using shiftedUnit_val G 0)
    (fun j => shiftedUnit_val F (j + 1)) (fun j => shiftedUnit_val G (j + 1))

theorem diagonalCoeff_spec : (∀ (R : Type*) [CommRing R], ∃ D : ℕ → ℕ → PowerSeries R → R,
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
  intro R _
  refine ⟨diagonalCoeff, ?_, diagonalCoeff_sub⟩
  intro p N F u U hu hU
  have hUnit : shiftedUnit F 0 = u := by
    apply Units.ext
    simpa only [shiftedUnit_val, Nat.zero_add, pow_one, hu]
  have hUnits (j : ℕ) : shiftedUnit F (j + 1) = U j := by
    apply Units.ext
    rw [shiftedUnit_val, hU j]
  simpa only [diagonalCoeff, hUnit, hUnits]

theorem diagonalCoeff_map {S : Type*} [CommRing S] (f : R →+* S)
    (p N : ℕ) (F : PowerSeries R) :
    f (diagonalCoeff p N F) = diagonalCoeff p N (PowerSeries.map f F) := by
  have hunit (m : ℕ) : Units.map (PowerSeries.map f).toMonoidHom (shiftedUnit F m) =
      shiftedUnit (PowerSeries.map f F) m := by
    apply Units.ext
    change PowerSeries.map f (↑(shiftedUnit F m) : PowerSeries R) =
      (↑(shiftedUnit (PowerSeries.map f F) m) : PowerSeries S)
    simp only [shiftedUnit_val, map_add, map_mul, map_one, map_pow, PowerSeries.map_X]
  have hpow (m r : ℕ) :
      PowerSeries.map f (↑((shiftedUnit F m)⁻¹ ^ r) : PowerSeries R) =
        (↑((shiftedUnit (PowerSeries.map f F) m)⁻¹ ^ r) : PowerSeries S) := by
    change (↑(Units.map (PowerSeries.map f).toMonoidHom ((shiftedUnit F m)⁻¹ ^ r)) : PowerSeries S) = _
    rw [map_pow, map_inv, hunit]
  simp only [diagonalCoeff, map_add, map_sub, map_sum, map_mul, map_pow, map_neg, map_one,
    ← PowerSeries.coeff_map, PowerSeries.map_X, hpow]

end A380681.Bilateral
