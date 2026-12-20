import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityFrobeniusDivisibility
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityIntegerLifting

/-
SPDX-License-Identifier: Apache-2.0
Use the verified Frobenius divisibility and recurrence to lift the prime coefficients.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#3-p-prime--f--zx
-/

namespace A380681.Bilateral

open PowerSeries Finset

theorem diagonalCoeff_dvd (p : ℕ) [Fact p.Prime] (N : ℕ) (F : PowerSeries ℤ) :
    (p : ℤ) ∣ diagonalCoeff p N F := by
  let k := N + 1
  let u := fun m : ℕ => shiftedUnit F (m - 1)
  have hu (m : ℕ) (hm : 0 < m) : (u m : PowerSeries ℤ) = 1 + X ^ m * F := by
    simp only [u, shiftedUnit_val, show m - 1 + 1 = m by omega]
  have hdvd := Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityFrobeniusDivisibility p k (N + 2) (N + 3) F u (by omega) (by omega) hu
  let summand := fun m : ℕ => (-1 : ℤ) ^ m * coeff k (X ^ (p * m * (m - 1)) *
    (↑((u m)⁻¹ ^ (p * m)) : PowerSeries ℤ))
  have hscalar (n : ℕ) (P : PowerSeries ℤ) :
      coeff k ((-1 : PowerSeries ℤ) ^ n * P) = (-1 : ℤ) ^ n * coeff k P := by
    rw [show (-1 : PowerSeries ℤ) ^ n = C ((-1 : ℤ) ^ n) by simp, coeff_C_mul]
  have hsum : (∑ m ∈ Icc 1 (N + 3), summand m) =
      (∑ j ∈ range (N + 2), summand (j + 2)) + summand 1 := by
    let shift : ℕ ↪ ℕ := ⟨(· + 2), fun _ _ h => Nat.add_right_cancel h⟩
    have hset : insert 1 ((range (N + 2)).map shift) = Icc 1 (N + 3) := by
      ext m
      rw [mem_insert, mem_map, mem_Icc]
      change (m = 1 ∨ ∃ j ∈ range (N + 2), j + 2 = m) ↔ 1 ≤ m ∧ m ≤ N + 3
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · omega
        · simp only [mem_range] at hj
          omega
      · rintro ⟨hm₁, hm₂⟩
        by_cases hm : m = 1
        · exact Or.inl hm
        · exact Or.inr ⟨m - 2, mem_range.mpr (by omega), by omega⟩
    rw [← hset, sum_insert, sum_map, add_comm]
    · rfl
    · intro h
      obtain ⟨j, _, hj⟩ := mem_map.mp h
      change j + 2 = 1 at hj
      omega
  have hpow (m : ℕ) : u m ^ (-((p : ℤ) * (m : ℤ))) = (u m)⁻¹ ^ (p * m) := by
    rw [← Nat.cast_mul, zpow_neg, zpow_natCast, inv_pow]
  simp only [map_add, map_sum, mul_assoc, hscalar, hpow] at hdvd
  simp only [← Nat.mul_assoc] at hdvd
  change _ ∣ _ + (∑ m ∈ Icc 1 (N + 3), summand m) at hdvd
  rw [hsum] at hdvd
  have hzero : summand 1 = -coeff k (↑((shiftedUnit F 0)⁻¹ ^ p) : PowerSeries ℤ) := by
    simp [summand, u]
  rw [hzero, ← add_assoc, ← sub_eq_add_neg] at hdvd
  have hshift (j : ℕ) : u (j + 2) = shiftedUnit F (j + 1) := by
    simp only [u, show j + 2 - 1 = j + 1 by omega]
  simpa only [diagonalCoeff, k, summand, hshift, show ∀ j : ℕ, j + 2 - 1 = j + 1 by omega]
    using hdvd

theorem integral_of_solution : (∀ (p : ℕ) [Fact p.Prime] (F : PowerSeries ℚ),
  (∀ n : ℕ, A380681.Bilateral.diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0) →
    ∃ A : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) A = F) := by
  intro p hp F hF
  refine Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityIntegerLifting p (diagonalCoeff p) F hp.out.pos hF ?_ ?_
  · intro n G hagree
    exact diagonalCoeff_sub F G p n hp.out.two_le hagree
  · intro n P _
    obtain ⟨a, ha⟩ := diagonalCoeff_dvd p n P
    refine ⟨a, ?_⟩
    rw [← diagonalCoeff_map, ha, map_mul]
    simp

end A380681.Bilateral
