import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#4-p-composite--f--zx
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBinomialModel : (∀ (p : ℕ), 0 < p →
  let H : PowerSeries ℚ := PowerSeries.rescale (-(p : ℚ))
    (PowerSeries.binomialSeries ℚ (-(p : ℚ)⁻¹))
  PowerSeries.constantCoeff H = 1 ∧
    H ^ p * (1 - PowerSeries.C (p : ℚ) * PowerSeries.X) = 1) := by
  intro p hp H
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  let f : ℚ → PowerSeries ℚ := PowerSeries.binomialSeries ℚ
  let a : ℚ := -(p : ℚ)⁻¹
  have hpow (n : ℕ) : f a ^ n = f (a * (n : ℚ)) := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one]
      exact (PowerSeries.binomialSeries_add _ _).symm
  have hap : a * (p : ℚ) = -1 := by simp [a, hp0]
  have hcancel : f a ^ p * (1 + PowerSeries.X) = 1 := by
    rw [hpow, hap]
    have hf : f 1 = 1 + PowerSeries.X := by simpa [f] using
      (PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1)
    rw [← hf, ← PowerSeries.binomialSeries_add]
    simp
  have hx : PowerSeries.rescale (-(p : ℚ)) PowerSeries.X =
      PowerSeries.C (-(p : ℚ)) * PowerSeries.X := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split <;> simp_all
  constructor
  · change PowerSeries.constantCoeff (PowerSeries.rescale (-(p : ℚ)) (f a)) = 1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simp [f]
  · have h := congrArg (PowerSeries.rescale (-(p : ℚ))) hcancel
    simp only [map_mul, map_add, map_pow, map_one, hx, map_neg, neg_mul, ← sub_eq_add_neg] at h
    exact h
