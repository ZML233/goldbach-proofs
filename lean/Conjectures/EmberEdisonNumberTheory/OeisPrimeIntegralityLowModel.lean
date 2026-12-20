import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLowCoefficients
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBinomialModel

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#4-p-composite--f--zx
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLowModel : (∀ (p : ℕ) (F : PowerSeries ℚ), 2 ≤ p →
  (∀ n : ℕ, A380681.Bilateral.diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0) →
  ∀ j : ℕ, j + 1 < p →
    PowerSeries.coeff j F = PowerSeries.coeff (j + 1)
      (PowerSeries.rescale (-(p : ℚ)) (PowerSeries.binomialSeries ℚ (-(p : ℚ)⁻¹)))) := by
  intro p F hp hF
  let H := PowerSeries.rescale (-(p : ℚ)) (PowerSeries.binomialSeries ℚ (-(p : ℚ)⁻¹))
  let G : PowerSeries ℚ := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) H
  obtain ⟨hconst, hcancel⟩ := Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBinomialModel p (by omega)
  change PowerSeries.constantCoeff H = 1 at hconst
  change H ^ p * (1 - PowerSeries.C (p : ℚ) * PowerSeries.X) = 1 at hcancel
  have hshift : (A380681.Bilateral.shiftedUnit G 0 : PowerSeries ℚ) = H := by
    rw [A380681.Bilateral.shiftedUnit_val, zero_add, pow_one]
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst]
    | succ n =>
      rw [map_add, show PowerSeries.X * G = PowerSeries.X ^ 1 * G by rw [pow_one],
        PowerSeries.coeff_X_pow_mul]
      simp [G, PowerSeries.coeff_one]
  let u := A380681.Bilateral.shiftedUnit G 0
  have hU : (u : PowerSeries ℚ) = H := hshift
  have hinv : (↑(u⁻¹ ^ p) : PowerSeries ℚ) = 1 - PowerSeries.C (p : ℚ) * PowerSeries.X := by
    have hmul : (↑(u ^ p) : PowerSeries ℚ) *
        (1 - PowerSeries.C (p : ℚ) * PowerSeries.X) = 1 := by
      simpa only [Units.val_pow_eq_pow_val, hU] using hcancel
    calc
      (↑(u⁻¹ ^ p) : PowerSeries ℚ) =
          (↑(u⁻¹ ^ p) : PowerSeries ℚ) * 1 := (mul_one _).symm
      _ = (↑(u⁻¹ ^ p) : PowerSeries ℚ) * ((↑(u ^ p) : PowerSeries ℚ) *
          (1 - PowerSeries.C (p : ℚ) * PowerSeries.X)) :=
        congrArg ((↑(u⁻¹ ^ p) : PowerSeries ℚ) * ·) hmul.symm
      _ = _ := by
        rw [← mul_assoc, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow]
        simp
  have hG (n : ℕ) (hn : n + 1 < p) :
      A380681.Bilateral.diagonalCoeff p n G = if n = 0 then (p : ℚ) else 0 := by
    rw [Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityLowCoefficients p n G hn]
    change -PowerSeries.coeff (n + 1) (↑(u⁻¹ ^ p) : PowerSeries ℚ) = _
    rw [hinv, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_X]
    cases n <;> simp
  have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hagree (j : ℕ) : j + 1 < p → PowerSeries.coeff j F = PowerSeries.coeff j G := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have h := A380681.Bilateral.diagonalCoeff_sub F G p j hp
        (fun i hi => ih i hi (by omega))
      rw [hF, hG j hj, sub_self] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hpn)
  intro j hj
  simpa only [G, H, PowerSeries.coeff_mk] using hagree j hj
