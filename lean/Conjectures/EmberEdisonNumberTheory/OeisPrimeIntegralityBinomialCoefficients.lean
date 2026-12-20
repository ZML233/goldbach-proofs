import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#4-p-composite--f--zx
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBinomialCoefficients : (∀ (p n : ℕ), 0 < p →
  (n.factorial : ℚ) * PowerSeries.coeff n
      (PowerSeries.rescale (-(p : ℚ)) (PowerSeries.binomialSeries ℚ (-(p : ℚ)⁻¹))) =
    (Finset.range n).prod (fun i => (1 : ℚ) + (i : ℚ) * p)) := by
  intro p n hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  let a : ℚ := -(p : ℚ)⁻¹
  have hpoch (j : ℕ) : (descPochhammer ℤ j).smeval a =
      (Finset.range j).prod (fun i => a - (i : ℚ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
      simp [Polynomial.smeval_natCast, nsmul_eq_mul]
  change _ * PowerSeries.coeff n (PowerSeries.rescale (-(p : ℚ))
    (PowerSeries.binomialSeries ℚ a)) = _
  have hscale : (-(p : ℚ)) ^ n = (Finset.range n).prod (fun _ => -(p : ℚ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    mul_left_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    hpoch, hscale, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  dsimp [a]
  field_simp
  <;> ring
