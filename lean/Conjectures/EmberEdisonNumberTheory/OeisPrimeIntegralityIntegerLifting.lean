import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#3-p-prime--f--zx
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityIntegerLifting : (∀ (p : ℕ) (D : ℕ → PowerSeries ℚ → ℚ) (F : PowerSeries ℚ),
  0 < p →
  (∀ n, D n F = if n = 0 then (p : ℚ) else 0) →
  (∀ (n : ℕ) (G : PowerSeries ℚ),
    (∀ i < n, PowerSeries.coeff i F = PowerSeries.coeff i G) →
    D n F - D n G = (p : ℚ) * (PowerSeries.coeff n F - PowerSeries.coeff n G)) →
  (∀ (n : ℕ) (P : PowerSeries ℤ), PowerSeries.coeff n P = 0 →
    ∃ a : ℤ, D n (PowerSeries.map (Int.castRingHom ℚ) P) = (p : ℚ) * (a : ℚ)) →
  ∃ A : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) A = F) := by
  classical
  intro p D F hp hF hvariation hdiv
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hint (n : ℕ) : ∃ a : ℤ, (a : ℚ) = PowerSeries.coeff n F := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let P : PowerSeries ℤ := PowerSeries.mk fun i =>
        if hi : i < n then Classical.choose (ih i hi) else 0
      let G : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) P
      have hPn : PowerSeries.coeff n P = 0 := by simp [P]
      have hGn : PowerSeries.coeff n G = 0 := by simp [G, hPn]
      have hagree (i : ℕ) (hi : i < n) :
          PowerSeries.coeff i F = PowerSeries.coeff i G := by
        simpa [G, P, hi] using (Classical.choose_spec (ih i hi)).symm
      obtain ⟨a, ha⟩ := hdiv n P hPn
      have h := hvariation n G hagree
      change D n G = (p : ℚ) * (a : ℚ) at ha
      rw [hF n, ha, hGn, sub_zero] at h
      by_cases hn : n = 0
      · refine ⟨1 - a, ?_⟩
        push_cast
        apply mul_left_cancel₀ hp0
        rw [mul_sub, mul_one, ← h, if_pos hn]
      · refine ⟨-a, ?_⟩
        push_cast
        apply mul_left_cancel₀ hp0
        rw [mul_neg, ← h, if_neg hn, zero_sub]
  refine ⟨PowerSeries.mk fun n => Classical.choose (hint n), ?_⟩
  apply PowerSeries.ext
  intro n
  simpa using Classical.choose_spec (hint n)
