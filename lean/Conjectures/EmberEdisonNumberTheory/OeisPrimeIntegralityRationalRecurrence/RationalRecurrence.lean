import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients

/-
SPDX-License-Identifier: Apache-2.0
Construct the rational formal series from the triangular recurrence.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

namespace A380681.Bilateral

open PowerSeries

noncomputable def rationalCoefficients (p : ℕ) (n : ℕ) : ℚ :=
  Nat.strongRecOn n fun k earlier =>
    let lowerTerms : PowerSeries ℚ := mk (fun i => if hi : i < k then earlier i hi else 0)
    ((if k = 0 then (p : ℚ) else 0) - diagonalCoeff p k lowerTerms) / (p : ℚ)

noncomputable def rationalPrefix (p n : ℕ) : PowerSeries ℚ :=
  mk fun i => if i < n then rationalCoefficients p i else 0

theorem rationalCoefficients_step (p n : ℕ) :
    rationalCoefficients p n =
      ((if n = 0 then (p : ℚ) else 0) - diagonalCoeff p n (rationalPrefix p n)) / (p : ℚ) := by
  conv_lhs =>
    unfold rationalCoefficients Nat.strongRecOn
    rw [WellFounded.fix_eq]
  rfl

theorem rationalSeries_existsUnique : (∀ p : ℕ, 2 ≤ p → ∃! F : PowerSeries ℚ,
  ∀ n : ℕ, A380681.Bilateral.diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0) := by
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  let F : PowerSeries ℚ := mk (rationalCoefficients p)
  have hf : ∀ n : ℕ, diagonalCoeff p n F = if n = 0 then (p : ℚ) else 0 := by
    intro n
    have hagree : ∀ i < n, coeff i F = coeff i (rationalPrefix p n) := by
      intro i hi
      simp [F, rationalPrefix, hi]
    have h := diagonalCoeff_sub F (rationalPrefix p n) p n hp hagree
    simp only [F, coeff_mk, rationalPrefix, lt_irrefl, if_false, sub_zero] at h
    have hstep := (eq_div_iff hp0).mp (rationalCoefficients_step p n)
    unfold rationalPrefix at hstep
    linear_combination h + hstep
  refine ⟨F, hf, ?_⟩
  intro G hG
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := diagonalCoeff_sub G F p n hp ih
    rw [hG n, hf n, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hp0)

end A380681.Bilateral
