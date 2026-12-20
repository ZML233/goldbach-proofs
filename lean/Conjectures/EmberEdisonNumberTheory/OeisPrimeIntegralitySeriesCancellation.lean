import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralitySeriesCancellation.SeriesCancellation

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#1-the-key-identity
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralitySeriesCancellation : (let posTerm := fun j k n : ℕ =>
    if j ≤ n ∧ n * (n - j + 1) = k then
      (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ)
    else 0
  let negTerm := fun j k m : ℕ =>
    if 1 ≤ m ∧ m * (m + j - 1) = k then
      (-1 : ℤ) ^ m * ((m + j - 1).choose j : ℤ)
    else 0
  (∀ j k : ℕ,
    (Finset.range (k + 1)).sum (posTerm j k) +
      (Finset.Icc 1 (k + 1)).sum (negTerm j k) = 0) ∧
    (∀ j k n : ℕ, n ∉ Finset.range (k + 1) → posTerm j k n = 0) ∧
    (∀ j k m : ℕ, m ∉ Finset.Icc 1 (k + 1) → negTerm j k m = 0)) := by
  exact ⟨A380681.SeriesCancellation.coefficients_add_eq_zero,
    fun _ _ _ h => A380681.SeriesCancellation.nonnegativeTerm_eq_zero_of_notMem h,
    fun _ _ _ h => A380681.SeriesCancellation.negativeTerm_eq_zero_of_notMem h⟩
