import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.AsmOmegaRankinTails : (by
  classical
  exact (
∀ (S : Finset Nat) (n : Nat) (a L : Real),
  1 < a → a < 2 →
  ((if a * L < (n.primeFactors.card : Real) then (1 : Real) else 0) ≤
    Real.rpow a ((n.primeFactors.card : Real) - a * L)) ∧
  (((S.filter (fun m => a * L < (m.primeFactors.card : Real))).card : Real) ≤
    Real.rpow a (-a * L) * Finset.sum S (fun m => a ^ m.primeFactors.card)) ∧
  ((if (n.primeFactors.card : Real) ≤ a * L then (1 : Real) else 0) ≤
    Real.rpow (a / 2) ((n.primeFactors.card : Real) - a * L))
)) := by
  intro S n a L ha1 ha2
  have ha0 : 0 < a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : a * L < (n.primeFactors.card : Real)
    · rw [if_pos h]
      exact Real.one_le_rpow (le_of_lt ha1) (by linarith)
    · rw [if_neg h]
      exact Real.rpow_nonneg (le_of_lt ha0) _
  · rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases h : a * L < (m.primeFactors.card : Real)
    · rw [if_pos h, Nat.cast_one]
      change 1 ≤ a ^ (-a * L) * a ^ m.primeFactors.card
      rw [← Real.rpow_natCast a m.primeFactors.card, ← Real.rpow_add ha0]
      exact Real.one_le_rpow (le_of_lt ha1) (by linarith)
    · rw [if_neg h, Nat.cast_zero]
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt ha0) _) (pow_nonneg (le_of_lt ha0) _)
  · by_cases h : (n.primeFactors.card : Real) ≤ a * L
    · rw [if_pos h]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
    · rw [if_neg h]
      exact Real.rpow_nonneg (by linarith) _
