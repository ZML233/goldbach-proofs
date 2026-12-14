import QuarterSwap
namespace QuarterFifth.Recovery
open Finset
open scoped Classical

/-- A pointwise truncation certificate. F consists of the eligible primes
    dividing the current integer. Pair subsets at one distinguished prime. -/
theorem truncated_indicator (F : Finset ℕ) (k : ℕ) :
    |(∑ u ∈ F.powerset, if u.card < k+1 then (-1:ℝ)^u.card else 0) -
      (if F = ∅ then (1:ℝ) else 0)| ≤
      ∑ u ∈ F.powerset, if u.card = k then (1:ℝ) else 0 := by
  induction F using Finset.induction_on with
  | empty =>
    simp
  | @insert p F hp _ =>
    rw [sum_powerset_insert hp,sum_powerset_insert hp,← sum_add_distrib,← sum_add_distrib,
      ite_eq_right (insert_ne_empty p F),sub_zero]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro u hu
    rw [card_insert_of_notMem (show p ∉ u from fun h => hp (mem_powerset.mp hu h)),pow_succ]
    rcases lt_trichotomy u.card k with h|h|h
    · simp [h,show u.card < k+1 by omega]
      split_ifs <;> norm_num
    · simp [h,abs_pow]
    · simp [not_lt.mpr h.le,show ¬u.card < k+1 by omega,show u.card ≠ k by omega,
        show u.card+1 ≠ k by omega]
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.truncated_indicator
