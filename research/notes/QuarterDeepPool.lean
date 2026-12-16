import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace QuarterFifth.Recovery
open Finset

/-- Subtract the overlap before applying an upper sieve. -/
theorem deep_positive_pool (T : Finset ℕ) (O E w : ℕ → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) :
    (∑ i ∈ T, w i * (O i - E i)) ≤
    ∑ i ∈ T, w i * max (O i - E i) 0 := by
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i hi)

theorem deep_overlap_identity (T : Finset ℕ) (O E : ℕ → ℝ) :
    (∑ i ∈ T, max (O i - E i) 0) =
    (∑ i ∈ T, O i) - ∑ i ∈ T, min (O i) (E i) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total (O i) (E i) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

theorem deep_cost {K W overlap actual oddModel evenModel err : ℝ}
    (hp : actual ≤ K * (W - overlap) + err)
    (ho : K * W ≤ 4.072 * oddModel) :
    actual - oddModel + evenModel ≤
      3.072 * oddModel + evenModel - K * overlap + err := by
  rw [mul_sub] at hp
  linarith

theorem deep_budget {high joint rest B : ℝ}
    (hh : high ≤ 0.00674 * B) (hj : joint ≤ 0.020725 * B)
    (hr : rest ≤ 0.02222498 * B) :
    high + joint + rest ≤ 0.04968998 * B := by
  linarith
end QuarterFifth.Recovery
