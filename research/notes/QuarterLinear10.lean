import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace QuarterFifth.Recovery
open Finset

/-- The same width controls both signs after adding the remainder. -/
theorem linear10_width {a m lo hi err : ℝ} (hm : 0 ≤ m)
    (hl : lo ≤ 1) (hu : 1 ≤ hi)
    (h1 : lo*m - err ≤ a) (h2 : a ≤ hi*m + err) :
    |a - m| ≤ (hi-lo)*m + err := by
  rw [sub_mul]
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right hu hm]
  · linarith [mul_le_mul_of_nonneg_right hl hm]

/-- A left endpoint sum controls one step of the Dickman grid. -/
theorem linear10_grid (T : Finset ℕ) (a b : ℕ → ℝ) (x y i : ℝ)
    (hi : 0 < i) (ha : i*x ≤ ∑ j ∈ T, a j)
    (hb : ∀ j ∈ T, a j ≤ b j) (hy : (∑ j ∈ T, b j) ≤ i*y) :
    x ≤ y := by
  exact le_of_mul_le_mul_left (ha.trans ((sum_le_sum hb).trans hy)) hi

theorem linear10_signed (T : Finset ℕ) (odd : ℕ → Prop) [DecidablePred odd]
    (z bound : ℕ → ℝ) (hz : ∀ i ∈ T, |z i| ≤ bound i) :
    (∑ i ∈ T, if odd i then z i else -z i) ≤ ∑ i ∈ T, bound i := by
  apply sum_le_sum
  intro i hi
  split
  · exact (le_abs_self _).trans (hz i hi)
  · exact (neg_le_abs _).trans (hz i hi)

theorem linear10_budget {B deep triple high joint rest : ℝ}
    (hd : deep ≤ 0.0000002*B) (ht : triple ≤ 0.00865*B)
    (hh : high ≤ 0.015149*B) (hj : joint ≤ 0.032554*B)
    (hr : rest ≤ 0.01203679*B) :
    deep + triple + high + joint + rest ≤ 0.06838999*B := by
  linarith

theorem linear10_extended {B deep triple high joint rest : ℝ}
    (hd : deep ≤ 0.00044*B) (ht : triple ≤ 0.01288*B)
    (hh : high ≤ 0.015149*B) (hj : joint ≤ 0.032554*B)
    (hr : rest ≤ 0.00736699*B) :
    deep + triple + high + joint + rest ≤ 0.06838999*B := by
  linarith
end QuarterFifth.Recovery
