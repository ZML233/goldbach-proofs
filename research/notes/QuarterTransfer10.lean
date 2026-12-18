import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace QuarterFifth.Recovery
open Finset

/-- Children of a crossed parent cannot be first crossings at that cutoff. -/
theorem transfer10_disjoint {X d r : ℕ} (hd : X < d) (hr : 0 < r) :
    ¬ (d*r)/r ≤ X := by
  rw [Nat.mul_div_cancel _ hr]
  exact Nat.not_le.mpr hd

/-- Subtract the two finite Buchstab identities before estimating. -/
theorem transfer10_center (T : Finset ℕ) (a m : ℕ → ℝ)
    (ay az my mz : ℝ) (ha : ay - az = ∑ r ∈ T, a r)
    (hm : my - mz = ∑ r ∈ T, m r) :
    (az - mz) - (∑ r ∈ T, (m r - a r)) = ay - my := by
  rw [sum_sub_distrib, ← ha, ← hm]
  linarith

theorem transfer10_sum (T : Finset ℕ) (z c e : ℕ → ℝ)
    (h : ∀ i ∈ T, |z i - c i| ≤ e i) :
    |(∑ i ∈ T, z i) - ∑ i ∈ T, c i| ≤ ∑ i ∈ T, e i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

theorem transfer10_lower {B z a m : ℝ} (hb : 0 < B)
    (hm : 0.27320*B ≤ m) (hz : z ≤ 0.084956*B)
    (he : |z - (m-a)| ≤ 0.000000122*B) : 0.689*m ≤ a := by
  have h := (abs_le.mp he).1
  linarith

theorem transfer10_budget {B z a m rest : ℝ}
    (he : |z - (m-a)| ≤ 0.000000122*B)
    (hr : rest + (m-a) ≤ 0.001027868*B) :
    rest + z ≤ 0.00102799*B := by
  have h := (abs_le.mp he).2
  linarith
end QuarterFifth.Recovery
