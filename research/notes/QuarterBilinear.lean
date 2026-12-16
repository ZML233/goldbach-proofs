import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace QuarterFifth.Recovery
open Finset

/-- Keep multiplicities under the product map. -/
theorem bilinear_fibres (S T V : Finset ℕ) (w : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (h : ∀ z ∈ S ×ˢ T, z.1*z.2 ∈ V) :
    (∑ s ∈ S, ∑ v ∈ T, w s v * f (s*v)) =
    ∑ n ∈ V, (∑ z ∈ S ×ˢ T with z.1*z.2 = n, w z.1 z.2) * f n := by
  rw [← sum_product (f := fun z : ℕ × ℕ => w z.1 z.2 * f (z.1*z.2))]
  let g : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have hg : ∀ z ∈ S ×ˢ T, g z ∈ V := h
  rw [← sum_fiberwise_of_maps_to hg]
  apply sum_congr rfl
  intro n _
  rw [sum_mul]
  apply sum_congr rfl
  intro z hz
  have he : z.1*z.2 = n := (mem_filter.mp hz).2
  simp only [he]

/-- The principal-character correction in absolute value. -/
theorem principal_gap (x kept total phi : ℝ) (hp : 0 < phi)
    (hk : kept ≤ total) :
    |x - total/phi| ≤ |x - kept/phi| + (total-kept)/phi := by
  have h := abs_sub_le x (kept/phi) (total/phi)
  rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hk hp.le)),
    neg_sub, ← sub_div] at h
  exact h

theorem pooled_cost {actual model mass : ℝ}
    (ha : actual ≤ 4.072 * mass) (hm : mass ≤ model) :
    actual - model ≤ 3.072 * model := by
  linarith

theorem pooled_budget {high evenBand deep rest b : ℝ}
    (hh : high ≤ 0.0378*b) (he : evenBand ≤ 0.0068*b)
    (hd : deep ≤ 0.0017*b) (hr : rest ≤ 0.00338998*b) :
    high + evenBand + deep + rest ≤ 0.04968998*b := by
  linarith
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.bilinear_fibres
#print axioms QuarterFifth.Recovery.principal_gap
#print axioms QuarterFifth.Recovery.pooled_cost
#print axioms QuarterFifth.Recovery.pooled_budget
