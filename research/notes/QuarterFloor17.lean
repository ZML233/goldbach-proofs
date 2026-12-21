import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuarterFifth.Floor17
open Finset

-- X = gap + x - y, where x,y are actual three/four masses divided by b1.
theorem zeroTest (feasible : ℝ → ℝ → Prop) (hz : feasible 0 0)
    {gap budget : ℝ} (hg : budget < gap) :
    ¬ (∀ x y, feasible x y → gap + x - y ≤ budget) := by
  intro h
  linarith [h 0 0 hz]

theorem required {gap x y τ : ℝ} :
    gap + x - y ≤ τ ↔ gap - τ ≤ y - x := by
  constructor <;> intro h <;> linarith

theorem margins {gap x y : ℝ} (hl : 0.0449047 ≤ gap) (hu : gap ≤ 0.04634) :
    (gap + x - y ≤ 0.00736699 → 0.03753771 ≤ y-x) ∧
    (0.03897301 ≤ y-x → gap + x - y ≤ 0.00736699) ∧
    (gap + x - y ≤ 0.01203679 → 0.03286791 ≤ y-x) ∧
    (0.03430321 ≤ y-x → gap + x - y ≤ 0.01203679) := by
  constructor
  · intro h; linarith
  constructor
  · intro h; linarith
  constructor <;> intro h <;> linarith

-- Sharp worst case using separate caps and a combined lower bound.
theorem sharp {U V L g τ : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hf : L ≤ U+V) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ U → 0 ≤ y → y ≤ V → L ≤ x+y → g+x-y ≤ τ) ↔
      g+U-max 0 (L-U) ≤ τ := by
  constructor
  · intro h
    exact h U _ hu le_rfl (le_max_left _ _) (max_le hv (by linarith))
      (by linarith [le_max_right (0:ℝ) (L-U)])
  · intro h x y _ hx hy _ hs
    have hle : max 0 (L-U) ≤ y := max_le hy (by linarith)
    linarith

-- Even if the three-layer cap is ideal, the total lower bound is essential.
theorem totalGate {U g τ : ℝ} (ht : τ < g+U) (L : ℝ) :
    g+U-max 0 (L-U) ≤ τ ↔ g+2*U-τ ≤ L := by
  rcases le_total 0 (L-U) with h|h
  · rw [max_eq_right h]; constructor <;> intro hh <;> linarith
  · rw [max_eq_left h]; constructor <;> intro hh <;> linarith

theorem weightedZero (B : Finset ℕ) (h m : ℕ → ℝ)
    (hp : ∀ b ∈ B, 0 < h b) (ht : 0 < ∑ b ∈ B, h b)
    {τ : ℝ} (hτ : 0 < τ) (hgap : τ < -(∑ b ∈ B, m b)) :
    τ^2 < (∑ b ∈ B, h b) * ∑ b ∈ B, (0-m b)^2 / h b := by
  let H := ∑ b ∈ B, h b
  have aux (b : ℕ) (hb : b ∈ B) :
      -(2*H*τ)*m b - τ^2*h b ≤ H^2*((0-m b)^2/h b) := by
    have ph := hp b hb
    rw [← mul_div_assoc, le_div_iff₀ ph]
    nlinarith only [sq_nonneg (H*m b+τ*h b)]
  have s := sum_le_sum aux
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at s
  have hH : 0 < H := ht
  apply lt_of_mul_lt_mul_left _ hH.le
  change -(2*H*τ)*_ - τ^2*H ≤ _ at s
  change H*τ^2 < H*(H*_)
  linarith only [s,mul_pos (mul_pos hH hτ) (sub_pos.mpr hgap)]

theorem jointGate {u v x y : ℝ} (hu : u ≤ 0.03076) (hv : v ≤ 0.07703)
    (hx : x ≤ 1.05*u) (hl : 0.961*(u+v) ≤ x+y) :
    v-u+x-y < 0.00736699 := by linarith

#print axioms jointGate
#print axioms zeroTest
#print axioms required
#print axioms margins
#print axioms sharp
#print axioms totalGate
#print axioms weightedZero
end QuarterFifth.Floor17

