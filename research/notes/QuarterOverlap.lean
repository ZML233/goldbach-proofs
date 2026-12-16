import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace QuarterFifth.Recovery
open Finset

/-- An even crossing with at least three parent factors requires s^3 <= X. -/
theorem parent_cube {s X a b c m : ℕ} (ha : s ≤ a) (hb : s ≤ b)
    (hc : s ≤ c) (hm : 0 < m) (hp : a*b*c*m ≤ X) : s^3 ≤ X := by
  rw [pow_succ, pow_two]
  exact (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans
    ((Nat.le_mul_of_pos_right _ hm).trans hp)

/-- A pair supporting a triple crossing cannot be inside an even parent. -/
theorem incompatible_parent {s X a b c : ℕ} (hc : s ≤ c)
    (ht : X < a*b*s) (he : a*b*c ≤ X) : False :=
  (not_le.mpr ht) ((Nat.mul_le_mul_left _ hc).trans he)

/-- A union supported on five distinct primes cannot account for a large
central n if it contains a parent triple of product at most X. -/
theorem residual_large {a b c s t z m n X : ℕ}
    (hp : a*b*c ≤ X) (hs : s ≤ z) (ht : t ≤ z)
    (hn : n = a*b*c*(s*t)*m) : n ≤ X*(z*z)*m := by
  rw [hn]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hp (Nat.mul_le_mul hs ht))

/-- Exact cancellation per support point; its magnitude is counted once. -/
theorem overlap_exact (T : Finset ℕ) (A B w : ℕ → ℝ) :
    (∑ n ∈ T, w n * max (A n - B n) 0) +
      (∑ n ∈ T, w n * min (A n) (B n)) = ∑ n ∈ T, w n * A n := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [← mul_add]
  rcases le_total (A n) (B n) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left h,zero_add]
  · rw [max_eq_left (sub_nonneg.mpr h),min_eq_right h,sub_add_cancel]

end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.parent_cube
#print axioms QuarterFifth.Recovery.incompatible_parent
#print axioms QuarterFifth.Recovery.residual_large
#print axioms QuarterFifth.Recovery.overlap_exact
