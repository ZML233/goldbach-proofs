import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace RecipDiff

theorem energy {X : Type} (S : Finset X) (R : X → X → Prop) [DecidableRel R]
    (hs : ∀ x y, R x y ↔ R y x) (D : ℕ) (w : X → ℂ)
    (h : ∀ x ∈ S, (S.filter (R x)).card ≤ 2*D) :
    (∑ x ∈ S, ∑ y ∈ S.filter (R x), ‖w x‖ * ‖w y‖) ≤
      2 * (D:ℝ) * ∑ x ∈ S, ‖w x‖^2 := by
  have flip : (∑ x ∈ S, ∑ y ∈ S.filter (R x), ‖w y‖^2) =
      ∑ x ∈ S, ∑ _y ∈ S.filter (R x), ‖w x‖^2 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [hs y x]
  have aux : (∑ x ∈ S, ∑ _y ∈ S.filter (R x), ‖w x‖^2) ≤
      2 * (D:ℝ) * ∑ x ∈ S, ‖w x‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h x hx) (sq_nonneg _)
  have h2 : 2 * (∑ x ∈ S, ∑ y ∈ S.filter (R x), ‖w x‖ * ‖w y‖) ≤
      (∑ x ∈ S, ∑ _y ∈ S.filter (R x), ‖w x‖^2) +
      (∑ x ∈ S, ∑ y ∈ S.filter (R x), ‖w y‖^2) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    linarith [sq_nonneg (‖w x‖ - ‖w y‖)]
  rw [flip] at h2
  linarith

end RecipDiff
