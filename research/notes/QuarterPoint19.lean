import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuarterFifth.Point19
open Finset

/-- Convert signed divisor expansion to a single sum of AP errors. -/
theorem transfer (Q D : Finset ℕ) (w : ℕ → ℕ → ℝ) (r b : ℕ → ℝ)
    (h : ∀ d ∈ D, ∑ q ∈ Q, |w q d| ≤ b d) :
    |∑ q ∈ Q, ∑ d ∈ D, w q d * r d| ≤ ∑ d ∈ D, b d * |r d| := by
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  apply (abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (h d hd) (abs_nonneg _)

/-- A boundary point has many possible divisors, but its weight is nonnegative. -/
theorem sandwich {lo actual hi L A H e : ℝ}
    (h₁ : lo ≤ actual) (h₂ : actual ≤ hi)
    (h₃ : L ≤ A) (h₄ : A ≤ H)
    (hl : |lo-L| ≤ e) (hh : |hi-H| ≤ e) :
    |actual-A| ≤ e+(H-L) := by
  rw [abs_le] at *
  constructor <;> linarith

theorem exponents :
    (2*(0.26:ℝ) < 0.73) ∧
    1+2*(0.26:ℝ)-0.73 = 0.79 ∧
    2+(0.26:ℝ)-2*0.73 = 0.80 ∧
    (0.26:ℝ)+0.73-1 = -0.01 ∧
    (0.74:ℝ)+0.005 < 3/4 := by norm_num

#print axioms transfer
#print axioms sandwich
#print axioms exponents
end QuarterFifth.Point19
