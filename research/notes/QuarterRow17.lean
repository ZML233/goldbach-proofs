import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace QuarterFifth.Row17
open Finset
noncomputable section

theorem rowBound {A M K S h : ℝ} (hh : 0 < h)
    (ha : |A| ≤ K*S*h) (hm : |M| ≤ K*S*h) :
    (A-M)^2 / h ≤ (2*K*S)^2*h := by
  have h1 : |A-M| ≤ 2*K*S*h := by
    linarith [abs_sub A M]
  rw [div_le_iff₀ hh]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hs
  linarith only [hs]

theorem offDiagonal (B : Finset ℕ) (A M h d : ℕ → ℝ) (K S : ℝ)
    (hh : ∀ b ∈ B, 0 < h b)
    (ha : ∀ b ∈ B, |A b| ≤ K*S*h b)
    (hm : ∀ b ∈ B, |M b| ≤ K*S*h b)
    (hd : ∀ b ∈ B, 0 ≤ d b) :
    (∑ b ∈ B, ((A b-M b)^2-d b)/h b) ≤ (2*K*S)^2 * ∑ b ∈ B, h b := by
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  exact (div_le_div_of_nonneg_right (sub_le_self _ (hd b hb)) (hh b hb).le).trans
    (rowBound (hh b hb) (ha b hb) (hm b hb))

theorem dispersion (B : Finset ℕ) (r h : ℕ → ℝ) (c : ℝ)
    (hh : ∀ b ∈ B, 0 < h b) :
    (∑ b ∈ B, (r b-c*h b)^2/h b) =
      (∑ b ∈ B, (r b)^2/h b) - 2*c*(∑ b ∈ B, r b) +
        c^2*(∑ b ∈ B, h b) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  have hn := (hh b hb).ne'
  rw [div_eq_iff hn]
  rw [add_mul, sub_mul, div_mul_cancel₀ _ hn]
  ring

#print axioms rowBound
#print axioms offDiagonal
#print axioms dispersion
end
end QuarterFifth.Row17

