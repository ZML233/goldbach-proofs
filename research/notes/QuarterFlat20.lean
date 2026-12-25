import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace QuarterFifth.Flat20
open Finset

/-- A threshold H+u=c crossed in a row where a-w ≤ u ≤ a. -/
theorem strip {H u v c a w : ℝ}
    (hu : a-w ≤ u) (hv : v ≤ a) (hlo : H+u ≤ c) (hhi : c ≤ H+v) :
    c ≤ H+a ∧ H+a ≤ c+w := by constructor <;> linarith

/-- Outside the exceptional rows the signed sum saturates the row triangle bound. -/
theorem flat (I : Finset ℕ) (f : ℕ → ℝ) (k : ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, |k * f i|) = |∑ i ∈ I, k * f i| := by
  rw [← mul_sum, abs_mul, abs_of_nonneg (sum_nonneg hf), mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [abs_mul, abs_of_nonneg (hf i hi)]

theorem loss (I B : Finset ℕ) (a z cost : ℕ → ℝ)
    (hB : B ⊆ I) (hflat : ∀ b ∈ I, b ∉ B → a b = |z b|)
    (hcost : ∀ b ∈ B, a b ≤ cost b) :
    (∑ b ∈ I, a b) - (∑ b ∈ I, |z b|) ≤ ∑ b ∈ B, cost b := by
  rw [← sum_sub_distrib]
  have he : ∑ b ∈ B, (a b - |z b|) = ∑ b ∈ I, (a b - |z b|) :=
    sum_subset hB (fun b hb hn => sub_eq_zero.mpr (hflat b hb hn))
  rw [← he]
  exact sum_le_sum fun b hb => (sub_le_self _ (abs_nonneg _)).trans (hcost b hb)

theorem net {A P R G e : ℝ} (h : A = G+P-R+e)
    (hg : 0.0449 ≤ G) (ha : A ≤ 0.00736699) (he : -0.00001 ≤ e) :
    0.03752301 ≤ R-P := by linarith

#print axioms strip
#print axioms flat
#print axioms loss
#print axioms net
end QuarterFifth.Flat20
