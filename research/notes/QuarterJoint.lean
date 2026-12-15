import QuarterSix

namespace QuarterFifth.Recovery
open Finset

/-- Expand a square weight and isolate the pairwise counting errors. -/
theorem joint_square (T D : Finset ℕ) (w : ℕ → ℝ) (f M E : ℕ → ℕ → ℝ)
    (hmajor : ∀ m ∈ T, w m ≤ (∑ i ∈ D, f i m)^2)
    (hpair : ∀ i ∈ D, ∀ j ∈ D, (∑ m ∈ T, f i m * f j m) ≤ M i j + E i j) :
    T.sum w ≤ (∑ i ∈ D, ∑ j ∈ D, M i j) + ∑ i ∈ D, ∑ j ∈ D, E i j := by
  refine (sum_le_sum hmajor).trans ?_
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  simpa only [mul_comm] using hpair i hi j hj

/-- Lowering the local weight on a prime retains at least the ratio
    of the two complete local factors, even under a product cutoff. -/
theorem local_ratio {a b x y : ℝ} (hab : a ≤ b) (hxy : y ≤ x) :
    (1+a)*(x+b*y) ≤ (1+b)*(x+a*y) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)]

theorem joint_remainder (D : Finset ℕ) (a E : ℕ → ℝ)
    (he : ∀ i ∈ D, ∀ j ∈ D, E (Nat.lcm i j) ≤ a i * a j) :
    (∑ i ∈ D, ∑ j ∈ D, E (Nat.lcm i j)) ≤ (∑ i ∈ D, a i)^2 := by
  rw [sq, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  exact sum_le_sum (he i hi)

theorem joint_budget {actual model rest b : ℝ}
    (ha : actual ≤ 0.0529*b) (hm : 0.0039*b ≤ model)
    (hr : rest ≤ 0.00068998*b) :
    actual - model + rest ≤ 0.04968998*b := by
  linarith

end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.joint_square
#print axioms QuarterFifth.Recovery.local_ratio
#print axioms QuarterFifth.Recovery.joint_remainder
#print axioms QuarterFifth.Recovery.joint_budget
