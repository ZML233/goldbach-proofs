import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomJetBillMono : (by classical exact ∀ {ι : Type*} [Fintype ι] {b : ι → ℝ}, (∀ i, 0 ≤ b i) → ∀ {y z : ι → ℝ}, (∀ i, y i ≤ z i) → ∑ i, b i * y i ≤ ∑ i, b i * z i) := by
  intro ι _ b hb y z hyz
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hyz i) (hb i)
