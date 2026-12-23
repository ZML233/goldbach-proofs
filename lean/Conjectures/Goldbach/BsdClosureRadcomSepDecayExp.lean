import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSepDecayExp : (by classical exact ∀ {q : ℝ}, -1 ≤ q → (2 + q) ^ 4 * Real.exp (-4 * (1 + q)) ≤ 1) := by
  classical
  intro q hq
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
  rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (1 + q)]) _
