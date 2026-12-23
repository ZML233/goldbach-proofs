import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomTrialsAvLe : (by classical exact ∀ (n : ℕ) {f : ℕ → ℝ} {c : ℝ}, (∀ i ∈ Finset.Ico (4 ^ n) (2 * 4 ^ n), f i ≤ c) → ((4 : ℝ) ^ n)⁻¹ * (∑ i ∈ Finset.Ico (4 ^ n) (2 * 4 ^ n), f i) ≤ c) := by
  intro n f c h
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*4^n-4^n = 4^n by omega] at hs
  push_cast at hs
  exact (inv_mul_le_iff₀ (by positivity : 0 < (4:ℝ)^n)).mpr hs
