import Mathlib

theorem Conjectures.CenterManuscripts.HeightIntegerBox : (by
  classical
  exact ∀ (A B M : ℕ) (u : ℝ), u ≤ Real.exp ((A : ℝ) + B) * (M : ℝ)^A → u ≤ (3 : ℝ)^(A+B) * (M : ℝ)^A) := by
  intro A B M u hu
  have hexp : Real.exp ((A : ℝ) + B) = (Real.exp 1) ^ (A + B) := by
    rw [← Nat.cast_add, ← mul_one ((A + B : ℕ) : ℝ), Real.exp_nat_mul]
  have he3 : Real.exp 1 ≤ 3 := by
    linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp 1) ^ (A + B) ≤ (3 : ℝ) ^ (A + B) :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 (A + B)
  have hM : (0 : ℝ) ≤ (M : ℝ) ^ A := by positivity
  calc
    u ≤ Real.exp ((A : ℝ) + B) * (M : ℝ) ^ A := hu
    _ = (Real.exp 1) ^ (A + B) * (M : ℝ) ^ A := by rw [hexp]
    _ ≤ (3 : ℝ) ^ (A + B) * (M : ℝ) ^ A := mul_le_mul_of_nonneg_right hpow hM
