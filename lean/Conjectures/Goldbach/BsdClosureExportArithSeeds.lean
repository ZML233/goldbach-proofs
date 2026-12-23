import Mathlib

theorem Conjectures.Goldbach.BsdClosureExportArithSeeds : (by classical exact ∀ (n : ℕ), 0 < n → (8 * (n : ℝ)^4) ^ Nat.clog 2 n ≤ Real.exp (20 * (1 + Real.log n)^2)) := by
  intro n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := Real.log_nonneg h1
  have hc : (Nat.clog 2 n : ℝ) ≤ 2 * (1 + Real.log n) := by
    cases eq : Nat.clog 2 n with
    | zero => simp only [Nat.cast_zero]; linarith
    | succ k =>
      have hp := (Nat.lt_clog_iff_pow_lt (b:=2) (x:=n) (y:=k) (by decide)).mp
        (by rw [eq]; omega)
      have hv : (2 : ℝ)^k < n := by exact_mod_cast hp
      have hl := Real.log_lt_log (by positivity) hv
      rw [Real.log_pow] at hl
      push_cast
      nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity)
        (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have hu : Real.log 8 + (4:ℕ) * Real.log n ≤ 10 * (1 + Real.log n) := by
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 n)),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ 10*(1 + Real.log n) by positivity)]
