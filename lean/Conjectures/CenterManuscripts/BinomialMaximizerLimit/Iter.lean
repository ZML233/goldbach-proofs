import Mathlib

namespace BinMax
open Real

theorem nat_log_nonneg (a:ℕ) : 0 ≤ log (a:ℝ) := by
  cases a with
  | zero => simp
  | succ a => apply log_nonneg; exact_mod_cast (Nat.le_add_left 1 a)

theorem nat_log_mono : Monotone (fun a:ℕ => log (a:ℝ)) := by
  intro a b h
  rcases eq_or_ne a 0 with rfl|ha
  · simpa using nat_log_nonneg b
  · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast h)

theorem step_est (a k n:ℕ) (hkn : k ≤ n) :
    |log (a.choose k : ℝ) - (k:ℝ)*log (a:ℝ)| ≤ 2*(k:ℝ)*log ((n:ℝ)+1) := by
  have logk : log (k:ℝ) ≤ log ((n:ℝ)+1) := by
    simpa using nat_log_mono (show k ≤ n+1 by omega)
  have logn : 0 ≤ log ((n:ℝ)+1) := by simpa using nat_log_nonneg (n+1)
  rcases eq_or_ne k 0 with rfl|hk
  · simp
  have kp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have bound : log (a.choose k : ℝ) ≤ (k:ℝ)*log (a:ℝ) := by
    simpa only [Nat.cast_pow, Real.log_pow] using nat_log_mono (Nat.choose_le_pow a k)
  rw [abs_of_nonpos (sub_nonpos.mpr bound)]
  by_cases h : a < k
  · have al : log (a:ℝ) ≤ log (k:ℝ) := nat_log_mono h.le
    rw [Nat.choose_eq_zero_of_lt h]; simp only [Nat.cast_zero, log_zero]
    linarith [mul_le_mul_of_nonneg_left (al.trans logk) kp.le, mul_nonneg kp.le logn]
  have hak : k ≤ a := Nat.le_of_not_gt h
  have hr : 0 < a+1-k := by omega
  have hc := Nat.choose_pos hak
  have hprod : a ≤ k*(a+1-k) := by
    have ks : 1 ≤ k := by omega
    have e : a+1-k = a-k+1 := by omega
    rw [e,Nat.mul_add,Nat.mul_one]
    have := Nat.mul_le_mul_right (a-k) ks
    omega
  have ha := nat_log_mono hprod
  simp only [Nat.cast_mul, log_mul kp.ne' (show ((a+1-k:ℕ):ℝ) ≠ 0 by exact_mod_cast hr.ne')] at ha
  have hf := nat_log_mono (Nat.factorial_le_pow k)
  simp only [Nat.cast_pow, log_pow] at hf
  have hp : (a+1-k)^k ≤ a.choose k * k.factorial := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial a k
  have lhs := nat_log_mono hp
  simp only [Nat.cast_pow, Nat.cast_mul, log_pow, log_mul (show (a.choose k:ℝ) ≠ 0 by exact_mod_cast hc.ne') (show (k.factorial:ℝ) ≠ 0 by exact_mod_cast k.factorial_pos.ne')] at lhs
  nlinarith [mul_le_mul_of_nonneg_left ha kp.le, mul_le_mul_of_nonneg_left logk kp.le]

end BinMax
