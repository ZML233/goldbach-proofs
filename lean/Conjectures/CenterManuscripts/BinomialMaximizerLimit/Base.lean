import Mathlib

namespace BinMax
open Real

private theorem stirBounds (n : ℕ) (hn : n ≠ 0) :
    0 ≤ log (Stirling.stirlingSeq n) ∧ log (Stirling.stirlingSeq n) ≤ 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have low := Stirling.log_stirlingSeq_bounded_by_constant m
  have high := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  change log (Stirling.stirlingSeq (m+1)) ≤ log (Stirling.stirlingSeq 1) at high
  rw [Stirling.stirlingSeq_one, log_div (exp_pos 1).ne' (by positivity),
    log_exp, log_sqrt (by norm_num)] at high
  have hl := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  constructor
  · linarith
  · linarith [Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ))]

private theorem facBounds {k n : ℕ} (hk : k ≤ n) :
    0 ≤ log (k.factorial : ℝ) - ((k:ℝ)*log k - k) ∧
    log (k.factorial : ℝ) - ((k:ℝ)*log k-k) ≤ 2 + log (n+1) := by
  by_cases h : k = 0
  · subst k; simp; linarith [Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) n])]
  have kp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have h1 := Stirling.log_stirlingSeq_formula k
  rw [log_div kp.ne' (exp_pos 1).ne', log_exp, log_mul (by norm_num) kp.ne'] at h1
  have b := stirBounds k h
  have h2 : 0 ≤ log (k:ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have h3 : log (k:ℝ) ≤ log ((n:ℝ)+1) := log_le_log kp (by exact_mod_cast (show k ≤ n+1 by omega))
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  constructor <;> nlinarith [Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ))]

private theorem entropy_nat {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) :
    (n:ℝ)*binEntropy (k/n) = n*log n - k*log k - (n-k)*log (n-k) := by
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have e : 1 - (k:ℝ)/n = ((n:ℝ)-k)/n := by field_simp
  by_cases k0 : k=0
  · subst k; simp
  by_cases ke : k=n
  · subst k; simp [np]
  have kn : (k:ℝ) ≠ 0 := by exact_mod_cast k0
  have dn : (n:ℝ)-(k:ℝ) ≠ 0 := sub_ne_zero.mpr <| by exact_mod_cast Ne.symm ke
  rw [binEntropy, e, log_inv, log_inv, log_div kn np, log_div dn np]
  field_simp; ring

theorem base_est {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) :
    |log (n.choose k : ℝ) - n*binEntropy (k/n)| ≤ 3*(2+log ((n:ℝ)+1)) := by
  have cf := Nat.choose_mul_factorial_mul_factorial hk
  have cf' : (n.choose k : ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ) = (n.factorial:ℝ) := by exact_mod_cast cf
  have cn : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have fpos (u:ℕ) : (0:ℝ)<u.factorial := by exact_mod_cast u.factorial_pos
  have lcf := congrArg log cf'
  rw [log_mul (mul_pos cn (fpos k)).ne' (fpos _).ne', log_mul cn.ne' (fpos k).ne'] at lcf
  have h0 := facBounds (n:=n) (k:=n) le_rfl
  have h1 := facBounds hk
  have h2 := facBounds (n:=n) (k:=n-k) (Nat.sub_le ..)
  rw [Nat.cast_sub hk] at h2
  rw [entropy_nat hn hk, abs_le]; constructor <;> linarith

end BinMax
