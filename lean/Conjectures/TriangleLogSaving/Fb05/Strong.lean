import Conjectures.TriangleLogSaving.Fb05.Hyperbola
import Conjectures.TriangleLogSaving.Fb05.SmallDiv
import Conjectures.TriangleLogSaving.Fb05.BigDiv
import Conjectures.TriangleLogSaving.Fb05.PrimeKernel
import Conjectures.TriangleLogSaving.Fb05.LogRemove

noncomputable section
namespace Band
open Filter Finset Real

theorem L_crude (m : ℕ) : |L m| ≤ m := by
  unfold L acc
  apply (abs_sum_le_sum_abs _ _).trans
  simp [lam_abs]

private theorem sqlog_top :
    Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem part_aux (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      |part2 n| + n.sqrt ≤ 2 * (n:ℝ) / (√(log n))^k := by
  have hs := (isLittleO_log_rpow_rpow_atTop (k:ℝ)
    (show (0:ℝ) < 1/2 by norm_num)).def (show (0:ℝ) < 1 by norm_num)
  filter_upwards [bound_part2 kernel_strong k, sqlog_top.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually hs] with n hp h1 h
  change 1 ≤ √(log n) at h1
  have hn := log_natCast_nonneg n
  have hl : √(log n) ≤ log n := by nlinarith [sq_sqrt hn]
  have ht : (√(log n))^k ≤ log n ^ k := pow_le_pow_left₀ (by positivity) hl _
  have hpos : 0 < (√(log n))^k := pow_pos (lt_of_lt_of_le zero_lt_one h1) _
  have hu : log n ^ k ≤ √(n:ℝ) := by
    rw [rpow_natCast, ← sqrt_eq_rpow, one_mul, norm_of_nonneg (sqrt_nonneg _)] at h
    exact (le_norm_self _).trans h
  have hx : (n.sqrt:ℝ) ≤ √(n:ℝ) := by
    exact (le_sqrt (by positivity) (by positivity)).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
  have hsq : (n.sqrt:ℝ) ≤ (n:ℝ)/(√(log n))^k :=
    (le_div_iff₀ hpos).mpr ((mul_le_mul hx (ht.trans hu) hpos.le
      (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity)))
  have haz : |part2 n| ≤ (n:ℝ)/(√(log n))^k :=
    hp.trans (div_le_div_of_nonneg_left (by positivity) hpos ht)
  exact (add_le_add haz hsq).trans_eq (by ring)

private theorem next_reg {k : ℕ} (hk : Reg L k) : Reg L (k+1) := by
  apply remove_log
  obtain ⟨C,hC,h⟩ := bound_part1 k hk
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [h, part_aux k, sqlog_top.eventually (eventually_ge_atTop 1)] with n hp ht hs
  change 1 ≤ √(log n) at hs
  have hh : |W n| ≤ |part1 n| + (|part2 n| + n.sqrt) := by
    rw [show W n = part1 n + part2 n - n.sqrt by linarith only [hyperbola n]]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.sqrt), ← add_assoc]
    exact add_le_add (abs_add_le _ _) le_rfl
  refine (hh.trans (add_le_add hp ht)).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]

private theorem all_reg (k : ℕ) : Reg L k := by
  induction k with
  | zero => exact ⟨1,by norm_num, Eventually.of_forall fun n => by simpa using L_crude n⟩
  | succ k ih => exact next_reg ih

theorem strong_L : Strong L := by
  intro k
  obtain ⟨C,hC,h⟩ := all_reg (2*k+1)
  filter_upwards [h,sqlog_top.eventually (eventually_ge_atTop C)] with n hb hn
  change C ≤ √(log n) at hn
  have hp : 0 < √(log n) := hC.trans_le hn
  rw [pow_succ, pow_mul, sq_sqrt (log_natCast_nonneg _)] at hb
  refine hb.trans ?_
  have hl : 0 < log n := Real.sqrt_pos.mp hp
  field_simp
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

end Band
end
