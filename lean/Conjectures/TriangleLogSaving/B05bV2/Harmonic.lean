import Conjectures.TriangleLogSaving.B05bV2.Spectrum

/-! The diagonal contribution of the selected grid. -/

noncomputable section
namespace TLSJoin
open Finset Real

def harmonic (n : ℕ) : ℝ := ∑ k ∈ range (M n), 1/yg n k

theorem yg_pos (n k : ℕ) : 0 < yg n k := (A_pos n).trans_le (yg_low n k)

theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n :=
  sum_nonneg fun k _ => (one_div_pos.mpr (yg_pos n k)).le

private theorem harmonic_step {a : ℝ} (ha : 0 < a) :
    |1/(a+1/8) - (log (a+1) - log a)| ≤ 1/a - 1/(a+1) := by
  have hp : 0 < a+1 := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hp ha)
  have hr := one_sub_inv_le_log_of_pos (div_pos hp ha)
  rw [log_div hp.ne' ha.ne',show (a+1)/a - 1 = 1/a by field_simp; ring] at hl
  rw [log_div hp.ne' ha.ne',show 1-((a+1)/a)⁻¹ = 1/(a+1) by rw [inv_div]; field_simp; ring] at hr
  have h₁ := one_div_le_one_div_of_le ha (by linarith : a ≤ a+1/8)
  have h₂ := one_div_le_one_div_of_le (by linarith : 0 < a+1/8) (by linarith : a+1/8 ≤ a+1)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Good.K_pos {n : ℕ} (h : Good n) : 1 ≤ (K n:ℝ) := by
  have hp : (0:ℝ) < K n := by linarith [h.first,R_pos n]
  have he : 0 < K n := by exact_mod_cast hp
  exact_mod_cast he

theorem harmonic_log {n : ℕ} (h : Good n) :
    |mesh (L n)*harmonic n - (log (H n)-log (K n))| ≤ 1 := by
  let v (i : ℕ) := (K n:ℝ) + i
  have hv (i : ℕ) : 0 < v i := by unfold v; linarith [h.K_pos,Nat.cast_nonneg (α := ℝ) i]
  have hm := mesh_pos (L_pos n)
  have hi : mesh (L n)*harmonic n = ∑ k ∈ range (M n), 1/(v k+1/8) := by
    rw [harmonic,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [yg_eq]
    unfold v
    field_simp
  have he : v (M n) = H n := by unfold v; rw [← Nat.cast_add,h.M_eq]
  have h₀ : v 0 = K n := by simp [v]
  rw [hi,← he,← h₀,← sum_range_sub (fun i => log (v i)),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (M n), (1/v i - 1/v (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      rw [show v (i+1) = v i+1 by simp [v,add_assoc]]
      exact harmonic_step (hv i)
    _ = 1/v 0 - 1/v (M n) := sum_range_sub' (fun i => 1/v i) _
    _ ≤ 1 := by
      have hw := one_div_le_one_div_of_le zero_lt_one h.K_pos
      rw [h₀]
      linarith [one_div_pos.mpr (hv (M n))]

theorem log_counts {n : ℕ} (h : Good n) :
    |log (H n)-log (K n) - L n/4| ≤ 3 := by
  have ht := T_pos n
  have hr := R_pos n
  have hk : (0:ℝ) < K n := by linarith [h.K_pos]
  have hh : (0:ℝ) < H n := by linarith [(H_bounds n).1]
  have a := log_le_log (by positivity : 0 < T n / 3) (H_bounds n).1
  have b := log_le_log hh (show (H n:ℝ) ≤ T n by linarith [h.count])
  have c := log_le_log (by positivity : 0 < R n / 4) h.first
  have d := log_le_log hk (show (K n:ℝ) ≤ R n by linarith [h.last])
  rw [log_div ht.ne' (by norm_num)] at a
  rw [log_div hr.ne' (by norm_num)] at c
  simp only [T,R,log_exp] at a b c d
  exact abs_le.mpr ⟨by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)],
    by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]⟩

theorem harmonic_main {n : ℕ} (h : Good n) :
    |harmonic n - L n^2/(8*π)| ≤ L n := by
  have hl := L_pos n
  have he := abs_add_le (mesh (L n)*harmonic n - (log (H n)-log (K n)))
    (log (H n)-log (K n) - L n/4)
  have hi : |mesh (L n)*harmonic n - L n/4| ≤ 4 := by
    rw [sub_add_sub_cancel] at he
    linarith [harmonic_log h,log_counts h]
  rw [← mul_le_mul_iff_right₀ (mesh_pos hl),← abs_of_pos (mesh_pos hl),
    ← abs_mul,abs_of_pos (mesh_pos hl),mesh_mul hl,mul_sub,
    show mesh (L n)*(L n^2/(8*π)) = L n/4 by unfold mesh; field_simp; ring]
  linarith [pi_gt_three]

theorem harmonic_le {n : ℕ} (h : Good n) : harmonic n ≤ L n^2 := by
  have hi := (abs_le.mp (harmonic_main h)).2
  have hp := div_le_div_of_nonneg_left (sq_nonneg (L n)) (by norm_num : (0:ℝ) < 8)
    (by linarith [pi_gt_three] : (8:ℝ) ≤ 8*π)
  nlinarith [h.large]

end TLSJoin
