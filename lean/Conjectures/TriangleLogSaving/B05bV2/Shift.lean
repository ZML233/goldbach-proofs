import Conjectures.TriangleLogSaving.B05bV2.Decay
import Conjectures.TriangleLogSaving.B05bV2.Series

/-! The offset 1/8 fixes the phase of the reflected interaction. -/

noncomputable section
namespace TLSJoin
open Real Finset

theorem phase_shift (n k : ℕ) (u : ℝ) :
    wave (yg n k*(L n+u)) = wave (π/4) * wave (yg n k*u) := by
  rw [mul_add,wave_add]
  congr 1
  have he : yg n k*L n = π/4 + ((K n+k:ℕ):ℝ)*(2*π) := by
    rw [yg_eq,mul_right_comm,mesh_mul (L_pos n)]
    push_cast
    ring
  rw [he,wave_period]

theorem grid_shift (n : ℕ) (u : ℝ) :
    gridSum n (L n+u) = wave (π/4) * gridSum n u := by
  change (∑ k ∈ range (M n), wave (yg n k*(L n+u))) =
    wave (π/4) * ∑ k ∈ range (M n), wave (yg n k*u)
  simp_rw [phase_shift,← mul_sum]

theorem pulse_eq (n : ℕ) (u : ℝ) :
    pulse n u = -2*(gridSum n (L n+u)).re := by
  rw [grid_shift,Complex.mul_re,wave_re,wave_im,cos_pi_div_four,sin_pi_div_four,
    gridSum_re,gridSum_im,pulse]
  ring

theorem weighted_shift (n : ℕ) (u : ℝ) :
    weighted n (L n+u) = wave (π/4) * weighted n u := by
  rw [weighted,weighted,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [phase_shift,mul_div_assoc]

theorem shape_eq (n : ℕ) (u : ℝ) :
    shape n u = 2*(∑ k ∈ range (M n), twist (1/2) (L n+u) (yg n k)).re := by
  simp_rw [twist_mid,← Finset.mul_sum]
  change shape n u = 2*(Complex.I * weighted n (L n+u)).re
  rw [weighted_shift,Complex.I_mul_re,Complex.mul_im,wave_re,wave_im,
    cos_pi_div_four,sin_pi_div_four,weighted_re,weighted_im,shape]
  ring

theorem twist_reflect (u y : ℝ) : twist 0 u (-y) = star (twist 0 u y) := by
  rw [twist,twist,neg_mul,wave_neg,weight,weight]
  simp [rho]

theorem piece_re (n : ℕ) (u : ℝ) :
    (piece 0 u n).re = 2*(∑ y ∈ positive n, twist 0 u y).re := by
  rw [piece,sum_signed,Complex.add_re,Complex.re_sum,Complex.re_sum,two_mul]
  simp_rw [twist_reflect,Complex.star_def,Complex.conj_re]

theorem twist_gap (n k : ℕ) (u : ℝ) :
    ‖twist 0 u (yg n k) - twist (1/2) u (yg n k)‖ ≤ (2/A n)*(1/yg n k) := by
  let y := yg n k
  have hp : 0 < y := yg_pos n k
  have hp' := abs_pos.mpr hp.ne'
  have h₁ := weight_small (s := 0) hp' (by simp)
  have h₂ := weight_small (s := 1/2) hp' (by simp)
  rw [abs_of_pos hp] at h₁ h₂
  have hd : weight 0 y - weight (1/2) y = (1/2)*weight 0 y*weight (1/2) y := by
    unfold weight
    rw [inv_sub_inv' h₁.1 h₂.1]
    ring
  rw [twist,twist,← mul_sub,norm_mul,norm_wave,one_mul,hd,norm_mul,norm_mul,
    norm_div,norm_one,Complex.norm_ofNat]
  have hh := h₁.2.trans (div_le_div_of_nonneg_left (by norm_num) (A_pos n) (yg_low n k))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) h₂.2
    (norm_nonneg _) (by have := A_pos n; positivity)).trans ?_
  exact le_of_eq (by ring)

theorem bend_twist {n : ℕ} (h : Good n) (u : ℝ) :
    ‖∑ k ∈ range (J n), twist 0 u (yb n k)‖ ≤ J n * (2/A n) := by
  have hb (k : ℕ) (hk : k ∈ range (J n)) : ‖twist 0 u (yb n k)‖ ≤ 2/A n := by
    have he := yg_low n (M n)
    rw [h.yg_end] at he
    have hi := he.trans (yb_low n (mem_range.mp hk).le)
    have hy := (A_pos n).trans_le hi
    have ht := twist_small (s := 0) (u := u) (abs_pos.mpr hy.ne') (by simp)
    rw [abs_of_pos hy] at ht
    exact ht.trans (div_le_div_of_nonneg_left (by norm_num) (A_pos n) hi)
  simpa using norm_sum_le_of_le (range (J n)) (n := fun _ => 2/A n) hb

theorem piece_shape {n : ℕ} (hn : initial ≤ n) (h : narrow n) (u : ℝ) :
    |(piece 0 (L n+u) n).re - shape n u| ≤ 1 := by
  have hg := good hn
  let v := L n+u
  have he : ‖(∑ k ∈ range (M n), twist 0 v (yg n k)) -
      (∑ k ∈ range (M n), twist (1/2) v (yg n k))‖ ≤ (2/A n)*harmonic n := by
    rw [← sum_sub_distrib,harmonic,mul_sum]
    exact norm_sum_le_of_le _ fun k _ => twist_gap n k v
  rw [piece_re,shape_eq,sum_positive _ hn,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    ← Complex.sub_re,add_sub_right_comm]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_add_le _ _).trans (add_le_add he (bend_twist hg v)))) (by norm_num)).trans ?_
  rw [show 2*(2/A n*harmonic n + J n*(2/A n)) = 4*(harmonic n+J n)/A n by ring,
    div_le_iff₀ (A_pos n)]
  have hl : 1 ≤ L n := by linarith [L_ge n]
  unfold narrow at h
  linarith [harmonic_le hg,J_poly n,pow_le_pow_right₀ hl (by decide : 2 ≤ 14),
    pow_le_pow_right₀ hl (by decide : 4 ≤ 14),pow_nonneg (L_pos n).le 14]

end TLSJoin
