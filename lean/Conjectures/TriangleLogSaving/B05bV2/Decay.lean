import Conjectures.TriangleLogSaving.B05bV2.Profiles
import Conjectures.TriangleLogSaving.B05bV2.Twist

/-! Decay away from the center by geometric summation. -/

noncomputable section
namespace TLSJoin
open Real Finset Filter

def gridSum (n : ℕ) := kernel (A n) (mesh (L n)) (M n)
def weighted (n : ℕ) (u : ℝ) := ∑ k ∈ range (M n), wave (yg n k*u)/(yg n k:ℂ)

theorem gridSum_re (n : ℕ) (u : ℝ) : (gridSum n u).re = Cn n u := by
  simp [gridSum,kernel,Complex.re_sum,Cn,yg]

theorem gridSum_im (n : ℕ) (u : ℝ) : (gridSum n u).im = Sn n u := by
  simp [gridSum,kernel,Complex.im_sum,Sn,yg]

theorem weighted_re (n : ℕ) (u : ℝ) : (weighted n u).re = Un n u := by
  simp [weighted,Complex.re_sum,Complex.div_ofReal_re,Un]

theorem weighted_im (n : ℕ) (u : ℝ) : (weighted n u).im = Vn n u := by
  simp [weighted,Complex.im_sum,Complex.div_ofReal_im,Vn]

theorem twist_mid (y u : ℝ) :
    twist (1/2) u y = Complex.I * (wave (y*u)/(y:ℂ)) := by
  have hi : (-(Complex.I))⁻¹ = Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    simp
  rw [twist,weight,rho,sub_add_eq_sub_sub,sub_self,zero_sub,← mul_neg,
    mul_inv_rev,hi,div_eq_mul_inv]
  ring

theorem weighted_bound {n : ℕ} {u B : ℝ}
    (hb : 1 ≤ B*‖1-wave (mesh (L n)*u)‖) :
    ‖weighted n u‖ ≤ 8*B/A n := by
  have hi : 2*|((1/2:ℂ)).im| ≤ A n := by simpa using (A_pos n).le
  have h := twist_grid (ε := 1) abs_one (A_pos n) (mesh_pos (L_pos n)) hi hb (M n)
  simp_rw [one_mul,twist_mid,← Finset.mul_sum,norm_mul,Complex.norm_I,one_mul] at h
  exact h

theorem sqrt_two_le : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]

theorem pulse_bound (n : ℕ) (u : ℝ) : |pulse n u| ≤ 4*‖gridSum n u‖ := by
  rw [pulse,abs_mul,abs_neg,abs_of_nonneg (sqrt_nonneg _),← gridSum_re,← gridSum_im]
  refine (mul_le_mul sqrt_two_le (abs_sub _ _) (abs_nonneg _) (by norm_num)).trans ?_
  linarith [Complex.abs_re_le_norm (gridSum n u),Complex.abs_im_le_norm (gridSum n u)]

theorem shape_bound (n : ℕ) (u : ℝ) : |shape n u| ≤ 4*‖weighted n u‖ := by
  rw [shape,abs_mul,abs_neg,abs_of_nonneg (sqrt_nonneg _),← weighted_re,← weighted_im]
  refine (mul_le_mul sqrt_two_le (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
  linarith [Complex.abs_re_le_norm (weighted n u),Complex.abs_im_le_norm (weighted n u)]

theorem pulse_off {n : ℕ} {u : ℝ} (hu : 0 < |u|) (hu' : |u| ≤ L n/2) :
    |pulse n u| ≤ 8*(L n/|u|) := by
  have h : ‖gridSum n u‖ ≤ 2*(L n/|u|) := kernel_bound _ _ (chord_half (L_pos n) hu hu')
  linarith [pulse_bound n u]

def width (n : ℕ) : ℝ := 1/L n^6

theorem width_pos (n : ℕ) : 0 < width n := one_div_pos.mpr (pow_pos (L_pos n) _)

theorem width_small (n : ℕ) : width n * L n^2 ≤ 1/100 := by
  have hl := L_pos n
  unfold width
  field_simp
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) (L_ge n) 4
  norm_num at he
  linarith

theorem width_le (n : ℕ) : width n ≤ 1 := by
  have hl : 1 ≤ L n^2 := by nlinarith [L_ge n]
  linarith [width_small n,le_mul_of_one_le_right (width_pos n).le hl]

def narrow (n : ℕ) : Prop := 1024 * L n^14 ≤ A n

theorem narrow_event : ∀ᶠ n in atTop, narrow n := by
  filter_upwards [good_event,exp_dominates 1024 14 (by norm_num : (0:ℝ) < 5)] with n h he
  exact he.trans h.A_lo

theorem chord_off {n : ℕ} {u : ℝ} (hu : width n/4 ≤ |u|) (hu' : |u| ≤ L n/2) :
    1 ≤ (4*L n^7)*‖1-wave (mesh (L n)*u)‖ := by
  have hl := L_pos n
  have hw := width_pos n
  have h := chord_half hl (by linarith : 0 < |u|) hu'
  have hd := div_le_div_of_nonneg_left hl.le (by linarith : 0 < width n/4) hu
  rw [show L n / (width n/4) = 4 * L n^7 by unfold width; field_simp] at hd
  exact h.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem weighted_off {n : ℕ} (hn : narrow n) {u : ℝ} (hu : width n/4 ≤ |u|)
    (hu' : |u| ≤ L n/2) : ‖weighted n u‖ ≤ 1/4 := by
  refine (weighted_bound (chord_off hu hu')).trans ?_
  rw [div_le_iff₀ (A_pos n)]
  have hi := pow_le_pow_right₀ (by linarith [L_ge n] : 1 ≤ L n) (by decide : 7 ≤ 14)
  unfold narrow at hn
  linarith [pow_nonneg (L_pos n).le 7]

theorem shape_off {n : ℕ} (hn : narrow n) {u : ℝ} (hu : width n/4 ≤ u)
    (hu' : u ≤ L n/2) : |shape n u| ≤ 1 := by
  have he := abs_of_pos (by linarith [width_pos n] : 0 < u)
  linarith [shape_bound n u,weighted_off hn (he.symm ▸ hu) (by rwa [he] : |u| ≤ L n/2)]

theorem interaction_off {n : ℕ} (hn : narrow n) {u : ℝ} (hu : width n ≤ u)
    (hu' : u ≤ L n/2) : |interaction n u| ≤ 4 := by
  have hu₀ := (width_pos n).trans_le hu
  have hh := chord_off (u := u) (n := n) (by rw [abs_of_pos hu₀]; linarith)
    (by rwa [abs_of_pos hu₀])
  have hh' := chord_off (u := -u) (n := n) (by rw [abs_neg,abs_of_pos hu₀]; linarith)
    (by rwa [abs_neg,abs_of_pos hu₀])
  have hp : |pulse n (-u)| ≤ 4*(2*(4*L n^7)) :=
    (pulse_bound n _).trans (mul_le_mul_of_nonneg_left (kernel_bound _ _ hh') (by norm_num))
  have hs : |shape n u| ≤ 4*(8*(4*L n^7)/A n) :=
    (shape_bound n _).trans (mul_le_mul_of_nonneg_left (weighted_bound hh) (by norm_num))
  rw [interaction,abs_mul]
  have hl := L_pos n
  refine (mul_le_mul hp hs (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (A_pos n)]
  unfold narrow at hn
  linarith

theorem flux_small {n : ℕ} (hn : narrow n) : |flux n (L n/2)| ≤ 1 := by
  have hh := weighted_off (u := L n/2) hn
    (by rw [abs_of_pos (half_pos (L_pos n))]; linarith [L_ge n,width_le n])
    (le_of_eq (abs_of_pos (half_pos (L_pos n))))
  have hu := (Complex.abs_re_le_norm _).trans hh
  have hv := (Complex.abs_im_le_norm _).trans hh
  rw [weighted_re] at hu
  rw [weighted_im] at hv
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at h₁ h₂
  rw [flux,abs_le]
  constructor <;> linarith [sq_nonneg (Vn n (L n/2)),sq_nonneg (Un n (L n/2))]

theorem shape_close {n : ℕ} {u w : ℝ} (hu : 0 ≤ u) (hu' : u ≤ width n)
    (hw : u/4 ≤ w) (hw' : w ≤ u) (he : u-w ≤ 2*u^2) :
    |shape n u - shape n w| ≤ 1 := by
  rcases hu.eq_or_lt with h|h
  · have : w = u := by linarith
    rw [this,sub_self,abs_zero]
    norm_num
  have hl := L_pos n
  have hd (v : ℝ) (hv : v ∈ Set.Icc w u) : ‖pulse n v‖ ≤ 8*(L n/(u/4)) := by
    have hv₀ : 0 < v := by linarith [hv.1]
    rw [Real.norm_eq_abs]
    refine (pulse_off (abs_pos.mpr hv₀.ne') (by
      rw [abs_of_pos hv₀]; linarith [width_le n,L_ge n,hv.2])).trans ?_
    rw [abs_of_pos hv₀]
    gcongr
    exact hw.trans hv.1
  have hs := (convex_Icc w u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (shape_deriv n x).hasDerivWithinAt) hd (Set.left_mem_Icc.mpr hw')
    (Set.right_mem_Icc.mpr hw')
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hw')] at hs
  calc
    _ ≤ 8*(L n/(u/4))*(2*u^2) := hs.trans (mul_le_mul_of_nonneg_left he (by positivity))
    _ = 64 * (u*L n) := by field_simp; ring
    _ ≤ 64 * (width n*L n^2) := by
      have hL2 : L n ≤ L n^2 := by nlinarith [L_ge n]
      have := width_pos n
      gcongr
    _ ≤ 1 := by linarith [width_small n]

end TLSJoin
