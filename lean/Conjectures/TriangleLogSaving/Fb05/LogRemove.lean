import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open Finset Filter
open Real (log)

private theorem lr_lam (m : ℕ) : |L m| ≤ m := by
  unfold L acc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [lam_abs, Nat.card_Icc]

private theorem lr_l_step (b : ℕ) : L (b+1) = L b + lam (b+1) := by
  exact sum_Icc_succ_top (by omega : 1 ≤ b+1) lam

private theorem lr_w_step (b : ℕ) :
    W (b+1) = W b + lam (b+1) * log (b+1:ℕ) := by
  exact sum_Icc_succ_top (by omega : 1 ≤ b+1) (fun i => lam i * log i)

private theorem lr_pos {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) : 0 < log b :=
  Real.log_pos (by exact_mod_cast ha.trans_le hab)

/- Summation by parts with decreasing reciprocal logarithms. -/
private theorem lr_abel_aux {a b : ℕ} {M : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hw : ∀ i, a ≤ i → i ≤ b → |W i| ≤ M) :
    |L b - L a - W b * (log b)⁻¹| + M * (log b)⁻¹ ≤ 2 * M * (log a)⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hl := lr_pos ha le_rfl
    rw [sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hl)]
    linarith only [mul_le_mul_of_nonneg_right (hw a le_rfl le_rfl) (inv_pos.mpr hl).le]
  | succ b hb ih =>
    have hi := ih (fun i h₁ h₂ => hw i h₁ (Nat.le_succ_of_le h₂))
    have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hl := lr_pos ha hb
    have ht := lr_pos ha (Nat.le_succ_of_le hb)
    have hm := Real.log_le_log hb' (Nat.cast_le.mpr (Nat.le_succ b))
    have hd := sub_nonneg.mpr (inv_anti₀ hl hm)
    have hc := mul_le_mul_of_nonneg_right (hw b hb (Nat.le_succ _)) hd
    have he :
        L (b+1) - L a - W (b+1) * (log (b+1:ℕ))⁻¹ =
          (L b - L a - W b * (log b)⁻¹) +
          W b * ((log b)⁻¹ - (log (b+1:ℕ))⁻¹) := by
      rw [lr_l_step, lr_w_step, add_mul, mul_assoc (lam _), mul_inv_cancel₀ ht.ne']
      ring
    rw [he]
    apply le_trans (add_le_add_left (abs_add_le _ _) _)
    rw [abs_mul, abs_of_nonneg hd]
    linarith only [hi,hc]

private theorem lr_abel {a b : ℕ} {M : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hw : ∀ i, a ≤ i → i ≤ b → |W i| ≤ M) :
    |L b| ≤ (a:ℝ) + 2 * M * (log a)⁻¹ := by
  have hh := lr_abel_aux ha hab hw
  have hl := inv_pos.mpr (lr_pos ha hab)
  have hw' := mul_le_mul_of_nonneg_right (hw b hab le_rfl) hl.le
  rw [← abs_of_pos hl, ← abs_mul, abs_of_pos hl] at hw'
  have h := abs_le.mp (show |L b - L a - W b * (log b)⁻¹| ≤
    2 * M * (log a)⁻¹ - M * (log b)⁻¹ from le_sub_iff_add_le.mpr hh)
  obtain ⟨hx,hy⟩ := abs_le.mp hw'
  obtain ⟨hu,hv⟩ := abs_le.mp (lr_lam a)
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2,hx,hy,hu,hv]

private theorem lr_log_pow (k : ℕ) : ∀ᶠ n : ℕ in atTop, (√(log n))^k ≤ √(n:ℝ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) (show (0:ℝ) < 1 by norm_num)).eventuallyLE)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with n hn hn'
  have hl := lr_pos hn' le_rfl
  change ‖(log n)^(k:ℝ)‖ ≤ ‖(n:ℝ)^(1:ℝ)‖ at hn
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hn
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hl.le, Real.sq_sqrt (by positivity)]
  exact hn

private theorem lr_short {n : ℕ} (hn : 1 < n) (k : ℕ)
    (hlog : (√(log n))^k ≤ √(n:ℝ)) :
    (⌈√(n:ℝ)⌉₊:ℝ) ≤ 2 * n / (√(log n))^k := by
  have hl := lr_pos hn le_rfl
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  have hx' : (1:ℝ) ≤ √(n:ℝ) := by simpa using Real.sqrt_le_sqrt hx
  have ha : (⌈√(n:ℝ)⌉₊:ℝ) ≤ 2*√(n:ℝ) := by
    linarith only [Nat.ceil_lt_add_one (Real.sqrt_nonneg (n:ℝ)),hx']
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2*√(n:ℝ)*√(n:ℝ) := mul_le_mul ha hlog (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]

private theorem lr_uniform {C : ℝ} (hC : 0 < C) {n i : ℕ} (hn : 1 < n)
    (hi : 1 < i) (hin : i ≤ n) (hli : log n / 2 ≤ log i) (k : ℕ)
    (hw : |W i| ≤ C * i * √(log i) / (√(log i))^k) :
    |W i| ≤ C * n * √(log n) / (√(log n)/2)^k := by
  have hl := lr_pos hn le_rfl
  have ht := lr_pos hi le_rfl
  have hs : √(log n)/2 ≤ √(log i) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow, Real.sq_sqrt hl.le, Real.sq_sqrt ht.le]
    linarith
  have hle := Real.log_le_log (by exact_mod_cast (show 0 < i by omega) : 0 < (i:ℝ))
    (Nat.cast_le.mpr hin)
  apply hw.trans
  gcongr

private theorem lr_long {C : ℝ} (hC : 0 < C) {a n : ℕ} (ha : 1 < a) (han : a ≤ n)
    (hla : log n / 2 ≤ log a) (k : ℕ)
    (hw : ∀ i, a ≤ i → i ≤ n → |W i| ≤ C * i * √(log i) / (√(log i))^k) :
    |L n| ≤ (a:ℝ) + (4*C*2^k) * n / (√(log n))^(k+1) := by
  have hn := ha.trans_le han
  have hl := lr_pos hn le_rfl
  let M := C * n * √(log n) / (√(log n)/2)^k
  have hm : ∀ i, a ≤ i → i ≤ n → |W i| ≤ M := by
    intro i hi hin
    have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hli := hla.trans (Real.log_le_log ha' (Nat.cast_le.mpr hi))
    exact lr_uniform hC hn (ha.trans_le hi) hin hli k (hw _ hi hin)
  have hi := inv_anti₀ (half_pos hl) hla
  have hM : 0 < M := by unfold M; positivity
  apply (lr_abel ha han hm).trans
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*M by positivity)).trans
  unfold M
  rw [div_pow, pow_succ]
  field_simp
  nlinarith only [Real.sq_sqrt hl.le]

theorem remove_log (k : ℕ) (h : Soft W k) : Reg L (k+1) := by
  obtain ⟨C,hC,hw⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  refine ⟨2 + 4*C*2^k, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (N:ℝ), ht.eventually_gt_atTop 1,
    eventually_gt_atTop 1, lr_log_pow (k+1)] with n hN' hs hn hp
  let a := ⌈√(n:ℝ)⌉₊
  have hs' : √(n:ℝ) ≤ a := Nat.le_ceil _
  have hNa : N ≤ a := Nat.cast_le.mp (hN'.trans hs')
  have ha : 1 < a := by exact_mod_cast hs.trans_le hs'
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  have han : a ≤ n := Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hla := Real.log_le_log (by linarith : 0 < √(n:ℝ)) hs'
  rw [Real.log_sqrt (by positivity)] at hla
  have hl := lr_long hC ha han hla k (fun i hi _ => hN i (hNa.trans hi))
  rw [add_mul, add_div]
  exact hl.trans (add_le_add_left (lr_short hn _ hp) _)

end Band
end
