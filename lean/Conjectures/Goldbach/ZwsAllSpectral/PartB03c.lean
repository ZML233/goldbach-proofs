import Conjectures.Goldbach.ZwsAll.Batch07
import Conjectures.Goldbach.ZwsAllSpectral.Common02
import Conjectures.Goldbach.ZwsAll.Batch30

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- WideEuler -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift.WideHalf
open Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open SmoothingLimit
def u (x : ℝ) := x ^ (-1.5:ℝ)
def v (x : ℝ) := Real.log x * u x
def w (n : ℕ) := vonMangoldt n * u n
def sigma : ℂ := (↑(1.5:ℝ):ℂ)
def l (n : ℕ) := Complex.log (n:ℂ)
def m (n : ℕ) : ℂ := vonMangoldt n
lemma pos : 1 < sigma.re := by norm_num [sigma]
lemma u_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ u x := Real.rpow_nonneg hx _
lemma w_nonneg (n : ℕ) : 0 ≤ w n := mul_nonneg vonMangoldt_nonneg (u_nonneg (by positivity))
lemma factor (f : ℕ → ℂ) (n : ℕ) :
    LSeries.term f sigma n = f n * (u n:ℂ) := by
  rw [LSeries.term_of_ne_zero' (by norm_num [sigma] : sigma ≠ 0),u,
    Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_natCast,Complex.ofReal_neg,Complex.cpow_neg,
    div_eq_mul_inv,sigma]
lemma l_term (n : ℕ) : LSeries.term l sigma n = (v n:ℂ) := by
  rw [factor,l,v,Complex.ofReal_mul,Complex.natCast_log]
lemma u_term (n : ℕ) : LSeries.term 1 sigma n = (u n:ℂ) := by
  rw [factor,Pi.one_apply,one_mul]
lemma w_term (n : ℕ) : LSeries.term m sigma n = (w n:ℂ) := by
  rw [factor,m,w,Complex.ofReal_mul]
lemma m_sum : LSeriesSummable m sigma :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt pos
lemma o_sum : LSeriesSummable 1 sigma := LSeriesSummable_one_iff.mpr pos
lemma v_sum : Summable (fun n : ℕ => v n) := by
  have h := m_sum.convolution o_sum
  rw [show LSeries.convolution m 1 = l from ArithmeticFunction.convolution_vonMangoldt_const_one] at h
  unfold LSeriesSummable at h
  rw [funext l_term] at h
  exact Complex.summable_ofReal.mp h
lemma u_sum : Summable (fun n : ℕ => u n) := by
  have h := o_sum
  unfold LSeriesSummable at h
  rw [funext u_term] at h
  exact Complex.summable_ofReal.mp h
lemma w_sum : Summable w := by
  have h := m_sum
  unfold LSeriesSummable at h
  rw [funext w_term] at h
  exact Complex.summable_ofReal.mp h
theorem coeff_exact :
    (∑' n, w n)*(∑' n : ℕ, u n) = ∑' n : ℕ, v n := by
  have h := LSeries_convolution' m_sum o_sum
  rw [show LSeries.convolution m 1 = l from ArithmeticFunction.convolution_vonMangoldt_const_one] at h
  unfold LSeries at h
  simp_rw [l_term,u_term,w_term] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_tsum,Complex.ofReal_tsum,Complex.ofReal_tsum]
  exact h.symm
theorem euler_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 1.5 t‖ ≤ ∑' n, w n := by
  have h := term_sum χ (by norm_num : (1:ℝ)<1.5) t
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (fun n => ?_) w_sum)
  rw [euler_norm]
  change ‖LSeries.term (smoothlimit_gm_coefficient χ) sigma n‖ ≤ w n
  rw [factor,norm_mul,Complex.norm_real,Real.norm_of_nonneg (u_nonneg (by positivity)),
    smoothlimit_gm_coefficient,norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,w]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)) (u_nonneg (by positivity))
end SpectralChen.Intervals.Rows.Ordered.Shift.WideHalf
end
end

/- WideZeta -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift.WideHalf
open Real Filter Finset MeasureTheory
lemma negpow_bounds {x l h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    (hl : l^2*x ≤ 1) (hu : 1 ≤ h^2*x) :
    l ≤ x ^ (-0.5:ℝ) ∧ x ^ (-0.5:ℝ) ≤ h := by
  have h4 : (x ^ (-0.5:ℝ))^2 = 1/x := by
    rw [←rpow_mul_natCast hx.le,show (-0.5:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,
      rpow_neg_one,one_div]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [h4,le_div_iff₀ hx]
    exact hl
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hh
    rw [h4,div_le_iff₀ hx]
    exact hu
lemma u_scale {x : ℝ} (hx : 0 < x) : u x * x = x ^ (-0.5:ℝ) := by
  rw [u,← rpow_add_one hx.ne']
  norm_num
lemma u2 : 0.3535 ≤ u 2 ∧ u 2 ≤ 0.3536 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ) ≤ 0.7072)
    (l:=0.707) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
lemma u3 : 0.1924 ≤ u 3 ∧ u 3 ≤ 0.1925 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ) ≤ 0.5775)
    (l:=0.5772) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
lemma u4 : 0.125 ≤ u 4 ∧ u 4 ≤ 0.1251 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ) ≤ 0.5004)
    (l:=0.5) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
lemma u5 : 0.0894 ≤ u 5 ∧ u 5 ≤ 0.0895 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<5) (by norm_num : (0:ℝ) ≤ 0.4475)
    (l:=0.447) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
lemma u6 : 0.068 ≤ u 6 ∧ u 6 ≤ 0.0681 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<6) (by norm_num : (0:ℝ) ≤ 0.4086)
    (l:=0.408) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
lemma u7 : 0.0539 ≤ u 7 ∧ u 7 ≤ 0.054 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<7) (by norm_num : (0:ℝ) ≤ 0.378)
    (l:=0.3773) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
lemma u8 : 0.0441 ≤ u 8 ∧ u 8 ≤ 0.0442 := by
  have h := negpow_bounds (by norm_num : (0:ℝ)<8) (by norm_num : (0:ℝ) ≤ 0.3536)
    (l:=0.3528) (by norm_num) (by norm_num)
  rw [← u_scale (by norm_num)] at h
  constructor <;> linarith only [h.1,h.2]
theorem zeta_lower : 2.592 ≤ ∑' n : ℕ, u n := by
  have hdown : AntitoneOn u (Set.Ici (↑(9:ℕ):ℝ)) := by
    intro x hx y hy hxy
    exact rpow_le_rpow_of_nonpos ((by norm_num : (0:ℝ)<(↑(9:ℕ):ℝ)).trans_le hx)
      hxy (by norm_num)
  have htail := AntitoneOn.integral_le_tsum_comp_add 9 hdown u_sum
    (fun x hx => u_nonneg ((by norm_num : (0:ℝ)<(↑(9:ℕ):ℝ)).trans hx).le)
  have hi : (∫ x in Set.Ioi (↑(9:ℕ):ℝ), u x) = 2 * (9:ℝ) ^ (-0.5:ℝ) := by
    rw [show u = fun x => x ^ (-1.5:ℝ) from rfl,
      integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  rw [hi] at htail
  have hd := (negpow_bounds (by norm_num : (0:ℝ)<9) (by norm_num : (0:ℝ) ≤ 1)
    (l:=0.333) (by norm_num) (by norm_num)).1
  rw [← u_sum.sum_add_tsum_nat_add 9]
  have h0 : 0 ≤ u 0 := u_nonneg (by norm_num)
  have h1 : u 1 = 1 := by simp [u]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linarith only [h0,h1,u2.1,u3.1,u4.1,u5.1,u6.1,u7.1,u8.1,htail,hd]
end SpectralChen.Intervals.Rows.Ordered.Shift.WideHalf
end
end

/- WideLog -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift.WideHalf
open Real Filter MeasureTheory Finset
def anti (x : ℝ) := -(4 + 2*log x) * x ^ (-0.5:ℝ)
lemma v_down : AntitoneOn v (Set.Ici 3) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) hx
  have hy0 := hx0.trans_le hxy
  have hl : 1 ≤ log x :=
    (show (1:ℝ) ≤ log 3 by linarith only [log_three_gt_d9]).trans (log_le_log (by norm_num) hx)
  have h := log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [log_div hy0.ne' hx0.ne'] at h
  have hr : 0 ≤ y/x-1 := sub_nonneg.mpr ((one_le_div hx0).mpr hxy)
  have hk : log y ≤ log x * (y/x) := by
    linarith only [h,mul_le_mul_of_nonneg_right hl hr]
  have hv : u y * y ≤ u x * x := by
    rw [u_scale hy0,u_scale hx0]
    exact rpow_le_rpow_of_nonpos hx0 hxy (by norm_num)
  have hs : y/x*u y ≤ u x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hx0,mul_comm]
    exact hv
  refine (mul_le_mul_of_nonneg_right hk (u_nonneg hy0.le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by linarith)
lemma anti_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt anti (v x) x := by
  have h₁ := (((hasDerivAt_log hx.ne').const_mul 2).const_add 4).neg
  have h₂ := hasDerivAt_rpow_const (p := -0.5) (Or.inl hx.ne')
  unfold anti
  convert h₁.mul h₂ using 1
  change log x * u x = _
  rw [show (-0.5:ℝ)-1 = -1.5 by norm_num,←u_scale hx]
  simp only [Pi.neg_apply]
  unfold u
  field_simp
  ring
lemma integral_tail (n : ℕ) :
    (∫ x in (8:ℝ)..8+n, v x) ≤ 2.888 := by
  have hh : (8:ℝ) ≤ 8 + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hv := v_down.mono (show Set.Icc (8:ℝ) (8+n) ⊆ Set.Ici 3 from fun _ h => le_trans (by norm_num) h.1)
  have hi : IntervalIntegrable v volume 8 (8+n) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hh (by norm_num)).mpr
    exact hv.integrableOn_isCompact isCompact_Icc
  have hd : ∀ x ∈ Set.uIcc (8:ℝ) (8+n), HasDerivAt anti (v x) x := by
    rw [Set.uIcc_of_le hh]
    exact fun _ h => anti_deriv ((by norm_num : (0:ℝ)<8).trans_le h.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have he : anti (8+n) ≤ 0 := by
    have hl : 0 ≤ log (8+n) := log_nonneg ((by norm_num : (1:ℝ)≤8).trans hh)
    rw [anti,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have ht := (negpow_bounds (by norm_num : (0:ℝ)<8) (by norm_num : (0:ℝ) ≤ 0.3536)
    (l:=0.3535) (by norm_num) (by norm_num)).2
  have hl : log 8 ≤ 2.082 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]; norm_num
    linarith only [log_two_lt_d9]
  have hs := mul_le_mul (show 4 + 2*log 8 ≤ 8.164 by linarith only [hl]) ht
    (by positivity) (by norm_num)
  rw [show anti 8 = -(4+2*log 8)*(8:ℝ)^(-0.5:ℝ) from rfl]
  linarith only [he,hs]
theorem log_upper : (∑' n : ℕ, v n) ≤ 3.99 := by
  have htail : (∑' n : ℕ, v (↑(n+9:ℕ):ℝ)) ≤ 2.888 := by
    refine le_of_tendsto (((summable_nat_add_iff 9).2 v_sum).hasSum.tendsto_sum_nat)
      (Eventually.of_forall fun n => ?_)
    have hv := v_down.mono (show Set.Icc (8:ℝ) (8+n) ⊆ Set.Ici 3 from fun _ h =>
      le_trans (by norm_num) h.1)
    have hb := hv.sum_le_integral.trans (integral_tail n)
    refine le_trans (le_of_eq ?_) hb
    exact sum_congr rfl (fun i _ => congrArg v (by push_cast;ring))
  have hl2 : log 2 ≤ 0.694 := by linarith only [log_two_lt_d9]
  have hl3 : log 3 ≤ 1.099 := by linarith only [log_three_lt_d9]
  have hl4 : log 4 ≤ 1.388 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [hl2]
  have hl5 : log 5 ≤ 1.638 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)
    rw [log_div (by norm_num) (by norm_num)] at h
    linarith only [hl4,h]
  have hl6 : log 6 ≤ 1.793 := by
    rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [hl2,hl3]
  have hl8 : log 8 ≤ 2.082 := by
    rw [show (8:ℝ)=2*4 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [hl2,hl4]
  have hl7 : log 7 ≤ 1.957 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7/8)
    rw [log_div (by norm_num) (by norm_num)] at h
    linarith only [hl8,h]
  have h2 : v 2 ≤ 0.694 * 0.3536 :=
    mul_le_mul hl2 u2.2 (u_nonneg (by norm_num)) (by norm_num)
  have h3 : v 3 ≤ 1.099 * 0.1925 :=
    mul_le_mul hl3 u3.2 (u_nonneg (by norm_num)) (by norm_num)
  have h4 : v 4 ≤ 1.388 * 0.1251 :=
    mul_le_mul hl4 u4.2 (u_nonneg (by norm_num)) (by norm_num)
  have h5 : v 5 ≤ 1.638 * 0.0895 :=
    mul_le_mul hl5 u5.2 (u_nonneg (by norm_num)) (by norm_num)
  have h6 : v 6 ≤ 1.793 * 0.0681 :=
    mul_le_mul hl6 u6.2 (u_nonneg (by norm_num)) (by norm_num)
  have h7 : v 7 ≤ 1.957 * 0.054 :=
    mul_le_mul hl7 u7.2 (u_nonneg (by norm_num)) (by norm_num)
  have h8 : v 8 ≤ 2.082 * 0.0442 :=
    mul_le_mul hl8 u8.2 (u_nonneg (by norm_num)) (by norm_num)
  have h₀ : v 0 = 0 := by simp [v]
  have h₁ : v 1 = 0 := by simp [v]
  rw [← v_sum.sum_add_tsum_nat_add 9]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  linarith only [h₀,h₁,h2,h3,h4,h5,h6,h7,h8,htail]
end SpectralChen.Intervals.Rows.Ordered.Shift.WideHalf
end
end

/- WideShift -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Filter Finset SmoothingLimit DirichletPoisson
open scoped Topology Classical
variable {q : ℕ}
lemma radial_wide_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y = x + 0.5) (t : ℝ) :
    -(0.0625 / (x*y)) ≤ x/(x^2+t^2)-y/(y^2+t^2) := by
  rw [←neg_div]
  field_simp
  have h₁ := sq_nonneg (t^2-3*x*y)
  have h₂ := mul_nonneg (sq_nonneg (x-y)) (sq_nonneg t)
  rw [hyx] at h₁ h₂ ⊢
  linarith only [h₁,h₂]
lemma term_wide_half (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (t : ℝ) (j : ℕ) :
    -(0.0625 / (1.5+2*(j:ℝ))^2) ≤ (trivialTerm χ 1.5 2 t j).re := by
  have hκ : 0 ≤ parity χ := by unfold parity; split <;> norm_num
  have he : GoldbachR581.dirichletTrivialZero χ j = -((parity χ + 2*(j:ℝ):ℝ):ℂ) := by
    by_cases h : χ.Even <;> simp [GoldbachR581.dirichletTrivialZero,hq,h,parity,add_comm]
  have hi (p : ℝ) :
      (((p:ℂ)-atHeight t (GoldbachR581.dirichletTrivialZero χ j))⁻¹).re =
      (p+parity χ+2*j)/((p+parity χ+2*j)^2+t^2) := by
    rw [Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,height_re,height_im,he]
    simp [pow_two,div_eq_mul_inv]
    ring
  rw [trivialTerm,poisson_kernel,Complex.sub_re,hi,hi]
  refine le_trans ?_ (radial_wide_half (by positivity) (by positivity) (by ring) t)
  apply neg_le_neg
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
lemma sum_wide_half (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    -0.05 ≤ ∑' j, (trivialTerm χ 1.5 2 t j).re := by
  have hs : Summable (fun j => (trivialTerm χ 1.5 2 t j).re) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      (trivial_sum χ (by norm_num : (1:ℝ)<1.5) (by norm_num : (1.5:ℝ)≤2) t)
  have part (n : ℕ) : -0.05 + 0.032/(1.5+2*(n:ℝ)) ≤
      ∑ j ∈ range (n+1), (trivialTerm χ 1.5 2 t j).re := by
    induction n with
    | zero =>
      have h := term_wide_half hq χ t 0
      norm_num at h ⊢
      linarith only [h]
    | succ n ih =>
      have hstep (x : ℝ) (hx : 0 < x) :
          0.032/(x+2) ≤ 0.032/x - 0.0625/(x+2)^2 := by
        field_simp
        linarith only [hx]
      have h := term_wide_half hq χ t (n+1)
      rw [sum_range_succ]
      push_cast at h ⊢
      rw [show 1.5+2*((n:ℝ)+1) = 1.5+2*n+2 by ring] at h ⊢
      linarith only [h,ih,hstep (1.5+2*n) (by positivity)]
  apply ge_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (le_add_of_nonneg_right (by positivity)).trans (part m)
variable [NeZero q] {χ : DirichletCharacter ℂ q}
theorem height_shift_wide_half (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 1 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + ‖euler χ 1.5 t‖ - 0.86 := by
  have h := mass_difference hq hp grh (by norm_num : (1:ℝ)<1.5)
    (by norm_num : (1.5:ℝ) ≤ 2) t
  rw [show (1.5:ℝ)-1/2=1 by norm_num] at h
  have hq₀ : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq₀.ne' (by positivity)]
  linarith only [h,height_signed_two hq hp grh t,sum_wide_half hq χ t,log_pi,
    (neg_le_abs _).trans (Complex.abs_re_le_norm (euler χ 1.5 t))]
end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- WideMass -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real SmoothingLimit
theorem euler_wide_half {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖euler χ 1.5 t‖ ≤ 1.55 := by
  have hp : 0 ≤ ∑' n, WideHalf.w n := tsum_nonneg WideHalf.w_nonneg
  have h := mul_le_mul_of_nonneg_left WideHalf.zeta_lower hp
  rw [WideHalf.coeff_exact] at h
  linarith only [WideHalf.euler_bound χ t,h,WideHalf.log_upper]
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
theorem mass_one_wide (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 1 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + 0.70 := by
  linarith only [height_shift_wide_half hq hp grh t,euler_wide_half χ t]
end SpectralChen.Intervals.Rows.Ordered.Shift
end
end

/- WideRamp -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Wide
open Real MeasureTheory SmoothingLimit Set
variable {u A B v : ℝ}
private lemma ramp_continuous (hu : 0 < u) (A B v : ℝ) :
    Continuous (smoothlimit_ramp u A B v) := by
  unfold smoothlimit_ramp
  exact (show Continuous (fun x => max 0 (min 1 ((x - u) / (A - u))) *
    max 0 (min 1 ((v - x) / (v - B)))) by fun_prop).div (by fun_prop)
    (fun x => ne_of_gt (hu.trans_le (le_max_left u x)))
private lemma ramp_abs {x : ℝ} (hu : 0 < u) (hx : u ≤ x) :
    |smoothlimit_ramp u A B v x| =
      max 0 (min 1 ((x-u)/(A-u))) * max 0 (min 1 ((v-x)/(v-B))) / x := by
  have hx₀ := hu.trans_le hx
  rw [smoothlimit_ramp,max_eq_right hx,abs_of_nonneg
    (div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) hx₀.le)]
private lemma ramp_left (hu : 0 < u) (huA : u < A) {x : ℝ} (hx : x ∈ Icc u A) :
    (A-x)/((A-u)*A) ≤ x⁻¹ - |smoothlimit_ramp u A B v x| := by
  have ha := sub_pos.mpr huA
  have hA := hu.trans huA
  have hx0 := hu.trans_le hx.1
  have h₁ := div_nonneg (sub_nonneg.mpr hx.1) ha.le
  have h₂ : (x-u)/(A-u) ≤ 1 := (div_le_one ha).mpr (by linarith only [hx.2])
  rw [ramp_abs hu hx.1,min_eq_right h₂,max_eq_right h₁]
  calc
    _ ≤ (A-x)/((A-u)*x) := div_le_div_of_nonneg_left (sub_nonneg.mpr hx.2)
      (by positivity) (mul_le_mul_of_nonneg_left hx.2 ha.le)
    _ = x⁻¹ - ((x-u)/(A-u))*1/x := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le zero_le_one (min_le_left _ _)) h₁) hx0.le) _
private lemma ramp_right (hu : 0 < u) (huB : u ≤ B) (hBv : B < v) {x : ℝ}
    (hx : x ∈ Icc B v) :
    (x-B)/((v-B)*v) ≤ x⁻¹ - |smoothlimit_ramp u A B v x| := by
  have hb := sub_pos.mpr hBv
  have hv := (hu.trans_le huB).trans hBv
  have hx0 := hu.trans_le (huB.trans hx.1)
  have h₁ := div_nonneg (sub_nonneg.mpr hx.2) hb.le
  have h₂ : (v-x)/(v-B) ≤ 1 := (div_le_one hb).mpr (sub_le_sub_left hx.1 _)
  rw [ramp_abs hu (huB.trans hx.1),min_eq_right h₂,max_eq_right h₁]
  calc
    _ ≤ (x-B)/((v-B)*x) := div_le_div_of_nonneg_left (sub_nonneg.mpr hx.1)
      (by positivity) (mul_le_mul_of_nonneg_left hx.2 hb.le)
    _ = x⁻¹ - 1*((v-x)/(v-B))/x := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _)) h₁) hx0.le) _
private lemma ramp_below (hu : 0 < u) (huA : u < A) (hAB : A ≤ B) (hBv : B < v) :
    (∫ x in u..v, |smoothlimit_ramp u A B v x|) ≤ log (v/u) - (A-u)/(2*A) - (v-B)/(2*v) := by
  let f := fun x : ℝ => x⁻¹ - |smoothlimit_ramp u A B v x|
  have hi {a b : ℝ} (ha : u ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_id.inv₀ (fun x hx => (hu.trans_le (ha.trans hx.1)).ne')
    exact hc.intervalIntegrable
  have hf {a b : ℝ} (ha : u ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (hi ha hab).sub ((ramp_continuous hu A B v).abs.intervalIntegrable _ _)
  have hA := hu.trans huA
  have hB := hA.trans_le hAB
  have hv := hB.trans hBv
  have huB := huA.le.trans hAB
  have huv := huB.trans hBv.le
  have L : (A-u)/(2*A) ≤ ∫ x in u..A, f x := by
    refine le_trans (b := ∫ x in u..A, (A-x)/((A-u)*A)) ?_
      (intervalIntegral.integral_mono_on huA.le
        ((by fun_prop : Continuous (fun x:ℝ => (A-x)/((A-u)*A))).intervalIntegrable _ _)
        (hf le_rfl huA.le) (fun _ hx => ramp_left hu huA hx))
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x:ℝ => x) from continuous_id).intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,smul_eq_mul]
    have hh := sub_pos.mpr huA
    exact le_of_eq (by field_simp; ring)
  have R : (v-B)/(2*v) ≤ ∫ x in B..v, f x := by
    refine le_trans (b := ∫ x in B..v, (x-B)/((v-B)*v)) ?_
      (intervalIntegral.integral_mono_on hBv.le
        ((by fun_prop : Continuous (fun x:ℝ => (x-B)/((v-B)*v))).intervalIntegrable _ _)
        (hf huB hBv.le) (fun _ hx => ramp_right hu huB hBv hx))
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
      ((show Continuous (fun x:ℝ => x) from continuous_id).intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const,
      integral_id,smul_eq_mul]
    have hh := sub_pos.mpr hBv
    exact le_of_eq (by field_simp; ring)
  have M : 0 ≤ ∫ x in A..B, f x := by
    refine intervalIntegral.integral_nonneg hAB fun x hx => sub_nonneg.mpr ?_
    rw [ramp_abs hu (huA.le.trans hx.1),← one_div]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (le_max_left _ _)
      (max_le zero_le_one (min_le_left _ _))).trans (max_le zero_le_one (min_le_left _ _)))
      (hA.trans_le hx.1).le
  have htot : (∫ x in u..A, f x) + (∫ x in A..B, f x) + (∫ x in B..v, f x) =
      log (v/u) - ∫ x in u..v, |smoothlimit_ramp u A B v x| := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf le_rfl huA.le) (hf huA.le hAB),
      intervalIntegral.integral_add_adjacent_intervals (hf le_rfl huB) (hf huB hBv.le)]
    rw [← integral_inv_of_pos hu hv]
    exact intervalIntegral.integral_sub (hi le_rfl huv)
      ((ramp_continuous hu A B v).abs.intervalIntegrable _ _)
  linarith only [htot,L,M,R]
theorem ramp_laplace (hu : 0 < u) (huA : u < A) (hAB : A ≤ B) (hBv : B < v)
    (τ : ℝ) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      log (v/u) - (A-u)/(2*A) - (v-B)/(2*v) := by
  rw [smoothlimit_window_laplace_eq huA hAB hBv hρ]
  refine (intervalIntegral.norm_integral_le_integral_norm
    (huA.le.trans (hAB.trans hBv.le))).trans ?_
  have he (x : ℝ) : ‖Complex.exp (((ρ.im-τ : ℝ):ℂ) * Complex.I * (x:ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re]
  simpa only [norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs] using
    ramp_below hu huA hAB hBv
end SpectralChen.Intervals.Rows.Ordered.Wide
end
end
