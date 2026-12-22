import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.Reflect09
import Mathlib
import Conjectures.Goldbach.ZwsAllSpectral.Common02
import Conjectures.Goldbach.ZwsAllSpectral.PartA01
import Conjectures.Goldbach.ZwsAll.Batch04
import Conjectures.Goldbach.ZwsAll.Batch03
import Conjectures.Goldbach.ZwsAllSpectral.Reflect05

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- WideDeriv -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Rows.Ordered
def ratio := scale/a
def Y (t : ℝ) := 1-exp t
def K (t : ℝ) := √(exp t / Y t)
def H (s t : ℝ) := a + s*(log (Y t) - log xi)
def F (s t : ℝ) := ratio * K t * H s t
def D (s t : ℝ) := ratio * K t * (H s t/2 - s*exp t) / Y t
def phi (b t : ℝ) := 1 - Cell.correction (exp t) / b
def dphi (b t : ℝ) := -(exp t+(exp t)^2+(exp t)^3+(exp t)^4)/b
def d2phi (b t : ℝ) := -(exp t+2*(exp t)^2+3*(exp t)^3+4*(exp t)^4)/b
def arm (b s t : ℝ) := phi b t * F s t
def slope (b s t : ℝ) := phi b t * D s t + dphi b t * F s t
def signal (b t : ℝ) := √(exp t) * kernel b (exp t)
variable {t : ℝ}
lemma Y_deriv (t : ℝ) : HasDerivAt Y (-(exp t)) t := by
  exact (Real.hasDerivAt_exp t).const_sub (1:ℝ)
lemma K_sq (h : 0 < Y t) : K t ^ 2 = exp t / Y t := by
  exact Real.sq_sqrt (by positivity)
lemma K_deriv (h : 0 < Y t) : HasDerivAt K (K t / (2*Y t)) t := by
  have hp : 0 < exp t / Y t := by positivity
  have hpk : 0 < K t := Real.sqrt_pos.mpr hp
  have hf := ((Real.hasDerivAt_exp t).div (Y_deriv t) h.ne').sqrt hp.ne'
  convert hf using 1
  · rfl
  change K t / (2*Y t) = (exp t * Y t - exp t * -(exp t)) / Y t ^ 2 / (2*K t)
  field_simp
  have he : Y t + exp t = 1 := by unfold Y; ring
  have hh := (eq_div_iff h.ne').mp (K_sq h)
  nlinarith only [hh,congrArg (fun u => exp t * u) he]
lemma H_deriv (s : ℝ) (h : 0 < Y t) :
    HasDerivAt (H s) (-(s * exp t)/Y t) t := by
  convert ((((Y_deriv t).log h.ne').sub_const (log xi)).const_mul s).const_add a using 1
  · rfl
  ring
lemma F_deriv (s : ℝ) (h : 0 < Y t) : HasDerivAt (F s) (D s t) t := by
  convert ((K_deriv h).const_mul ratio).mul (H_deriv s h) using 1
  · rfl
  unfold D
  field_simp
  ring
lemma phi_deriv (b t : ℝ) : HasDerivAt (phi b) (dphi b t) t := by
  have h := Real.hasDerivAt_exp t
  unfold phi Cell.correction dphi
  convert (((((h.add ((h.pow 2).div_const 2)).add
    ((h.pow 3).div_const 3)).add ((h.pow 4).div_const 4)).div_const b).const_sub 1) using 1
  ring
lemma dphi_deriv (b t : ℝ) : HasDerivAt (dphi b) (d2phi b t) t := by
  have h := Real.hasDerivAt_exp t
  unfold dphi d2phi
  convert ((((h.add (h.pow 2)).add (h.pow 3)).add (h.pow 4)).neg.div_const b) using 1
  ring
lemma arm_deriv (b s : ℝ) (h : 0 < Y t) : HasDerivAt (arm b s) (slope b s t) t := by
  rw [slope,add_comm]
  exact (phi_deriv b t).mul (F_deriv s h)
lemma signal_continuous (b : ℝ) : Continuous (signal b) :=
  continuous_exp.sqrt.mul ((kernel_continuous b).comp continuous_exp)
lemma slope_continuous (b s : ℝ) (h : 0 < Y t) : ContinuousAt (slope b s) t := by
  have hy := (Y_deriv t).continuousAt
  have hk := (K_deriv h).continuousAt
  have hh := (H_deriv s h).continuousAt
  have hd : ContinuousAt (D s) t := by
    exact ((continuousAt_const.mul hk).mul ((hh.div_const _).sub
      (continuousAt_const.mul continuous_exp.continuousAt))).div hy h.ne'
  exact ((phi_deriv b t).continuousAt.mul hd).add
    ((dphi_deriv b t).continuousAt.mul (F_deriv s h).continuousAt)
end ChenLoghat.WindowWide
end
end

/- WideArms -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real Set
def left := log (1/4)
def center := log (1-xi)
def right := log (3/4)
lemma left_le_center : left ≤ center := by
  exact log_le_log (by norm_num) (by linarith [xi_bounds.2])
lemma center_le_right : center ≤ right := by
  exact log_le_log (by linarith [xi_bounds.2]) (by linarith [xi_bounds.1])
lemma left_le_right : left ≤ right := left_le_center.trans center_le_right
lemma exp_left : exp left = 1/4 := exp_log (by norm_num)
lemma exp_center : exp center = 1-xi := exp_log (by linarith [xi_bounds.2])
lemma exp_right : exp right = 3/4 := exp_log (by norm_num)
lemma Y_left : Y left = 3/4 := by rw [Y,exp_left]; norm_num
lemma Y_right : Y right = 1/4 := by rw [Y,exp_right]; norm_num
lemma Y_center : Y center = xi := by rw [Y,exp_center]; ring
lemma H_left : H (-1) left = 0 := by
  rw [H,Y_left,log_xi,Real.log_div (by norm_num) (by norm_num)]
  unfold a
  ring
lemma H_right : H 1 right = 0 := by
  rw [H,Y_right,log_xi,Real.log_div (by norm_num) (by norm_num),Real.log_one]
  ring
lemma H_center (s : ℝ) : H s center = a := by
  rw [H,Y_center]
  ring
variable {t : ℝ}
lemma Y_lower (h : t ≤ right) : 1/4 ≤ Y t := by
  unfold Y
  have := (exp_le_exp.mpr h).trans_eq exp_right
  linarith
lemma Y_pos (h : t ≤ right) : 0 < Y t := by linarith only [Y_lower h]
lemma Y_upper (h : left ≤ t) : Y t ≤ 3/4 := by
  unfold Y
  have := exp_left.symm.trans_le (exp_le_exp.mpr h)
  linarith
lemma signal_vanish (b : ℝ) (ht : t ≤ left ∨ right ≤ t) : signal b t = 0 := by
  have hk : kernel b (exp t) = 0 := by
    by_contra h
    obtain ⟨h₀,h₁⟩ := kernel_support h
    rcases ht with h|h
    · exact h₀.not_ge ((exp_le_exp.mpr h).trans_eq exp_left)
    · exact h₁.not_ge (exp_right.symm.trans_le (exp_le_exp.mpr h))
  rw [signal,hk,mul_zero]
lemma arm_eq_signal (b s : ℝ) (hl : left ≤ t) (hr : t ≤ right)
    (hs : -|log (Y t)-log xi| = s*(log (Y t)-log xi)) :
    arm b s t = signal b t := by
  have hy := Y_pos hr
  have h₀ := log_le_log (by norm_num) (Y_lower hr)
  have h₁ := log_le_log hy (Y_upper hl)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h₀
  rw [Real.log_div (by norm_num) (by norm_num)] at h₁
  have hh : |log (Y t)-log xi| ≤ a := by
    rw [abs_le,log_xi]
    unfold a
    constructor <;> linarith
  have he : hat (log (Y t)-log xi) = H s t / a := by
    rw [hat,max_eq_right (sub_nonneg.mpr ((div_le_one a_pos).mpr hh)),H,← hs]
    have := a_pos
    field_simp
    ring
  change phi b t * F s t = √(exp t) * (scale / √(Y t) *
    hat (log (Y t)-log xi) * phi b t)
  rw [he,F,K,Real.sqrt_div (exp_pos t).le,ratio]
  ring
lemma arm_left_eq (b : ℝ) (ht : t ∈ Icc left center) : arm b (-1) t = signal b t := by
  have h : xi ≤ Y t := by
    unfold Y
    linarith only [(exp_le_exp.mpr ht.2).trans_eq exp_center]
  exact arm_eq_signal b _ ht.1 (ht.2.trans center_le_right) (by
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log xi_pos h))]
    ring)
lemma arm_right_eq (b : ℝ) (ht : t ∈ Icc center right) : arm b 1 t = signal b t := by
  have h : Y t ≤ xi := by
    unfold Y
    linarith only [exp_center.symm.trans_le (exp_le_exp.mpr ht.1)]
  exact arm_eq_signal b _ (left_le_center.trans ht.1) ht.2 (by
    rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log (Y_pos ht.2) h))]
    ring)
end ChenLoghat.WindowWide
end
end

/- WideMassive -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real
def Fint (s t : ℝ) := -(ratio^2*s*H s t^3)/3
def Dint (s t : ℝ) := -ratio^2 * (log (Y t) + (1-s*H s t)/Y t +
  (-(H s t)^2/8 + 3*s*H s t/8 - 5/16) / Y t^2)
variable {s t : ℝ}
lemma Fint_deriv (hs : s^2 = 1) (h : 0 < Y t) :
    HasDerivAt (Fint s) (F s t ^ 2) t := by
  convert ((((H_deriv s h).pow 3).const_mul (ratio^2*s)).neg.div_const 3) using 1
  · rfl
  rw [F,mul_pow,mul_pow,K_sq h]
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> ring
private lemma core_aux {s x y : ℝ} (H : ℝ) (hy : 0 < y)
    (hs : s^2 = 1) (hx : x = 1-y) :
    (H/2-s*x)^2*x/y^3 =
    -(-x/y + ((-(s*(-(s*x)/y)))*y-(1-s*H)*(-x))/y^2 +
      ((-(↑(2:ℕ)*H^(2-1)*(-(s*x)/y))/8+
        3*s*(-(s*x)/y)/8)*y^2-(-H^2/8+3*s*H/8-5/16)*
         (↑(2:ℕ)*y^(2-1)*(-x)))/(y^2)^2) := by
  subst x
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> field_simp <;> ring
set_option maxHeartbeats 500000 in
lemma Dint_deriv (hs : s^2 = 1) (h : 0 < Y t) :
    HasDerivAt (Dint s) (D s t ^ 2) t := by
  have hy := Y_deriv t
  have hh := H_deriv s h
  have h₁ := ((hh.const_mul s).const_sub 1).div hy h.ne'
  have h₂ := (((((hh.pow 2).neg.div_const 8).add
    ((hh.const_mul (3*s)).div_const 8)).sub_const (5/16)).div
      (hy.pow 2) (pow_ne_zero 2 h.ne'))
  convert ((((hy.log h.ne').add h₁).add h₂).const_mul (-ratio^2)) using 1
  · rfl
  rw [D,div_pow,mul_pow,mul_pow,K_sq h]
  have he : exp t = 1-Y t := by unfold Y; ring
  refine Eq.trans ?_ (congrArg (fun v => ratio^2 * v) (core_aux (H s t) h hs he) |>.trans ?_)
  · ring
  · simp only [Pi.pow_apply,Pi.neg_apply,Pi.add_apply]
    ring
end ChenLoghat.WindowWide
end
end

/- WideGain -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real Set MeasureTheory SpectralChen.Intervals.Rows.Ordered
def primitive (b s t : ℝ) :=
  16 * Fint s t + Dint s t + phi b t * dphi b t * F s t ^ 2
def payout (b s t : ℝ) :=
  16 * F s t ^ 2 + D s t ^ 2 + ((dphi b t ^ 2 + phi b t * d2phi b t)* F s t ^ 2 +
    phi b t * dphi b t * (2 * F s t * D s t))
variable {b t s : ℝ}
lemma primitive_deriv (b : ℝ) (hs : s^2 = 1) (ht : t ≤ right) :
    HasDerivAt (primitive b s) (payout b s t) t := by
  have h := Y_pos ht
  have h₁ := ((Fint_deriv hs h).const_mul 16).add (Dint_deriv hs h)
  have h₂ := ((phi_deriv b t).mul (dphi_deriv b t)).mul ((F_deriv s h).pow 2)
  convert h₁.add h₂ using 1
  · rfl
  simp only [payout, Pi.mul_apply, Pi.pow_apply]
  ring
private lemma gain_core {p d u : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : -u ≤ 16*(1-p)) (x y : ℝ) :
    16 * (p*x)^2 + (p*y+d*x)^2 ≤
    16 * x^2 + y^2 + ((d^2+p*u)*x^2+p*d*(2*x*y)) := by
  have h₁ := mul_le_mul_of_nonneg_left hu hp
  have h₂ : 16*p^2 ≤ 16+p*u := by linarith
  have h₃ := pow_le_one₀ hp hp' (n:=2)
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg x),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg y)]
lemma payout_bound (s : ℝ) (hb : 25/12 ≤ b) (ht : t ≤ right) :
    16 * arm b s t ^ 2 + slope b s t ^ 2 ≤ payout b s t := by
  have hb₀ : 0 < b := by linarith only [hb]
  have he := exp_pos t
  have hu : exp t ≤ 1 := by have := Y_lower ht; unfold Y at this; linarith
  obtain ⟨h₁,h₂⟩ := correction_bounds hb he.le hu
  refine gain_core (p:=phi b t) h₁ h₂ ?_ _ _
  unfold phi d2phi Cell.correction
  field_simp
  linarith only [he,pow_pos he 2,pow_pos he 3]
lemma payout_continuous (b s : ℝ) (ht : t ≤ right) : ContinuousAt (payout b s) t := by
  have hy := Y_pos ht
  have hF := (F_deriv s hy).continuousAt
  have hD : ContinuousAt (D s) t :=
    ((continuousAt_const.mul (K_deriv hy).continuousAt).mul
      (((H_deriv s hy).continuousAt.div_const _).sub
        (continuousAt_const.mul continuous_exp.continuousAt))).div
        (Y_deriv t).continuousAt hy.ne'
  have hp := (phi_deriv b t).continuousAt
  have hq := (dphi_deriv b t).continuousAt
  have hr : ContinuousAt (d2phi b) t := by unfold d2phi; fun_prop
  exact ((continuousAt_const.mul (hF.pow 2)).add (hD.pow 2)).add
    ((((hq.pow 2).add (hp.mul hr)).mul (hF.pow 2)).add
      ((hp.mul hq).mul ((continuousAt_const.mul hF).mul hD)))
lemma arm_energy {l r : ℝ} (hs : s^2 = 1) (hb : 25/12 ≤ b) (hl : l ≤ r) (hr : r ≤ right) :
    (∫ t in l..r, 16 * arm b s t ^ 2 + slope b s t ^ 2) ≤
      primitive b s r - primitive b s l := by
  have hc : ContinuousOn (payout b s) (uIcc l r) := by
    rw [uIcc_of_le hl]
    exact fun t ht => (payout_continuous _ _ (ht.2.trans hr)).continuousWithinAt
  have hd : ContinuousOn (fun t => 16 * arm b s t ^ 2 + slope b s t ^ 2) (uIcc l r) := by
    rw [uIcc_of_le hl]
    intro t ht
    have hy := Y_pos (ht.2.trans hr)
    exact (ContinuousAt.add (continuousAt_const.mul
      ((arm_deriv b s hy).continuousAt.pow _)) ((slope_continuous b s hy).pow _)).continuousWithinAt
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=payout b s)
    (fun t ht => primitive_deriv b hs ((uIcc_of_le hl ▸ ht : t ∈ Icc l r).2.trans hr))
    hc.intervalIntegrable]
  exact intervalIntegral.integral_mono_on hl hd.intervalIntegrable hc.intervalIntegrable
    (fun _ ht => payout_bound _ hb (ht.2.trans hr))
end ChenLoghat.WindowWide
end
end

/- WidePrimitives -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real
lemma xi_sq : xi^2 = 3/16 := by
  rw [xi,div_pow,sq_sqrt (by norm_num)]
  norm_num
lemma primitive_total (b : ℝ) :
    primitive b (-1) center - primitive b (-1) left +
    (primitive b 1 right - primitive b 1 center) =
      ratio^2*(16/9+6*a-2*a/xi+32*a^3/3) := by
  unfold primitive Fint Dint F
  simp only [H_left,H_right,H_center,Y_right,Y_left,Y_center,xi_sq]
  rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
    Real.log_one,show log 3 = 2*a by unfold a; ring]
  ring
lemma primitive_budget : ratio^2*(16/9+6*a-2*a/xi+32*a^3/3) ≤ 3 := by
  have ha : a ≤ 0.54931 := by unfold a; linarith only [log_three_lt_d9]
  have hu : 4.618*a ≤ 2*a/xi := by
    rw [le_div_iff₀ xi_pos, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [xi_bounds.2]) a_pos.le
  have hp : 0 ≤ ratio := div_nonneg scale_pos.le a_pos.le
  have hb : 16/9+6*a-2*a/xi+32*a^3/3 ≤
      16/9 + (1.382:ℝ)*0.54931+32*0.54931^3/3 := by
    linarith only [ha,hu,pow_le_pow_left₀ a_pos.le ha 3]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg ratio)).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp ratio_le 2) (by norm_num)).trans (by norm_num)
theorem total_energy {b : ℝ} (hb : 25/12 ≤ b) :
    (∫ t in left..center, 16 * arm b (-1) t ^ 2 + slope b (-1) t ^ 2) +
    (∫ t in center..right, 16 * arm b 1 t ^ 2 + slope b 1 t ^ 2) ≤ 3 := by
  have h₁ := arm_energy (s:=-1) (by norm_num) hb left_le_center center_le_right
  have h₂ := arm_energy (s:=1) (by norm_num) hb center_le_right le_rfl
  exact (add_le_add h₁ h₂).trans ((primitive_total b).trans_le primitive_budget)
end ChenLoghat.WindowWide
end
end

/- WideBeam -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Real ChenLoghat SpectralChen.Intervals.Rows.Ordered
variable {x z : ℝ} {i j C w v k b L R : ℕ}
def roof (k b : ℕ) := (flo k+1)*1024 / (1023-b) + 1
def tick (L R j : ℕ) := ((64-j)*L+j*R)/64
def cost (L R j : ℕ) := min (tick L R j) (tick L R (j+1))
def valid (C L R v k i b : ℕ) :=
  Sharp.shapeOK C (S-Fine.lower (k-i) b) (S-roof (k-i) b) (Fine.lower (k-i) b)
    (lane32 v (16*(k-i)+b)) (cost (lane32 L k) (lane32 R k) (16*i+b))
def Checked (C L R v : ℕ) : Prop :=
  22 ≤ C ∧ ∀ k : Fin 96, 4 ≤ k.val → ∀ i : Fin 4, ∀ b : Fin 16,
    valid C L R v k.val i.val b.val = true
set_option maxHeartbeats 900000 in
lemma upper_ge (hk : k < 128) (hb : b < 16) (hx : 0 < x)
    (hu : 64 * log x ≤ -(k:ℝ) + ((b:ℝ)+1)/16) : x ≤ (roof k b:ℝ)/S := by
  have h₁ : (flo k+1)*1024 < roof k b * (1023-b) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 1023-b)).mp (Nat.lt_succ_self _)
  have he := (Nat.cast_lt (α:=ℝ)).mpr h₁
  push_cast [Nat.cast_sub (by omega : b ≤ 1023)] at he
  have hs := S_pos
  have hp : 0 < 1023 - (b:ℝ) := by
    have : (b:ℝ) < 16 := by exact_mod_cast hb
    linarith
  have h₂ : x * exp (-(((b:ℝ)+1)/1024)) ≤ exp (-((k:ℝ)/64)) := by
    rw [←Real.log_le_log_iff (by positivity) (exp_pos _),
      log_mul hx.ne' (exp_pos _).ne',log_exp,log_exp]
    linarith
  have h₃ := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx.le).trans
    (h₂.trans (flo_le (k:=k) (by omega)).2)
  rw [le_div_iff₀ hs] at h₃ ⊢
  push_cast at h₃
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,h₃]
lemma tick_le (L R : ℕ) (h : j ≤ 64) :
    (tick L R j:ℝ) ≤ ((4 - j/16)*(L:ℝ)+(j/16)*(R:ℝ))/4 := by
  have he := Nat.div_mul_le_self ((64-j)*L+j*R) 64
  have hh := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast [Nat.cast_sub h] at hh
  unfold tick
  linarith only [hh]
lemma cost_le (L R : ℕ) (h : j < 64) (ha : (j:ℝ) ≤ 16*z) (hb : 16*z ≤ j+1) :
    (cost L R j:ℝ) ≤ ((4-z)*(L:ℝ)+z*(R:ℝ))/4 := by
  rcases le_total L R with hh|hh
  · refine le_trans (Nat.cast_le.mpr (min_le_left _ _)) ((tick_le _ _ h.le).trans ?_)
    have hv : (L:ℝ) ≤ R := by exact_mod_cast hh
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ha)]
  · refine le_trans (Nat.cast_le.mpr (min_le_right _ _)) ((tick_le _ _ h).trans ?_)
    have hv : (R:ℝ) ≤ L := by exact_mod_cast hh
    rw [Nat.cast_succ]
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hb)]
lemma slice {z : ℝ} {k : ℕ} (hz : 0 ≤ z) (hu : z ≤ k) (hk : 0 < k) :
    ∃ i : ℕ, i < k ∧ (i:ℝ) ≤ z ∧ z ≤ i+1 := by
  by_cases h : k ≤ ⌊z⌋₊
  · refine ⟨k-1,by omega,?_,?_⟩
    · exact le_trans (Nat.cast_le.mpr (by omega)) (Nat.floor_le hz)
    · rw [Nat.cast_sub hk,Nat.cast_one]
      linarith
  exact ⟨⌊z⌋₊,lt_of_not_ge h,Nat.floor_le hz,(Nat.lt_floor_add_one z).le⟩
lemma shape_bound (hc : 22 ≤ C) (hx : 0 < x) (hx' : x ≤ 1) (hk : k < 128) (hb : b < 16)
    (hl : -(k:ℝ)+b/16 ≤ 64*log x) (hu : 64*log x ≤ -(k:ℝ)+((b:ℝ)+1)/16)
    (h : Sharp.shapeOK C (S-Fine.lower k b) (S-roof k b) (Fine.lower k b) v w = true) :
    x * Sharp.kernel C x ≤ (w:ℝ)/E := by
  have ha := Fine.lower_le (b:=b) hk hx hl
  have he := upper_ge hk hb hx hu
  have hs := S_pos
  have hl' := (div_le_one hs).mp (ha.trans hx')
  refine Sharp.kernel_le hc (Nat.sub_le S _) (Nat.sub_le S _) ?_ ?_ ha h
  · rw [Nat.cast_sub (by exact_mod_cast hl' : Fine.lower k b ≤ S),sub_div,div_self hs.ne']
    linarith
  · by_cases hy : roof k b ≤ S
    · rw [Nat.cast_sub hy,sub_div,div_self hs.ne']
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hy),Nat.cast_zero,zero_div]
    linarith
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideBeam35 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def lo35 : ℕ := 0x80000000b00000000009873b40164a426023ca5fd0321127e04128c100511bd36061f5a87073c21d40868dc4109a65de20af586c70c5743e90dcc90040f56746110f609c012ac7977147aff131662e8db186599911a8489f71cc14a361f1d83ca219afb42243b926827014a8d29ee46a92d04cec43047522033b86adf375ae1823b31b0dc3f400a5d43895a5048114e684cdbda3451ed3e1e574a0efc5cf73d5462fa1eef69587828701887f0774113ae7ed9757186e9ac438f7a6e2198953be0a244793bac938733b78ee1a8c34443c8ebe714cfe93807e4e6c40cfae3ce4366e048f3dedc24c0c4d7506a79d1b88452cb471f8ec3e36578bb711d9eb1d01b26a6db8f8d9a69369c8c4854807c4080286496c6c64ab32bc030e15a4d135a210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def hi35 : ℕ := 0x8fdf80015eaa4802396e0b0320c6800412ebf405122526061fca7d073c9a7e08695dd009a6e8b60af61b470c57e2940dcd39410f57286210f6c90712ad44a9147bd6841663cce118668ac01a8588b71cc257131f1e9f1b219c2591243ccc372702943629efa0ca2d0639823048ce2833b9f84d375c80e93b3362443f41ce20438b309f481337424cddd59c51ef4bdd574c2ed05cf96ea862fc60f4695aca1e701ae87c774381147edbedaf86ec2ce88f7cf3b09897c2aea246fcb1ac960143b7914ba1c3469520cfc4fd7bdd1d38f3eafb2e28f87017c8dec27d8fdadb2de4d5dab37ad0109026c965c49ec1c02e04b901fa39af090312a3ae014e96c392f88815065e7764d926646ad40d4ed1a51c3633d0001a17b3e800000006000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def ln35 : ℕ := 0x3a84b8003566a100304b94002b338d00261e8800210c83001bfd7d0016f1700011e85c000ce23d0007df120002ded500000000000000000000000000000000008c10600086d68a00819fce007c6c2a00773b9b00720e20006ce3b50067bc5700629803005d76b80058587100533d2e004e24e900490fa30043fd56003eee0300df579f00da014900d4ae2000cf5e2300ca114f00c4c7a100bf811600ba3dac00b4fd6000afc02d00aa861400a54f1000a01b1e009aea3b0095bc660090919c0134665e012ef2c3012982690124154f011eab72011944d00113e164010e812c010924260103ca4f00fe73a200f9201d00f3cfc000ee828500e9386a00e3f16d018b48fc0185b74e018028f9017a9df801751648016f91e6016a10d101649303015f187b0159a13601542d30014ebc6701494ed90143e480013e7d5c0139196a01e40c4801de5bb501d8ae9101d304d501cd5e8101c7bb8f01c21c0001bc7fcd01b6e6f501b1517401abbf4801a6306d01a0a4e0019b1c9f019597a7019015f4023ebd8b0238ed3802332069022d5719022791460221ceee021c100b0216549c02109c9e020ae80b020536e301ff892101f9dec401f437c701ee942801e8f3e4029b6a8c02957995028f8c380289a2740283bc41027dd99f0277fa8a02721f00026c46fc0266727b0260a179025ad3f6025509eb024f4358024980380243c08802fa219802f40f1202ee003d02e7f51602e1ed9a02dbe9c702d5e99602cfed0802c9f41802c3fec202be0d0202b81ed702b2343d02ac4d2f02a669ac02a089b0035af1890354bc7b034e8b3903485dbd03423406033c0e0e0335ebd3032fcd500329b28303239b69031d87fd0317783d03116c26030b63b203055ee102ff5dae03bde9c803b7913703b13c8903aaebbb03a49eca039e55b2039810700391ceff038b915e03855788037f21780378ef2c0372c0a2036c95d503666ec203604b6404231a5f041c9d3e0416241c040faef504093dc50402d08803fc673a03f601d803efa05f03e942ca03e2e91703dc934003d6414403cff31e03c9a8cb03c36247048a93f20483f130047d52880476b7f60470217604698f030463009c045c763a0455efdc044f6d7e0448ef19044274ad043bfe3604358baf042f1d140428b26204f467d704ed9e5504e6d90704e017ed04d95b0204d2a23f04cbeda404c53d2a04be90d004b7e89004b1446504aaa44f04a40848049d704d0496dc5a04904c690560a8160559b6aa0552c990054be0c40544fc46053e1c0e0537401805306862052994e80522c5a4051bfa95051533b2050e70fe0507b26f0500f80504fa41bb05cf677805c84ce805c136cb05ba251c05b317d605ac0ef505a50a74059e0a5205970e8805901713058923ef05823519057b4a890574643e056d82350566a4680640b986063974920632342f062af8580623c10a061c8e4306155ffb060e362d060710d905ffeff805f8d38605f1bb8005eaa7e005e398a305dc8dc405d5874206b4b2a806ad41fc06a5d603069e6eb606970c15068fae17068854ba0680fff90679afd10672643c066b1d360663daba065c9cc506556352064e2e5d0646fde3072b68210723ca5c071c316d07149d4d070d0df90705836c06fdfda106f67c9406ef003f06e7889f06e015b106d8a76d06d13dd106c9d8d706c2787a06bb1cb807a4f01d079d23d107955c7e078d9a1e0785dcad077e242607767083076ec1c2076717db075f72cd0757d290075037220748a07c07410e9b0739817b0731f916082161ca0819657808116e4208097c2408018f1907f9a71e07f1c42b07e9e63e07e20d4f07da395d07d26a5f07caa05407c2db3607bb1afe07b35fab07aba93608a0d55a0898a76e08907ec508885b5d08803d2d0878243108701064086801c2085ff8460857f3e9084ff4a80847fa7d084005630838155708302a52082844500923641b091b02f30912a736090a50df0901ffea08f9b45208f16e1008e92d2008e0f17b08d8bb1e08d08a0308c85e2508c0378008b8160b08aff9c708a7e2a909a9288309a09266099801df098f76e80986f17c097e71950975f72f096d8243096512cc095ca8c509544429094be4f109438b19093b369b0932e773092a9d9b0a323e480a29716b0a20aa500a17e8f10a0f2d490a06774f09fdc70109f51c5809ec774f09e3d7df09db3e0409d2a9b809ca1af709c191b809b90df809b08fb20abec26f0ab5bcf00aacbd600aa3c3bb0a9acff80a91e2130a88fa050a8017c90a773b580a6e64ae0a6593c40a5cc8950a54031a0a4b434f0a42892d0a39d4b00b4ed3630b45934a0b3c59500b33256e0b29f79e0b20cfdb0b17ae1e0b0e92600b057c9d0afc6ccf0af362ee0aea5ef50ae160e00ad868a50acf76430ac689b10be291130bd9144c0bcf9dd50bc62daa0bbcc3c20bb360150baa02a20ba0ab5e0b975a460b8e0f520b84ca7a0b7b8bbc0b72530f0b69206e0b5ff3d20b56cd360c7a1cfc0c70615c0c66ac3f0c5cfda00c5355790c49b3c10c4018750c36838d0c2cf5000c236cca0c19eae50c106f490c06f9f10bfd8ad50bf421f20beabf3e0d159a540d0b9d900d01a7850cf7b82f0cedcf870ce3ed850cda12230cd03d590cc66f200cbca7740cb2e64d0ca92ba20c9f776f0c95c9ad0c8c22550c8281610db52e200daaedd00da0b4740d9682050d8c567b0d8231d00d7813fc0d6dfcf80d63ecc00d59e3470d4fe08d0d45e4840d3bef2c0d3200790d2818650d1e36ec0e58ff570e4e78f20e43f9be0e3981b30e2f10c70e24a6f70e1a44380e0fe8820e0593d10dfb461e0df0ff5d0de6bf8b0ddc86a00dd254950dc829630dbe05000f0136ff0ef667dc0eeba0280ee0dfda0ed626ec0ecb75540ec0cb0f0eb6280f0eab8c500ea0f7cb0e966a750e8be44a0e8165420e76ed560e6c7c7b0e6212ae0fae005d0fa2e5aa0f97d2a80f8cc74e0f81c3950f76c7740f6bd2e50f60e5dd0f5600560f4b22450f404ba80f357c720f2ab49f0f1ff4220f153af90f0a891a105f891a10541fdf1048be9b103d6543103213d11026ca3b101b887910104e8210051c520ff9f1da0feecf180fe3b3ff0fd8a08a0fcd94b00fc290690fb793ad11160171110a468810fe93df10f2e96c10e7472810dbad0710d01b0310c4911210b90f2910ad954410a223571096b95d108b5749107ffd171074aabb1069602e11d19c5e11c58c7611b9851c11ad864411a18fe41195a1f61189bc6f117ddf4611720a7111663de9115a79a3114ebd97114309be11375e0c112bba7911201eff12928fde128627731279c7e5126d712b1261233a1254de091248a191123c6dc31230429a122420091218060b120bf49311ffeb9a11f3eb1511e7f2fe11dc034713591520134c5077133f95011332e2b21326398213199967130d02551300744312f3ef2812e772fb12daffb012ce953d12c2339912b5daba12a98a99129d4329142568d6141843f8140b28a813fe16d813f10e8313e40f9a13d71a1213ca2de513bd4b0513b0716813a3a1041396d9cf138a1bbf137d66ca1370bae61364180814f7cb7114ea422914dcc2d014cf4d5614c1e1b514b47fdd14a727c61499d964148c94ae147f5997147228131465001b1457e1a1144acc9d143dc1021430bec815d0817915c28f4e15b4a77615a6c9e21598f68b158b2d62157d6e5d156fb96e15620e8e15546dad1546d6c3153949c4152bc6a3151e4d561510ddd41503780e16afd3ed16a1741716931f011684d49c167694dc16685fb5165a351a164c14ff163dff5a162ff41b1621f3391613fca91606105e15f82e4a15ea566515dc88a11796109717873e031778769e1769ba5c175b0931174c630e173dc7e8172f37b11720b25c171237df1703c82a16f5633116e708e916d8b94816ca743b16bc39bd18838a8e18743fc9186500ae1855cd2f1846a53d183788cd182877ce18197235180a77f417fb88fd17eca54417ddccbb17ceff5717c03d0617b185c117a2d97819789aab1968d1e419591549194964c91939c058192a27e7191a9b66190b1ac818fba5fe18ec3cfc18dcdfb118cd8e1318be481118af0d9e189fdeae1890bb321a75a0151a6553101a5512c01a44df141a34b8011a249d731a148f5e1a048db019f4985e19e4af5619d4d28b19c501ed19b53d6f19a585001995d8931986381b1b7b00d41b6a28df1b595e311b48a0bb1b37f06f1b274d3a1b16b70d1b062dd71af5b18a1ae542141ad4df691ac489751ab4402d1aa4037c1a93d3581a83afb11c892a981c77c07f1c66644c1c5515ee1c43d5541c32a26f1c217d291c1065751bff5b401bee5e7c1bdd6f161bcc8cfd1bbbb8251baaf07a1b9a35ea1b89886b1da093691d8e8f6a1d7c99fc1d6ab3091d58da841d4710571d3554711d23a6bf1d1207301d0075b31ceef2361cdd7ca71ccc14f51cbabb0e1ca96ee21c9830601ec1ba961eaf14531e9c7d541e89f58a1e777cde1e65133e1e52b8931e406cd01e2e2fdf1e1c01ac1e09e2261df7d1391de5ced21dd3dae21dc1f5551db01e181fed29ac1fd9d8171fc6968c1fb364f61fa0433e1f8d31521f7a2f1c1f673c891f5459851f4185fa1f2ec1d71f1c0d041f0967701ef6d1091ee449b71ed1d16c20711e34208482f82097e17220ab39a620c8558020c8558020ac48812098a5a92085132b207190f1205e1ee3204abcf020376b00202429002010f6da1ffdd47c1f3041f51f445fbd1f5876be1f6c87011f8090891f9493581fa88f771fbc84e61fd073ae1fe45bce1ff83d51200c1835201fec842033ba3e2047816b205b420b1de34ce71df82ed61e0d097a1e21dcd71e36a8f31e4b6dd31e602b7c1e74e1f31e89913d1e9e395f1eb2da5e1ec7743f1edc07071ef092bb1f05175f1f1994f91c89819f1c9f33e01cb4de3e1cca80c41ce01b731cf5ae561d0b396c1d20bcc21d3638571d4bac361d61185f1d767cde1d8bd9b21da12ee71db67c7c1dcbc27a1b2211411b38a11c1b4f28721b65a74a1b7c1daa1b928b991ba8f1201bbf4e3f1bd5a3001bebef691c0233811c186f4c1c2ea2d31c44ce1a1c5af1281c710c0419ac193b19c3954519db081419f271b01a09d21f1a21296b1a3877971a4fbcac1a66f8b11a7e2bae1a9555a91aac76a91ac38eb61ada9dd51af1a4101b08a16b1826a0c0183f19021857873c186feb7b188845c518a0961f18b8dc9718d1193218e94bf8190174ee191994231931a99a1949b5591961b76e1979afde19919ead169095c216aa1be816c3972716dd078816f66d13170fc7d5172917d217425d15175b97a81774c794178dece317a7079b17c017c617d91d6e17f2189a180b095514e8c96415037103151e0cbe15389c9f155320b0156d98fb1588058a15a2666b15bcbba615d7054615f14354160b75db16259ce5163fb87c1659c8aa1673cd77132debd81349caae13659c801381615e139d195313b8c46a13d462b213eff434140b79001426f11b14425c95145dbb7914790dd2149453ac14af8d1314caba11115e8768117bb5ab1198d5ac11b5e77d11d2eb2611efe0b7120cc8401229a1ca12466d6512632b21127fdb06129c7d2412b9118b12d5984312f2115b130e7ce20f78fa780f97934d0fb61c770fd496040ff3000510115a8a102fa5a2104de15d106c0dc8108a2af810a838fa10c637dc10e427ae1102087f111fda5f113d9d580d7b707d0d9b92640dbba3010ddba26c0dfb90b00e1b6de30e3b3a160e5af55f0e7a9fca0e9a396c0eb9c2560ed93a9e0ef8a24e0f17f97b0f3740370f5676930b63d9440b85a6b40ba761040bc908490bea9c980c0c1e080c2d8cad0c4ee89c0c7031ea0c9168ad0cb28cf70cd39edf0cf49e780d158bd70d3667100d573033092fde6309537e800977095c099a7f1609bddfc109e12b7d0a04625a0a27847a0a4a91ed0a6d8ad30a906f3c0ab33f480ad5fb080af8a2990b1b360d0b3db57e06dcd63a070275b30727fd7e074d6db40772c677079807e007bd321107e2452108074133082c265d0850f4c20875ac77089a4da008bed85008e34caa0907aac30467b3b1048f85e604b73d9604dedae105065de5052dc6cc055515b3057c4ac205a3661405ca67d205f1501a06181f09063ed4c70665716f068bf52606b2600801ccf1e301f73245022154c8024b599c027540e1029f0ac902c8b77602f24713031bb9ce03450fc7036e492c0397661e03c066c803e94b55041213e3043ac09c00000000000000000000000000000000000000000000000000143a390040662e006c718200985c6300c426fb00efd183011b5c250146c70b0172126c019d3e6d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem checked35 : Checked 35 lo35 hi35 ln35 := by
  unfold Checked
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideBeamWin -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Real ChenLoghat SpectralChen.Intervals.Rows.Ordered
variable {x z b : ℝ} {C k L R v i d : ℕ}
lemma monotone_kernel (hx : 0 ≤ x) (hb : 0 < b) (hC : b ≤ C) :
    WindowWide.kernel b x ≤ Sharp.kernel C x := by
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_left (by unfold Cell.correction; positivity) hb hC) _)
      (shape_nonneg _)
theorem Checked.win (h : Checked C L R v) (hx : 0 < x) (hb : 0 < b) (hC : b ≤ C)
    (hz : 0 ≤ z) (hu : z ≤ 4) (he : 64*log x = (i:ℝ) + z - d) :
    (E:ℝ) * x * WindowWide.kernel b x ≤
      ((4-z)*(lane32 L (d-i):ℝ)+z*(lane32 R (d-i):ℝ))/4 := by
  have ht : 0 ≤ 4-z := by linarith
  by_cases hn : shape (1-x) = 0
  · rw [WindowWide.kernel,hn,zero_mul,mul_zero]
    positivity
  obtain ⟨h₀,h₁⟩ := shape_support hn
  have lo : log (1/4) ≤ log x := log_le_log (by norm_num) (by linarith)
  rw [Real.log_div (by norm_num) (by norm_num),log_one,show (4:ℝ) = 2^2 by norm_num,
    log_pow] at lo
  norm_num at lo
  have hi := Real.log_le_sub_one_of_pos hx
  have h₃ : i+4 ≤ d := by
    exact_mod_cast (show (i:ℝ)+4 ≤ d by linarith)
  have h₄ : d < i+96 := by
    exact_mod_cast (show (d:ℝ)<(i:ℝ)+96 by linarith only [lo,Real.log_two_lt_d9,he,hu])
  obtain ⟨j,hj,hj₀,hj₁⟩ := slice (k:=4) hz (by norm_num;exact hu) (by norm_num)
  obtain ⟨u,hv,hv₀,hv₁⟩ := slice (z:=16*(z-j)) (k:=16)
    (by linarith) (by norm_num; linarith) (by norm_num)
  have hc := h.2 ⟨d-i,by omega⟩ (by simp only; omega) ⟨j,hj⟩ ⟨u,hv⟩
  have hw : (↑(d-i-j:ℕ):ℝ) = (d:ℝ)-i-j := by
    rw [Nat.cast_sub (by omega : j ≤ d-i),Nat.cast_sub (by omega : i ≤ d)]
  have hh := shape_bound h.1 hx (by linarith) (by omega : d-i-j<128) hv
    (by rw [hw]; linarith only [he,hv₀]) (by rw [hw]; linarith only [he,hv₁]) hc
  have hu' := cost_le (lane32 L (d-i)) (lane32 R (d-i)) (z:=z) (by omega : 16*j+u<64)
    (by push_cast;linarith) (by push_cast;linarith)
  have hr := (mul_le_mul_of_nonneg_left (monotone_kernel hx.le hb hC) hx.le).trans hh
  exact (show (E:ℝ)*x*WindowWide.kernel b x = x*WindowWide.kernel b x*E by ring).trans_le
    (((le_div_iff₀ E_pos).mp hr).trans hu')
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideFourier -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open MeasureTheory FourierTransform Real Set
open scoped SchwartzMap ContDiff
variable {f : ℝ → ℂ}
lemma cont_fourier (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h
lemma pair_fourier (hf : Integrable f) (g : 𝓢(ℝ,ℂ)) :
    (∫ x, 𝓕 g x • f x) = ∫ x, g x • 𝓕 f x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ ℝ) continuous_fourierChar continuous_inner g.integrable hf
set_option maxHeartbeats 500000 in
lemma fourier_agrees (h : Integrable f) (h₂ : MemLp f 2) :
    (⇑(𝓕 h₂.toLp : Lp ℂ 2 (volume : Measure ℝ))) =ᵐ[volume] (𝓕 f) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (cont_fourier h).locallyIntegrable
  intro u hu hc
  have hv : HasCompactSupport (Complex.ofRealCLM ∘ u) := hc.comp_left rfl
  have hw : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ u) := by fun_prop
  let g := hv.toSchwartzMap hw
  have hh : (∫ x, g x • (𝓕 h₂.toLp : Lp ℂ 2 (volume : Measure ℝ)) x) = ∫ x, g x • 𝓕 f x := by
    rw [← Lp.toTemperedDistribution_apply,← Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
      ← pair_fourier h]
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx]
  simpa [g] using hh
lemma norm_sq_L2 (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rfl
set_option maxHeartbeats 400000 in
theorem plancherel (h : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun x => ‖𝓕 f x‖ ^ 2) ∧
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have eq (g : Lp ℂ 2 (volume : Measure ℝ)) {l : ℝ → ℂ} (hg : ⇑g =ᵐ[volume] l) :
      (fun x => ‖g x‖ ^ 2) =ᵐ[volume] (fun x => ‖l x‖ ^ 2) := by
    filter_upwards [hg] with x hx
    simp only [hx]
  have hk := eq _ (fourier_agrees h h₂)
  constructor
  · have hh : MemLp (⇑(𝓕 h₂.toLp : Lp ℂ 2 (volume : Measure ℝ))) ↑(2:ℕ) := by simpa using Lp.memLp (𝓕 h₂.toLp : Lp ℂ 2 (volume : Measure ℝ))
    exact (hh.integrable_norm_pow (by norm_num)).congr hk
  rw [← integral_congr_ae hk,← integral_congr_ae (eq _ h₂.coeFn_toLp),
    norm_sq_L2,norm_sq_L2,Lp.norm_fourier_eq]
end ChenLoghat.WindowWide
end
end

/- WideTransform -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open SpectralChen.Intervals.Rows.Ordered FourierTransform Real MeasureTheory
def input (b : ℝ) (t : ℝ) : ℂ := signal b t
def freq (τ : ℝ) : ℝ := -(1/(2*π))*τ
def transform (b : ℝ) (N : ℕ) (τ : ℝ) : ℂ :=
  (N:ℂ) ^ Cell.line τ * 𝓕 (input b) (freq τ)
def wave (b : ℝ) (N n : ℕ) (τ : ℝ) :=
  SpectralChen.Intervals.Fourier.mellin τ n * transform b N τ
end ChenLoghat.WindowWide
end
end

/- WideJoined -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real Set MeasureTheory
structure Joined {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    (g : ℝ → ℝ → E) : Prop where
  cont : ∀ s, ContinuousOn (g s) (Icc left right)
  neg : ∀ t ∈ Ioc left center, f t = g (-1) t
  pos : ∀ t ∈ Ioc center right, f t = g 1 t
  zero : ∀ t, t ≤ left ∨ right < t → f t = 0
variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {g : ℝ → ℝ → E}
lemma Joined.eq (h : Joined f g) :
    f = (Ioc left center).indicator (g (-1)) + (Ioc center right).indicator (g 1) := by
  ext t
  rw [Pi.add_apply]
  rcases le_or_gt t left with hu|hu
  · rw [h.zero t (.inl hu),indicator_of_notMem (show t ∉ Ioc left center from
      fun hh => hu.not_gt hh.1),indicator_of_notMem (show t ∉ Ioc center right from
      fun hh => (hu.trans left_le_center).not_gt hh.1),add_zero]
  rcases le_or_gt t center with hv|hv
  · rw [h.neg t ⟨hu,hv⟩,indicator_of_mem (show t ∈ Ioc left center from ⟨hu,hv⟩),
      indicator_of_notMem (show t ∉ Ioc center right from fun hh => hv.not_gt hh.1),add_zero]
  rcases le_or_gt t right with hw|hw
  · rw [h.pos t ⟨hv,hw⟩,indicator_of_notMem (show t ∉ Ioc left center from
      fun hh => hv.not_ge hh.2),indicator_of_mem (show t ∈ Ioc center right from ⟨hv,hw⟩),zero_add]
  rw [h.zero t (.inr hw),indicator_of_notMem (show t ∉ Ioc left center from
    fun hh => hv.not_ge hh.2),indicator_of_notMem (show t ∉ Ioc center right from
    fun hh => hw.not_ge hh.2),add_zero]
lemma Joined.left_int (h : Joined f g) :
    Integrable ((Ioc left center).indicator (g (-1))) :=
  ((h.cont _).integrableOn_Icc.mono_set
    (show Ioc left center ⊆ Icc left right from fun _ hx => ⟨hx.1.le,hx.2.trans center_le_right⟩)).integrable_indicator measurableSet_Ioc
lemma Joined.right_int (h : Joined f g) :
    Integrable ((Ioc center right).indicator (g 1)) :=
  ((h.cont _).integrableOn_Icc.mono_set
    (show Ioc center right ⊆ Icc left right from fun _ hx => ⟨left_le_center.trans hx.1.le,hx.2⟩)).integrable_indicator measurableSet_Ioc
lemma Joined.integrable (h : Joined f g) : Integrable f := by
  rw [h.eq]
  exact h.left_int.add h.right_int
lemma Joined.l2 (h : Joined f g) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm h.integrable.aestronglyMeasurable]
  have hs : Joined (fun t => ‖f t‖^2) (fun s t => ‖g s t‖^2) := by
    refine ⟨fun s => (h.cont s).norm.pow _,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
    · rw [h.neg t ht]
    · rw [h.pos t ht]
    · simp [h.zero t ht]
  exact hs.integrable
lemma Joined.integral [NormedSpace ℝ E] (h : Joined f g) :
    (∫ t, f t) = (∫ t in left..center, g (-1) t) + ∫ t in center..right, g 1 t := by
  rw [h.eq,integral_add' h.left_int h.right_int,integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le left_le_center,
    intervalIntegral.integral_of_le center_le_right]
def jet (b t : ℝ) : ℂ :=
  if t ≤ left then 0 else if t ≤ center then slope b (-1) t else
    if t ≤ right then slope b 1 t else 0
lemma input_joined (b : ℝ) : Joined (input b) (fun s t => (arm b s t:ℂ)) := by
  refine ⟨fun s t ht => (Complex.continuous_ofReal.continuousAt.comp
    (arm_deriv b s (Y_pos ht.2)).continuousAt).continuousWithinAt,?_,?_,?_⟩
  · exact fun t ht => congrArg Complex.ofReal (arm_left_eq b (Ioc_subset_Icc_self ht)).symm
  · exact fun t ht => congrArg Complex.ofReal (arm_right_eq b (Ioc_subset_Icc_self ht)).symm
  · intro t ht
    rw [input,signal_vanish b (ht.imp_right fun h => h.le),Complex.ofReal_zero]
lemma jet_joined (b : ℝ) : Joined (jet b) (fun s t => (slope b s t:ℂ)) := by
  refine ⟨fun s t ht => (Complex.continuous_ofReal.continuousAt.comp
    (slope_continuous b s (Y_pos ht.2))).continuousWithinAt,?_,?_,?_⟩
  · exact fun t ht => by rw [jet,ite_eq_right ht.1.not_ge,ite_eq_left ht.2]
  · intro t ht
    rw [jet,ite_eq_right (left_le_center.trans_lt ht.1).not_ge,ite_eq_right ht.1.not_ge,
      ite_eq_left ht.2]
  · intro t ht
    rcases ht with h|h
    · rw [jet,ite_eq_left h]
    · simp [jet,h.not_ge,(center_le_right.trans_lt h).not_ge,(left_le_right.trans_lt h).not_ge]
end ChenLoghat.WindowWide
end
end

/- WidePlanes -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open MeasureTheory Set Real FourierTransform
def ik (w : ℝ) : ℂ := ((2*π*w:ℝ):ℂ) * Complex.I
def plane (w v : ℝ) : ℂ := Complex.exp (-ik w * (v:ℂ))
lemma plane_deriv (w v : ℝ) :
    HasDerivAt (plane w) (plane w v * -ik w) v := by
  have h := (((hasDerivAt_id' v).ofReal_comp).const_mul (-ik w)).cexp
  simp only [Complex.ofReal_one,mul_one] at h
  exact h
lemma plane_cont (w : ℝ) : Continuous (plane w) :=
  continuous_iff_continuousAt.mpr (fun x => (plane_deriv w x).continuousAt)
lemma plane_norm (w v : ℝ) : ‖plane w v‖ = 1 := by
  simp [plane,ik,Complex.norm_exp,Complex.mul_re]
lemma plane_fourier (f : ℝ → ℂ) (w : ℝ) :
    (∫ v, plane w v * f v) = 𝓕 f w := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [plane,ik,smul_eq_mul]
  congr 2
  push_cast
  ring
lemma plane_integrable {f : ℝ → ℂ} (h : Integrable f) (w : ℝ) :
    Integrable (fun x => plane w x * f x) := by
  refine h.norm.mono' ((plane_cont w).aestronglyMeasurable.mul h.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul,plane_norm,one_mul]
def mixed (b w s v : ℝ) : ℂ :=
  plane w v * (slope b s v:ℂ) - ik w * (plane w v * (arm b s v:ℂ))
lemma mixed_joined (b w : ℝ) :
    Joined (fun v => plane w v * jet b v - ik w * (plane w v * input b v)) (mixed b w) := by
  have h₁ := jet_joined b
  have h₂ := input_joined b
  have h₃ : ContinuousOn (plane w) (Icc left right) := (plane_cont w).continuousOn
  refine ⟨fun s => (h₃.mul (h₁.cont s)).sub (continuousOn_const.mul (h₃.mul (h₂.cont s))),
    fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · rw [h₁.neg t ht,h₂.neg t ht]
    rfl
  · rw [h₁.pos t ht,h₂.pos t ht]
    rfl
  · rw [h₁.zero t ht,h₂.zero t ht]
    ring
lemma mixed_deriv (b w s : ℝ) {v : ℝ} (h : v ≤ right) :
    HasDerivAt (fun t => plane w t * (arm b s t:ℂ)) (mixed b w s v) v := by
  convert (plane_deriv w v).mul (arm_deriv b s (Y_pos h)).ofReal_comp using 1
  unfold mixed
  ring
lemma mixed_integral (b w s : ℝ) {u v : ℝ} (hu : left ≤ u) (huv : u ≤ v) (hv : v ≤ right) :
    (∫ t in u..v, mixed b w s t) = plane w v * (arm b s v:ℂ) - plane w u * (arm b s u:ℂ) := by
  have hi : uIcc u v ⊆ Icc left right := by
    rw [uIcc_of_le huv]
    exact Icc_subset_Icc hu hv
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ h => mixed_deriv b w s (hi h).2) (((mixed_joined b w).cont s).mono hi).intervalIntegrable
theorem plane_jet (b w : ℝ) : 𝓕 (jet b) w = ik w * 𝓕 (input b) w := by
  have h := (mixed_joined b w).integral
  rw [integral_sub (plane_integrable (jet_joined b).integrable w)
    ((plane_integrable (input_joined b).integrable w).const_mul _),
    integral_const_mul,plane_fourier,plane_fourier,
    mixed_integral _ _ _ le_rfl left_le_center center_le_right,
    mixed_integral _ _ _ left_le_center center_le_right le_rfl,
    arm_left_eq b (show center ∈ Icc left center from ⟨left_le_center,le_rfl⟩),
    arm_left_eq b (show left ∈ Icc left center from ⟨le_rfl,left_le_center⟩),
    arm_right_eq b (show center ∈ Icc center right from ⟨le_rfl,center_le_right⟩),
    arm_right_eq b (show right ∈ Icc center right from ⟨center_le_right,le_rfl⟩),
    signal_vanish b (.inl (le_refl left)),signal_vanish b (.inr (le_refl right))] at h
  exact sub_eq_zero.mp (h.trans (by simp))
end ChenLoghat.WindowWide
end
end

/- WideSpectral -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real MeasureTheory FourierTransform Set
variable {b : ℝ}
lemma weighted_signal (hb : 25/12 ≤ b) :
    (∫ v, 16 * ‖input b v‖^2 + ‖jet b v‖^2) ≤ 3 := by
  have h₁ := input_joined b
  have h₂ := jet_joined b
  have h : Joined (fun v => 16 * ‖input b v‖^2 + ‖jet b v‖^2)
      (fun s v => 16 * ‖(arm b s v:ℂ)‖^2 + ‖(slope b s v:ℂ)‖^2) := by
    refine ⟨fun s => (continuousOn_const.mul ((h₁.cont s).norm.pow _)).add
      ((h₂.cont s).norm.pow _),fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
    · rw [h₁.neg t ht,h₂.neg t ht]
    · rw [h₁.pos t ht,h₂.pos t ht]
    · simp [h₁.zero t ht,h₂.zero t ht]
  rw [h.integral]
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using total_energy hb
def spectrum (b w : ℝ) := (16+(2*π*w)^2) * ‖𝓕 (input b) w‖^2
lemma spectrum_eq (b : ℝ) :
    spectrum b = fun w => 16 * ‖𝓕 (input b) w‖^2 + ‖𝓕 (jet b) w‖^2 := by
  ext w
  rw [plane_jet,norm_mul,ik,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,spectrum]
  ring
theorem spectrum_budget (hb : 25/12 ≤ b) :
    Integrable (spectrum b) ∧ (∫ w, spectrum b w) ≤ 3 := by
  have h₁ := input_joined b
  have h₂ := jet_joined b
  obtain ⟨h₃,h₄⟩ := plancherel h₁.integrable h₁.l2
  obtain ⟨h₅,h₆⟩ := plancherel h₂.integrable h₂.l2
  rw [spectrum_eq]
  refine ⟨(h₃.const_mul _).add h₅,?_⟩
  rw [integral_add (h₃.const_mul _) h₅,integral_const_mul,h₄,h₆]
  have h₇ := (memLp_two_iff_integrable_sq_norm h₁.integrable.aestronglyMeasurable).mp h₁.l2
  have h₈ := (memLp_two_iff_integrable_sq_norm h₂.integrable.aestronglyMeasurable).mp h₂.l2
  have h := weighted_signal hb
  rwa [integral_add (h₇.const_mul _) h₈,integral_const_mul] at h
end ChenLoghat.WindowWide
end
end

/- WideInvert -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real MeasureTheory FourierTransform SpectralChen.Intervals.Rows.Ordered
lemma norm_transform (b : ℝ) {N : ℕ} (hN : 0 < N) (τ : ℝ) :
    ‖transform b N τ‖ = √(N:ℝ) * ‖𝓕 (input b) (freq τ)‖ := by
  rw [transform,norm_mul,Complex.norm_natCast_cpow_of_pos hN,Real.sqrt_eq_rpow]
  simp [Cell.line]
lemma phase {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    (x:ℂ) ^ (-Cell.line τ) = (↑(√x):ℂ)⁻¹ * plane (-log x) (freq τ) := by
  have he : (↑(√x):ℂ) = (x:ℂ) ^ ((↑(1/2:ℝ)):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hx.le]
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [he,← Complex.cpow_neg,Complex.cpow_def_of_ne_zero hx',
    Complex.cpow_def_of_ne_zero hx',← Complex.ofReal_log hx.le,plane,← Complex.exp_add]
  congr 1
  rw [Cell.line,ik,freq]
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  ring
def ret (b x w : ℝ) : ℂ :=
  (↑(√x):ℂ)⁻¹ * (plane (-log x) w * 𝓕 (input b) w)
lemma wave_ret (b : ℝ) {N n : ℕ} (hN : 0<N) (hn : 0<n) :
    wave b N n = fun τ => ret b ((n:ℝ)/N) (freq τ) := by
  ext1 τ
  have hx : 0 < (n:ℝ)/N := by positivity
  have h := phase hx τ
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg n.cast_nonneg N.cast_nonneg,
    Complex.ofReal_natCast,Complex.ofReal_natCast,div_eq_mul_inv,
    ← Complex.cpow_neg,neg_neg] at h
  rw [wave,transform,Cell.mellin_eq,← mul_assoc,h,ret,mul_assoc]
lemma ret_integrable {b : ℝ} (hi : Integrable (𝓕 (input b))) (x : ℝ) :
    Integrable (ret b x) := (plane_integrable hi _).const_mul _
lemma ret_integral {b x : ℝ} (hi : Integrable (𝓕 (input b))) (hx : 0 < x) :
    (∫ w, ret b x w) = (kernel b x:ℂ) := by
  have hc : Continuous (input b) := Complex.continuous_ofReal.comp (signal_continuous b)
  unfold ret
  rw [integral_const_mul,plane_fourier,← Real.fourierInv_eq_fourier_neg,
    hc.fourierInv_fourier_eq (input_joined b).integrable hi]
  rw [input,signal,exp_log hx,Complex.ofReal_mul,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne')]
end ChenLoghat.WindowWide
end
end

/- LoghatFrameBoard -/
section
namespace Second.Frames
noncomputable section
open scoped Classical
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open ChenLoghat.WindowWide
structure Board where
  window : Cell
  origin : ℝ
  endpoint : ℝ
  gain : ℕ → ℝ
  valid : ∀ q, 0 ≤ gain q ∧ gain q ≤ 1
namespace Board
variable (c : Board)
abbrev b := c.window.b
abbrev long := c.window.long
abbrev G := c.window.G
abbrev T5 := c.window.T5
abbrev smooth := c.window.smooth
abbrev transform := ChenLoghat.WindowWide.transform c.b
abbrev wave := ChenLoghat.WindowWide.wave c.b
lemma bpos : 0 < c.b := c.window.bpos
def z := exp c.origin
def Q := ⌊exp c.endpoint⌋₊
def short (N : ℕ) := ChenLoghat.Blend.shortPrimes N c.origin c.endpoint
def sample (N : ℕ) := c.short N ×ˢ (c.long ×ˢ c.long)
def density (N : ℕ) (i : Triple) : ℝ :=
  c.b / 4 * c.gain i.1 * c.G (log i.2.1) * c.G (log i.2.2) *
    kernel c.b ((prod i:ℝ)/N)
def L (N : ℕ) (F : ℕ → ℝ) := ∑ i ∈ c.sample N, c.density N i * F (prod i)
def rawCost (N d : ℕ) :=
  Real.sqrt (SpectralChen.Intervals.Fourier.mass (c.short N) + spacing (c.short N) c.Q / d)
def cost (N d : ℕ) := 2.42 * c.rawCost N d
def small (τ : ℝ) (p : ℕ) := (c.gain p:ℂ)*SpectralChen.Intervals.Fourier.mellin τ p
theorem small_le (τ : ℝ) (p : ℕ) : ‖c.small τ p‖ ≤ 1 / √(p:ℝ) := by
  rw [small,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c.valid p).1]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (c.valid p).2)
  exact (SpectralChen.Intervals.Fourier.mellin_norm τ p).le
theorem short_prime (N q : ℕ) (hq : q ∈ c.short N) : q.Prime :=
  (mem_filter.mp (mem_filter.mp hq).1).2.1
theorem short_odd (hz : 2 ≤ c.z) (N : ℕ) : ∀ q ∈ c.short N, Odd q := by
  intro q hq
  have h : c.z < q := (mem_filter.mp (mem_filter.mp hq).1).2.2
  exact (c.short_prime N q hq).odd_of_ne_two (by intro he; rw [he] at h; norm_num at h;linarith)
theorem short_le (N : ℕ) : ∀ q ∈ c.short N, q ≤ c.Q := by
  intro q hq
  have h : (0:ℝ) < q := by exact_mod_cast (c.short_prime N q hq).pos
  exact Nat.le_floor ((log_le_iff_le_exp h).mp (mem_filter.mp hq).2.1)
theorem density_nonneg (N : ℕ) (i : Triple) : 0 ≤ c.density N i :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by have := c.bpos; positivity)
    (c.valid _).1) (c.window.G_bounds _).1) (c.window.G_bounds _).1)
      (kernel_nonneg c.window.bmin.le _)
theorem density_zero {N : ℕ} (hn : 0 < N) {i : Triple} (hi : N ≤ prod i) :
    c.density N i = 0 := by
  have h : 1 ≤ (prod i:ℝ)/N :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hi)
  have hk : kernel c.b ((prod i:ℝ)/N) = 0 := by
    by_contra hne
    linarith only [h,(kernel_support hne).2]
  rw [density,hk,mul_zero]
theorem expand (N : ℕ) (F : ℕ → ℝ) :
    c.L N F = ∑ q ∈ c.short N, c.gain q *
      ChenLoghat.Blend.flow1 c.window q (ChenLoghat.Blend.shadow c.window N F) := by
  simp only [L,sample,sum_product,ChenLoghat.Blend.flow1,ChenLoghat.Blend.shadow,
    density,Cell.prod,mul_sum,b,G,long]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Board
def maskedWeight (c : Board) (N K : ℕ) (α : ℝ) (i : Triple) : ℝ :=
  if (N-prod i).Coprime K then c.density N i / (α*((N:ℝ)/6)) else 0
end
end Second.Frames
end

/- LoghatFrameMellin -/
section
section
open scoped BigOperators Classical
open Finset Real MeasureTheory
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open DirichletCharacter
variable (c : Board)
structure Response (c : Board) : Prop where
  inversion : ∀ {N n : ℕ}, 0 < N → 0 < n →
    (1 / (2*π) : ℝ) • (∫ τ, c.wave N n τ) =
      (ChenLoghat.WindowWide.kernel c.b ((n:ℝ)/N) : ℂ)
  wave_integrable : ∀ {N n : ℕ}, 0 < N → 0 < n → Integrable (c.wave N n)
  kernel_energy : ∀ {N : ℕ} {C J : ℝ}, 0 < N → 0 ≤ J → 2*J ≤ C →
    Integrable (fun τ => Moment.major C J τ ^ 2 * ‖c.transform N τ‖) ∧
    ((1/(2*π))*∫ τ, Moment.major C J τ ^ 2 * ‖c.transform N τ‖) ≤
      √(N:ℝ)*2.42*Moment.price C J
def complexMass (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ i ∈ c.sample N, (c.density N i : ℂ)*F (prod i)
def complexMultiplier (i : Triple) (F : ℕ → ℂ) : ℂ :=
  (c.gain i.1:ℂ)*(c.G (log i.2.1):ℂ)*(c.G (log i.2.2):ℂ)*F (prod i)
def complexIntegrand (N : ℕ) (F : ℕ → ℂ) (τ : ℝ) : ℂ :=
  ∑ i ∈ c.sample N, complexMultiplier c i F * c.wave N (prod i) τ
private theorem row_pos {N : ℕ} {i : Triple} (hi : i ∈ c.sample N) : 0 < prod i := by
  obtain ⟨hq,h'⟩ := mem_product.mp hi
  obtain ⟨hr,hs⟩ := mem_product.mp h'
  exact Nat.mul_pos (Nat.mul_pos (c.short_prime N _ hq).pos (mem_filter.mp hr).2.1.pos)
    (mem_filter.mp hs).2.1.pos
theorem complex_integrable (law : Response c) {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ) :
    Integrable (complexIntegrand c N F) := by
  refine integrable_finsetSum _ (fun i hi => ?_)
  exact (law.wave_integrable hN (row_pos c hi)).const_mul _
theorem complex_mellin (law : Response c) {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ) :
    complexMass c N F = ((c.b/4:ℝ):ℂ) *
      ((1/(2*π):ℝ) • ∫ τ, complexIntegrand c N F τ) := by
  unfold complexMass complexIntegrand
  rw [integral_finsetSum _ (fun i hi =>
    (law.wave_integrable hN (row_pos c hi)).const_mul (complexMultiplier c i F)),
    smul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [integral_const_mul, ← mul_smul_comm, law.inversion hN (row_pos c hi)]
  unfold Board.density complexMultiplier
  push_cast
  ring
theorem complexIntegrand_char {N d : ℕ} (χ : DirichletCharacter ℂ d) (τ : ℝ) :
    complexIntegrand c N (fun n => χ n) τ =
      twist (c.short N) (c.small τ) χ *
      (twist c.long (c.smooth τ) χ)^2 * c.transform N τ := by
  unfold complexIntegrand complexMultiplier
  simp only [Board.sample, sum_product, twist, sq, sum_mul, mul_sum]
  simp_rw [sum_comm (s := c.long) (t := c.short N)]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  simp only [prod, Board.wave, ChenLoghat.WindowWide.wave, Board.small, Board.smooth, smooth, Board.G, Board.transform, mellin_mul, Nat.cast_mul, map_mul]
  ring
end
end Second.Frames
end
end

/- LoghatFrameExpand -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
set_option maxHeartbeats 2100000 in
def σ (P : List ℕ) := (P.map g).sum
set_option maxHeartbeats 2100000 in
def lin (P : List ℕ) (a : ℝ) (Y : ℕ → ℝ) := (P.map fun p => (a + g p)*Y p).sum
set_option maxHeartbeats 2100000 in
def pairs (F : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | p::P => (P.map (F p)).sum + pairs F P
set_option maxHeartbeats 2100000 in
theorem lin_sub (P : List ℕ) (a b : ℝ) (Y : ℕ → ℝ) :
    lin P (a-b) Y = lin P a Y - b*(P.map Y).sum := by
  induction P with
  | nil => simp [lin]
  | cons p P ih =>
    simp only [lin,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring
set_option maxHeartbeats 2100000 in
lemma pair_step (p : ℕ) (P : List ℕ) (Y : ℕ → ℝ) :
    pairs (fun q r => Y q * Y r) (p::P) =
      Y p * (P.map Y).sum + pairs (fun q r => Y q * Y r) P := by
  rw [pairs]
  congr 1
  induction P with
  | nil => simp
  | cons q P ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
set_option maxHeartbeats 2100000 in
lemma poly_one (P : List ℕ) (f : ℕ → ℝ) : poly 1 (P.map f) = 1 - (P.map f).sum := by
  induction P with
  | nil => simp [poly]
  | cons p P ih => rw [List.map_cons,poly,poly_zero,ih,List.sum_cons];ring
set_option maxHeartbeats 2100000 in
lemma poly_one_sub (P : List ℕ) (Y : ℕ → ℝ) :
    poly 1 (P.map fun p => g p-Y p) = 1-σ P+(P.map Y).sum := by
  rw [poly_one]
  unfold σ
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith only [ih]
set_option maxHeartbeats 2100000 in
theorem translated (P : List ℕ) (Y : ℕ → ℝ) :
    poly 2 (P.map fun p => g p-Y p) =
      main 2 P + lin P (1-σ P) Y + pairs (fun p q => Y p*Y q) P := by
  induction P with
  | nil => simp [poly,main,lin,pairs]
  | cons p P ih =>
    have hs : σ (p::P) = g p + σ P := by simp [σ]
    have he : main 2 (p::P) = main 2 P - g p * (1-σ P) := by
      rw [main,List.map_cons,poly,poly_one]
      rfl
    have hl : lin (p::P) (1-σ (p::P)) Y =
        (1-σ P)*Y p + (lin P (1-σ P) Y - g p*(P.map Y).sum) := by
      rw [←lin_sub,hs,show 1-(g p+σ P) = 1-σ P-g p by ring]
      simp only [lin,List.map_cons,List.sum_cons]
      ring
    rw [List.map_cons,poly,ih,poly_one_sub,pair_step,he,hl]
    ring
set_option maxHeartbeats 2100000 in
theorem price_nonneg (P : List ℕ) (X : ℕ → ℝ)
    (hx : ∀ p ∈ P, 0 ≤ X p ∧ X p ≤ 1) :
    0 ≤ poly 2 (P.map X) := by
  have h := poly_sandwich (P.map X) (by
    intro x h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact hx p hp)
  exact h.1.trans h.2.2.2.1
set_option maxHeartbeats 2100000 in
theorem main_nonneg2 (h : ∀ p ∈ P, 3 ≤ p) : 0 ≤ main 2 P :=
  price_nonneg P g (fun p hp => ⟨(g_pos (h p hp)).1.le,(g_pos (h p hp)).2.le⟩)
end Second.Frames.Window
end
end

/- LoghatFrameGroup -/
section
section
open scoped BigOperators Classical
open Finset Real MeasureTheory
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
variable (c : Board)
theorem weighted_height_source {N d : ℕ} [NeZero d] (hz : 2≤ c.z) (hd : Odd d)
    (τ : ℝ) (R : DirichletCharacter ℂ d→ℝ) (H : ℝ) (hH : 0≤ H)
    (hR : ∀ χ,χ≠1 → ‖twist c.long (c.smooth τ) χ‖^2≤ R χ)
    (hmoment : (∑ χ : DirichletCharacter ℂ d,(R χ)^2)≤ (d.totient:ℝ)*H^2) :
    (∑ χ∈ univ.erase (1:DirichletCharacter ℂ d),‖complexIntegrand c N (fun n=>χ n) τ‖)≤
      (d.totient:ℝ)*c.rawCost N d*(H*‖c.transform N τ‖) := by
  let C:=univ.erase (1:DirichletCharacter ℂ d)
  let P (χ : DirichletCharacter ℂ d):=‖twist (c.short N) (c.small τ) χ‖
  have h1 (χ : DirichletCharacter ℂ d) (hχ : χ∈ C) :
      ‖complexIntegrand c N (fun n=>χ n) τ‖≤ P χ*R χ*‖c.transform N τ‖ := by
    rw [complexIntegrand_char,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR χ (mem_erase.mp hχ).1) (norm_nonneg _)) (norm_nonneg _)
  refine (sum_le_sum h1).trans ?_
  rw [←sum_mul]
  have hs := sum_mul_sq_le_sq_mul_sq C P R
  have hp : (∑ χ∈ C,(P χ)^2)≤ (d.totient:ℝ)*c.rawCost N d^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun _ _ _=>sq_nonneg _)).trans ?_
    have h := second_moment hd (c.short_odd hz N) (c.short_le N)
      (fun p _=>c.small_le τ p)
    unfold Board.rawCost
    have hs : 0≤ spacing (c.short N) c.Q := by
      unfold spacing
      refine mul_nonneg (by norm_num) (sum_nonneg fun p hp=>?_)
      have h1 : (1:ℝ)≤ (c.Q:ℝ)/p := (one_le_div (by exact_mod_cast (c.short_prime N _ hp).pos)).mpr (by exact_mod_cast c.short_le N p hp)
      exact sub_nonneg.mpr ((le_sqrt (by norm_num) (by positivity)).mpr (by simpa using h1))
    have hm : 0≤ SpectralChen.Intervals.Fourier.mass (c.short N) := by unfold SpectralChen.Intervals.Fourier.mass; positivity
    rw [sq_sqrt (add_nonneg hm (div_nonneg hs (Nat.cast_nonneg _)))]
    exact h
  have hr : (∑ χ∈ C,(R χ)^2)≤ (d.totient:ℝ)*H^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun _ _ _=>sq_nonneg _)).trans hmoment
  have hh := mul_le_mul hp hr (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
  have hbound : (∑ χ∈ C,P χ*R χ)≤ (d.totient:ℝ)*c.rawCost N d*H := by
    have he : (∑ χ∈ C,P χ*R χ)^2≤ ((d.totient:ℝ)*c.rawCost N d*H)^2 := hs.trans (hh.trans_eq (by ring))
    exact (Real.le_sqrt_of_sq_le he).trans_eq (Real.sqrt_sq (by unfold Board.rawCost; positivity))
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
theorem weighted_integrated_source (law : Response c) {N d : ℕ} [NeZero d] (hN : 0<N)
    (hz : 2≤ c.z) (hd : Odd d)
    (R : ℝ→DirichletCharacter ℂ d→ℝ) (H : ℝ→ℝ) (hH : ∀ τ,0≤ H τ)
    (hR : ∀ τ χ,χ≠1 → ‖twist c.long (c.smooth τ) χ‖^2≤ R τ χ)
    (hmoment : ∀ τ,(∑ χ : DirichletCharacter ℂ d,(R τ χ)^2)≤ (d.totient:ℝ)*(H τ)^2)
    (hi : Integrable (fun τ=>H τ*‖c.transform N τ‖)) :
    (∑ χ∈ univ.erase (1:DirichletCharacter ℂ d),‖complexMass c N (fun n=>χ n)‖)≤
      c.b/4*(d.totient:ℝ)*c.rawCost N d*((1/(2*π))*∫ τ,H τ*‖c.transform N τ‖) := by
  let C:=univ.erase (1:DirichletCharacter ℂ d)
  have hconst : 0≤ c.b/4*(1/(2*π)) := by have hb:=c.bpos; positivity
  have hh (χ : DirichletCharacter ℂ d) (hχ : χ∈ C) :
      ‖complexMass c N (fun n=>χ n)‖≤ c.b/4*(1/(2*π))*∫ τ,‖complexIntegrand c N (fun n=>χ n) τ‖ := by
    rw [complex_mellin c law hN,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by have:=c.bpos; positivity),norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤ (1/(2*π):ℝ)),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
      (by have:=c.bpos; positivity)
  refine (sum_le_sum hh).trans ?_
  rw [←mul_sum,←integral_finsetSum C (fun χ _=>(complex_integrable c law hN (fun n=>χ n)).norm)]
  have hmajor:=hi.const_mul ((d.totient:ℝ)*c.rawCost N d)
  have hfi : Integrable (fun τ=>∑ χ∈ C,‖complexIntegrand c N (fun n=>χ n) τ‖) :=
    integrable_finsetSum C (fun χ _=>(complex_integrable c law hN (fun n=>χ n)).norm)
  have hu:=integral_mono hfi hmajor (fun τ=>weighted_height_source c hz hd τ (R τ) (H τ) (hH τ) (hR τ) (hmoment τ))
  rw [integral_const_mul] at hu
  exact (mul_le_mul_of_nonneg_left hu hconst).trans_eq (by ring)
def groupedMajor (C J E τ : ℝ) : ℝ := (Moment.major C J τ)^2+E
theorem groupedMajor_nonneg (C J E : ℝ) (hE : 0≤ E) (τ : ℝ) : 0≤ groupedMajor C J E τ := add_nonneg (sq_nonneg _) hE
theorem grouped_energy (law : Response c) {N : ℕ} (hN : 0<N) {C J E : ℝ} (hC : 2*J≤ C) (hJ : 0≤ J) (hE : 0≤ E) :
    Integrable (fun τ=>groupedMajor C J E τ*‖c.transform N τ‖) ∧
    ((1/(2*π))*∫ τ,groupedMajor C J E τ*‖c.transform N τ‖)≤
      √(N:ℝ)*2.42*(Moment.price C J+0.259*E) := by
  have h2:=law.kernel_energy hN hJ hC
  have h3:=law.kernel_energy (C:=1) (J:=0) hN (by norm_num) (by norm_num)
  have h4 : Integrable (fun τ=>‖c.transform N τ‖) := by simpa [Moment.major] using h3.1
  have hsum:=h2.1.add (h4.const_mul E)
  have he : (fun τ=>groupedMajor C J E τ*‖c.transform N τ‖)=
      fun τ=>(Moment.major C J τ)^2*‖c.transform N τ‖+E*‖c.transform N τ‖ := by
    funext τ; unfold groupedMajor; ring
  refine ⟨by rw [he]; exact hsum,?_⟩
  rw [he,integral_add h2.1 (h4.const_mul E),integral_const_mul]
  have h5:=h2.2
  have h6:=h3.2
  simp only [Moment.major,zero_mul,add_zero,one_pow,one_mul,Moment.price,mul_zero,zero_pow (by decide : 2≠0),add_zero] at h6
  have h7:=mul_le_mul_of_nonneg_left h6 hE
  nlinarith only [h5,h7]
theorem grouped_T8_T9 (law : Response c) {N d : ℕ} [NeZero d] (hN : 0<N) (hz : 2≤ c.z) (hd : Odd d)
    {C J E : ℝ} (hC : 2*J≤ C) (hJ : 0≤ J) (hE : 0≤ E)
    (R : ℝ→DirichletCharacter ℂ d→ℝ)
    (hR : ∀ τ χ,χ≠1 → ‖twist c.long (c.smooth τ) χ‖^2≤ R τ χ)
    (hmoment : ∀ τ,(∑ χ : DirichletCharacter ℂ d,(R τ χ)^2)≤ (d.totient:ℝ)*(groupedMajor C J E τ)^2) :
    (∑ χ∈ univ.erase (1:DirichletCharacter ℂ d),‖complexMass c N (fun n=>χ n)‖)≤
      c.b/4*(d.totient:ℝ)*c.cost N d*(√(N:ℝ)*(Moment.price C J+0.259*E)) := by
  have he:=grouped_energy c law hN hC hJ hE
  refine (weighted_integrated_source c law hN hz hd R (groupedMajor C J E)
    (groupedMajor_nonneg C J E hE) hR hmoment he.1).trans ?_
  refine (mul_le_mul_of_nonneg_left he.2 ?_).trans_eq ?_
  · have hb:=c.bpos
    unfold Board.rawCost
    positivity
  unfold Board.cost
  ring
end
end Second.Frames
end
end

/- LoghatFrameActive -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
set_option maxHeartbeats 2100000 in
def factor (N p : ℕ) : ℝ :=
  if p ∣ N then 0 else √((p:ℝ)-2) / ((p:ℝ)-1)
set_option maxHeartbeats 2100000 in
def deviation (N n p : ℕ) := factor N p * localColumn N p n
set_option maxHeartbeats 2100000 in
def dropAt (N n p : ℕ) := g p - deviation N n p
set_option maxHeartbeats 2100000 in
lemma factor_nonneg (N : ℕ) (h : 3 ≤ p) : 0 ≤ factor N p := by
  have hp : (3:ℝ) ≤ p := by exact_mod_cast h
  exact ite_nonneg le_rfl (div_nonneg (sqrt_nonneg _) (by linarith))
set_option maxHeartbeats 2100000 in
lemma drop_eq (h : 3 ≤ p) (hp : ¬ p ∣ N) (hn : n ≤ N) :
    dropAt N n p =
      if p ∣ n then g p else if p ∣ N-n then 1 else 0 := by
  have hh : (3:ℝ) ≤ p := by exact_mod_cast h
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : 0 < (p:ℝ)-2 := by linarith
  have ht : √((p:ℝ)-2) ≠ 0 := (Real.sqrt_pos.mpr h₂).ne'
  rw [dropAt,deviation,factor,ite_eq_right hp,localColumn,g]
  by_cases hm : p ∣ n
  · have hc : ¬ p ∣ N-n := fun h' => hp (by simpa [Nat.sub_add_cancel hn] using dvd_add h' hm)
    simp [hm,hc]
  rw [ite_eq_right hm,ite_eq_right hm]
  split <;> field_simp <;> ring
set_option maxHeartbeats 2100000 in
lemma drop_bounds (h : 3 ≤ p) (hn : n ≤ N) :
    0 ≤ dropAt N n p ∧ dropAt N n p ≤ 1 := by
  have hg : 0 ≤ g p ∧ g p ≤ 1 := ⟨(g_pos h).1.le,(g_pos h).2.le⟩
  by_cases hp : p ∣ N
  · simpa [dropAt,deviation,factor,hp] using hg
  rw [drop_eq h hp hn]
  split_ifs <;> first | exact hg | norm_num
set_option maxHeartbeats 2100000 in
def loss (N p : ℕ) : ℝ :=
  if p ∣ N then 1-g p else 1
set_option maxHeartbeats 2100000 in
def adjust (P : List ℕ) (q : ℕ) : ℝ :=
  if q ∈ P then ((q:ℝ)-1)/((q:ℝ)-2) else 1
set_option maxHeartbeats 2100000 in
def retain (N : ℕ) (P : List ℕ) : ℝ := (P.map (loss N)).prod
set_option maxHeartbeats 2100000 in
lemma loss_pos (N : ℕ) (h : 3 ≤ p) : 0 < loss N p := by
  unfold loss
  split
  · exact sub_pos.mpr (g_pos h).2
  exact one_pos
set_option maxHeartbeats 2100000 in
lemma retain_pos (N : ℕ) (h : ∀ p ∈ P, 3 ≤ p) : 0 < retain N P := by
  unfold retain
  apply List.prod_pos
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact loss_pos N (h p hp)
set_option maxHeartbeats 2100000 in
lemma adjust_live (h : 3 ≤ p) : ((p:ℝ)-1)/((p:ℝ)-2) * (1-g p) = 1 := by
  have hh : (3:ℝ) ≤ p := by exact_mod_cast h
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : (p:ℝ)-2 ≠ 0 := by linarith
  unfold g
  field_simp
  ring
set_option maxHeartbeats 2100000 in
lemma adjust_at_least (h : ∀ p ∈ P, 3 ≤ p) (q : ℕ) : 1 ≤ adjust P q := by
  unfold adjust
  split
  · rename_i hq
    have hp : (3:ℝ) ≤ q := by exact_mod_cast h q hq
    exact (one_le_div (by linarith)).mpr (by linarith)
  exact le_rfl
set_option maxHeartbeats 2100000 in
def markup (N n : ℕ) (P : List ℕ) : ℝ :=
  poly 2 (P.map (dropAt N n))
set_option maxHeartbeats 2100000 in
lemma markup_nonneg (h : ∀ p ∈ P, 3 ≤ p) (hn : n ≤ N) : 0 ≤ markup N n P :=
  price_nonneg P _ (fun p hp => drop_bounds (h p hp) hn)
end Second.Frames.Window
end
end

/- LoghatFrameBase -/
section
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
def level (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
abbrev LocalFamily (s : Finset ℕ) := ∀ p : s, DirichletCharacter ℂ p.val
def toCharacter (s : Finset ℕ) (χ : LocalFamily s) : DirichletCharacter ℂ (level s) :=
  ∏ p : s, DirichletCharacter.changeLevel (dvd_prod_of_mem (fun q => q) p.property) (χ p)
def localEval (s : Finset ℕ) (χ : LocalFamily s) (n : ℕ) : ℂ :=
  ∏ p : s, χ p n
theorem level_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 0 < level s :=
  Nat.pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero)
theorem toCharacter_eval {s : Finset ℕ} (_hs : ∀ p ∈ s, p.Prime)
    (χ : LocalFamily s) (n : ℕ) : toCharacter s χ n = localEval s χ n := by
  by_cases h : n.Coprime (level s)
  · unfold toCharacter localEval
    let f (p : s) : DirichletCharacter ℂ (level s) :=
      DirichletCharacter.changeLevel (dvd_prod_of_mem (fun q => q) p.property) (χ p)
    have hunit : IsUnit (n : ZMod (level s)) := (ZMod.isUnit_iff_coprime _ _).2 h
    have hp (t : Finset s) : (∏ p ∈ t, f p) (n : ZMod (level s)) =
        ∏ p ∈ t, f p (n : ZMod (level s)) := by
      induction t using Finset.induction_on with
      | empty => simp [MulChar.one_apply hunit]
      | insert p t hp ih => rw [prod_insert hp, prod_insert hp, MulChar.mul_apply, ih]
    change (∏ p, f p) (n : ZMod (level s)) = _
    rw [hp]
    apply prod_congr rfl
    intro p hp
    have hdiv : p.val ∣ level s := dvd_prod_of_mem (fun q => q) p.property
    have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd (χ p) hdiv
      (ZMod.unitOfCoprime n h)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hdiv] at hc
    change f p (n : ZMod (level s)) = _
    exact hc
  · have hu : ¬ IsUnit (n : ZMod (level s)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hu]
    unfold level at h
    rw [Nat.coprime_prod_right_iff] at h
    push Not at h
    obtain ⟨p,hp,hcp⟩ := h
    unfold localEval
    symm
    apply prod_eq_zero (mem_univ ⟨p,hp⟩)
    apply MulChar.map_nonunit
    rwa [ZMod.isUnit_iff_coprime]
theorem toCharacter_principal (s : Finset ℕ) :
    toCharacter s (fun _ => 1) = 1 := by
  unfold toCharacter
  apply prod_eq_one
  intro p hp
  exact map_one _
private theorem coprime_erase {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {p : ℕ}
    (hp : p ∈ s) : p.Coprime (level (s.erase p)) := by
  unfold level
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  have hq' := mem_erase.mp hq
  apply (hs p hp).coprime_iff_not_dvd.mpr
  intro hd
  exact hq'.1 ((Nat.prime_dvd_prime_iff_eq (hs p hp) (hs q hq'.2)).mp hd).symm
private theorem isolate_unit {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (p : s) (a : (ZMod p.val)ˣ) :
    ∃ n : ℕ, (n : ZMod p.val) = a ∧
      ∀ q : s, q ≠ p → (n : ZMod q.val) = 1 := by
  let : NeZero p.val := ⟨(hs p.val p.property).ne_zero⟩
  have hcop := coprime_erase hs p.property
  have hmod : (a.val.val : ℕ) ≡ 1 [MOD p.val.gcd (level (s.erase p.val))] := by
    rw [hcop.gcd_eq_one]
    simp [Nat.ModEq, Nat.mod_one]
  obtain ⟨n,hnp,hno⟩ := Nat.chineseRemainder' hmod
  refine ⟨n, ?_, ?_⟩
  · simpa [← ZMod.natCast_eq_natCast_iff] using hnp
  intro q hq
  have hneq : q.val ≠ p.val := fun hh => hq (Subtype.ext hh)
  have hd : q.val ∣ level (s.erase p.val) :=
    dvd_prod_of_mem _ (mem_erase.mpr ⟨hneq,q.property⟩)
  exact (by
    have h' := hno.of_dvd hd
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] at h')
theorem toCharacter_injective {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Function.Injective (toCharacter s) := by
  intro χ ψ h
  funext p
  ext1 a
  obtain ⟨n,hn,hother⟩ := isolate_unit hs p a
  have h' := congrArg (fun χ : DirichletCharacter ℂ (level s) => χ (n : ZMod (level s))) h
  rw [toCharacter_eval hs, toCharacter_eval hs] at h'
  have he (θ : LocalFamily s) :
      localEval s θ n = θ p a := by
    unfold localEval
    rw [prod_eq_single p]
    · rw [hn]
    · intro q hq hneq
      rw [hother q hneq, map_one]
    · simp
  rwa [he χ, he ψ] at h'
theorem card_level {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (level s).totient = ∏ p ∈ s, p.totient := by
  induction s using Finset.induction_on with
  | empty => simp [level]
  | @insert p t hpt ih =>
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hp := hs p (mem_insert_self p t)
    have hc : p.Coprime (level t) := by
      unfold level
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact hp.coprime_iff_not_dvd.mpr (fun hd =>
        hpt ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hd ▸ hq))
    unfold level at *
    rw [prod_insert hpt, prod_insert hpt, Nat.totient_mul hc, ih ht]
theorem card_family {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Fintype.card (LocalFamily s) = Fintype.card (DirichletCharacter ℂ (level s)) := by
  let : NeZero (level s) := ⟨(level_pos hs).ne'⟩
  have he (p : s) : Fintype.card (DirichletCharacter ℂ p.val) = p.val.totient := by
    let : NeZero p.val := ⟨(hs p.val p.property).ne_zero⟩
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [Fintype.card_pi, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  simp only [he]
  rw [prod_coe_sort s Nat.totient, card_level hs]
def completeCharacters {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    LocalFamily s ≃ DirichletCharacter ℂ (level s) :=
  Equiv.ofBijective (toCharacter s) ⟨toCharacter_injective hs,
    (Fintype.bijective_iff_injective_and_card _).2 ⟨toCharacter_injective hs, card_family hs⟩ |>.2⟩
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
def maskAlpha (p : ℕ) (a : ZMod p) : ℝ :=
  if IsUnit a then 1-1/((p:ℝ)-1) else 1
def baseCoeff (p : ℕ) (a : ZMod p) (χ : DirichletCharacter ℂ p) : ℂ :=
  if IsUnit a then (if χ=1 then 1 else 0)-χ a⁻¹/((p:ℂ)-1)
  else if χ=1 then 1 else 0
theorem baseCoeff_principal {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    baseCoeff p a 1 = (maskAlpha p a : ℂ) := by
  unfold baseCoeff maskAlpha
  by_cases ha : IsUnit a
  · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left rfl, MulChar.one_apply ha.inv]
    push_cast
    rfl
  · rw [ite_eq_right ha, ite_eq_right ha]
    norm_num
theorem maskAlpha_nonneg {p : ℕ} (hp : 2 ≤ p) (a : ZMod p) :
    0 ≤ maskAlpha p a := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold maskAlpha
  split_ifs
  · exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  · norm_num
theorem baseCoeff_abs_sum {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (∑ χ : DirichletCharacter ℂ p, ‖baseCoeff p a χ‖) ≤ 2*maskAlpha p a := by
  have hp : 2 ≤ p := (show p.Prime from Fact.out).two_le
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  by_cases ha : IsUnit a
  · have hα : 0 ≤ maskAlpha p a := maskAlpha_nonneg hp a
    rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ p)),
      baseCoeff_principal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
    have hnon (χ : DirichletCharacter ℂ p)
        (hχ : χ ∈ univ.erase (1 : DirichletCharacter ℂ p)) :
        ‖baseCoeff p a χ‖ = 1/((p:ℝ)-1) := by
      have hχ' := (mem_erase.mp hχ).1
      rw [baseCoeff, ite_eq_left ha, ite_eq_right hχ', zero_sub, norm_neg, norm_div,
        character_norm_unit p χ _ ha.inv]
      rw [← Complex.ofReal_natCast, show (1:ℂ) = ((1:ℝ):ℂ) by norm_num,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [sum_congr rfl hnon, sum_const, nsmul_eq_mul]
    have hcard : Fintype.card (DirichletCharacter ℂ p) = p-1 := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
        Nat.totient_prime Fact.out]
    rw [card_erase_of_mem (mem_univ _), card_univ, hcard]
    have hcast : (((p-1-1 : ℕ)) : ℝ) = (p:ℝ)-2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
      ring
    rw [hcast, maskAlpha, ite_eq_left ha]
    have he : (p:ℝ)-1 ≠ 0 := by linarith
    field_simp [he]
    ring_nf
    exact le_rfl
  · unfold baseCoeff maskAlpha
    simp only [ite_eq_right ha]
    norm_num [apply_ite]
theorem local_mask_expansion {p : ℕ} [Fact p.Prime] (a x : ZMod p) (hx : IsUnit x) :
    (if a=x then 0 else 1 : ℂ) =
      ∑ χ : DirichletCharacter ℂ p, baseCoeff p a χ * χ x := by
  by_cases ha : IsUnit a
  · have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha x
    have hp : 2 ≤ p := (show p.Prime from Fact.out).two_le
    have htot : (p.totient : ℂ) = (p:ℂ)-1 := by
      rw [Nat.totient_prime Fact.out]
      exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
    have hden : (p:ℂ)-1 ≠ 0 := by
      exact_mod_cast (show (p:ℝ)-1 ≠ 0 by
        have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
        linarith)
    rw [htot] at hs
    have hh (χ : DirichletCharacter ℂ p) :
        baseCoeff p a χ * χ x = (if χ=1 then 1 else 0)*χ x -
          (χ a⁻¹ * χ x)/((p:ℂ)-1) := by
      rw [baseCoeff, ite_eq_left ha]
      ring
    rw [sum_congr rfl (fun χ _ => hh χ), sum_sub_distrib, ← sum_div, hs]
    have hone : (∑ χ : DirichletCharacter ℂ p, (if χ=1 then 1 else 0)*χ x) =
      (1 : DirichletCharacter ℂ p) x := by simp
    rw [hone, MulChar.one_apply hx]
    split_ifs <;> simp [hden]
  · have he : a ≠ x := fun h => ha (h.symm ▸ hx)
    rw [ite_eq_right he]
    simp_rw [baseCoeff, ite_eq_right ha]
    simp [MulChar.one_apply hx]
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
def baseAlpha (s : Finset ℕ) (N : ℕ) : ℝ :=
  ∏ p ∈ s, maskAlpha p N
def baseTensorCoeff (s : Finset ℕ) (N : ℕ) (ψ : LocalFamily s) : ℂ :=
  ∏ p : s, baseCoeff p.val N (ψ p)
def baseMask (s : Finset ℕ) (N n : ℕ) : ℝ :=
  if (N-n).Coprime (level s) then 1 else 0
theorem baseAlpha_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (N : ℕ) :
    0 ≤ baseAlpha s N := prod_nonneg fun p hp => maskAlpha_nonneg (hs p hp).two_le _
theorem baseTensorCoeff_principal {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (N : ℕ) :
    baseTensorCoeff s N (fun _ => 1) = (baseAlpha s N : ℂ) := by
  unfold baseTensorCoeff baseAlpha
  rw [Complex.ofReal_prod, ← prod_coe_sort s (fun p : ℕ => (maskAlpha p N : ℂ))]
  apply prod_congr rfl
  intro p hp
  let : Fact p.val.Prime := ⟨hs p.val p.property⟩
  exact baseCoeff_principal (N : ZMod p.val)
theorem baseTensorCoeff_abs_sum {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (N : ℕ) :
    (∑ ψ : LocalFamily s, ‖baseTensorCoeff s N ψ‖) ≤ 2^s.card*baseAlpha s N := by
  unfold baseTensorCoeff baseAlpha
  simp only [norm_prod]
  rw [← Fintype.prod_sum (fun (p : s) (χ : DirichletCharacter ℂ p.val) =>
    ‖baseCoeff p.val N χ‖)]
  have hh := prod_le_prod₀ (s := (univ : Finset s))
    (f := fun p => ∑ χ : DirichletCharacter ℂ p.val, ‖baseCoeff p.val N χ‖)
    (g := fun p => 2*maskAlpha p.val N)
    (fun p _ => sum_nonneg fun χ _ => norm_nonneg _)
    (fun p _ => by
      let : Fact p.val.Prime := ⟨hs p.val p.property⟩
      exact baseCoeff_abs_sum (N : ZMod p.val))
  refine hh.trans_eq ?_
  rw [prod_coe_sort s (fun p : ℕ => 2*maskAlpha p N), prod_mul_distrib, prod_const]
theorem baseTensor_expansion {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {N n : ℕ}
    (hn : n ≤ N) (hunit : n.Coprime (level s)) :
    (baseMask s N n : ℂ) = ∑ ψ : LocalFamily s, baseTensorCoeff s N ψ * localEval s ψ n := by
  have hcop : (N-n).Coprime (level s) ↔ ∀ p ∈ s, ¬ p ∣ N-n := by
    unfold level
    rw [Nat.coprime_prod_right_iff]
    exact ⟨fun h p hp => (hs p hp).coprime_iff_not_dvd.mp (h p hp).symm,
      fun h p hp => ((hs p hp).coprime_iff_not_dvd.mpr (h p hp)).symm⟩
  have hlocal (p : ℕ) : (N : ZMod p) = n ↔ p ∣ N-n := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => (Nat.modEq_iff_dvd' hn).1 h.symm, fun h => ((Nat.modEq_iff_dvd' hn).2 h).symm⟩
  have he : (baseMask s N n : ℂ) =
      ∏ p : s, (if (N : ZMod p.val) = n then 0 else 1 : ℂ) := by
    unfold baseMask
    by_cases h : (N-n).Coprime (level s)
    · rw [ite_eq_left h]
      push_cast
      symm
      exact prod_eq_one fun p _ => ite_eq_right (fun he => hcop.mp h p.val p.property ((hlocal p.val).mp he))
    · rw [ite_eq_right h]
      push_cast
      have hh := mt hcop.mpr h
      push Not at hh
      obtain ⟨p,hp,hdiv⟩ := hh
      symm
      exact prod_eq_zero (mem_univ ⟨p,hp⟩) (ite_eq_left ((hlocal p).mpr hdiv))
  rw [he]
  unfold baseTensorCoeff localEval
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : s) (χ : DirichletCharacter ℂ p.val) =>
    baseCoeff p.val N χ * χ n)]
  apply prod_congr rfl
  intro p hp
  let : Fact p.val.Prime := ⟨hs p.val p.property⟩
  have hu : IsUnit (n : ZMod p.val) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hunit.of_dvd_right (dvd_prod_of_mem (fun p => p) p.property)
  exact local_mask_expansion (N : ZMod p.val) (n : ZMod p.val) hu
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
variable {ι : Type*} (rows : Finset ι) (w : ι → ℝ) (n : ι → ℕ)
def spectralMoment (d e : Finset ℕ) (χ : Family d e) : ℂ :=
  ∑ x ∈ rows, (w x : ℂ) * tensorEval d e χ (n x)
def principalMass (d : Finset ℕ) : ℝ :=
  ∑ x ∈ rows, if ∀ p ∈ d, ¬ p ∣ n x then w x else 0
theorem principalMass_le (d : Finset ℕ) (hw : ∀ x ∈ rows, 0 ≤ w x) :
    principalMass rows w n d ≤ ∑ x ∈ rows, w x := by
  exact sum_le_sum fun x hx => by split_ifs <;> simp [hw x hx]
theorem tensor_principal_eval {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U) (m : ℕ) :
    tensorEval d e (tensorPrincipal d e) m =
      if ∀ p ∈ d ∪ e, ¬ p ∣ m then 1 else 0 := by
  unfold tensorEval tensorPrincipal
  by_cases ha : ∀ p ∈ d ∪ e, ¬ p ∣ m
  · rw [ite_eq_left ha]
    apply prod_eq_one
    intro p hp
    have hp' : p.val.Prime := by
      rcases mem_union.mp p.property with h|h
      · exact (prime_mem_label hd h).1
      · exact (prime_mem_label he h).1
    apply MulChar.one_apply
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp'.coprime_iff_not_dvd]
    exact ha p.val p.property
  · rw [ite_eq_right ha]
    push Not at ha
    obtain ⟨p,hp,hdiv⟩ := ha
    have hp' : p.Prime := by
      rcases mem_union.mp hp with h|h
      · exact (prime_mem_label hd h).1
      · exact (prime_mem_label he h).1
    refine prod_eq_zero (mem_univ ⟨p,hp⟩) ?_
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp'.coprime_iff_not_dvd]
    exact not_not_intro hdiv
theorem gram_spectral_expansion {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U)
    (hn : ∀ x ∈ rows, w x ≠ 0 → n x ≤ N) :
    (gram rows w (fun d x => column N d (n x)) d e : ℂ) =
      ∑ χ : Family d e, tensorCoeff d e N χ * spectralMoment rows w n d e χ := by
  unfold gram spectralMoment
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  by_cases hzero : w x=0
  · simp [hzero]
  · rw [mul_assoc, ← Complex.ofReal_mul, tensor_expansion hd he (hn x hx hzero), mul_sum]
    apply sum_congr rfl
    intro χ _
    ring
theorem principal_term {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U) :
    tensorCoeff d e N (tensorPrincipal d e) *
      spectralMoment rows w n d e (tensorPrincipal d e) =
        ((if d=e then principalMass rows w n d else 0 : ℝ):ℂ) := by
  rw [tensor_principal_coeff]
  by_cases h : d=e
  · subst e
    simp only [ite_true, one_mul]
    unfold spectralMoment principalMass
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro x hx
    rw [tensor_principal_eval hd hd]
    simp only [union_self]
    split_ifs <;> simp
  · simp [h]
theorem gram_nonprincipal_bound {K N U : ℕ} {d e : Finset ℕ}
    (hd : d ∈ labels K N U) (he : e ∈ labels K N U)
    (hn : ∀ x ∈ rows, w x ≠ 0 → n x ≤ N) :
    |gram rows w (fun d x => column N d (n x)) d e -
      (if d=e then principalMass rows w n d else 0)| ≤
      singleWeight d e *
      ∑ χ ∈ univ.erase (tensorPrincipal d e), ‖spectralMoment rows w n d e χ‖ := by
  have h := gram_spectral_expansion rows w n hd he hn
  rw [← sum_erase_add _ _ (mem_univ (tensorPrincipal d e)),
    principal_term rows w n hd he] at h
  have hh : ((gram rows w (fun d x => column N d (n x)) d e -
      (if d=e then principalMass rows w n d else 0) : ℝ):ℂ) =
        ∑ χ ∈ univ.erase (tensorPrincipal d e),
          tensorCoeff d e N χ * spectralMoment rows w n d e χ := by
    rw [Complex.ofReal_sub, h, add_sub_cancel_right]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hh]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun χ hχ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (tensorCoeff_norm hd he χ) (norm_nonneg _)
end
end Second.Frames
end
end

/- LoghatFramePair -/
section
section
open scoped BigOperators Classical
open Finset Real MeasureTheory
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SpectralChen.Intervals.Rows.Quadratic.Local
open DirichletCharacter
variable (c : Cell) {k d N : ℕ}
theorem tensor_eval (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ d)
    (n : ℕ) : tensor ψ χ n = ψ n * χ n := by
  by_cases hn : n.Coprime (k*d)
  · rw [tensor, MulChar.mul_apply, Rectangle.changeLevel_unit _ _ hn,
      Rectangle.changeLevel_unit _ _ hn]
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hn)]
    by_cases hk : n.Coprime k
    · have hd : ¬ n.Coprime d := fun h => hn (Nat.coprime_mul_iff_right.mpr ⟨hk,h⟩)
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hd), mul_zero]
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hk), zero_mul]
theorem nonprincipal_pair [NeZero k] [NeZero d] (hkd : k.Coprime d)
    (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ d)
    (h : ψ ≠ 1 ∨ χ ≠ 1) : tensor ψ χ ≠ 1 := by
  rcases h with hψ|hχ
  · exact tensor_ne_one hkd hψ χ
  · by_cases hψ : ψ=1
    · subst ψ
      unfold tensor
      simpa [changeLevel_eq_one_iff] using hχ
    · exact tensor_ne_one hkd hψ χ
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset DirichletCharacter
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Quadratic.Local (tensor tensor_ne_one)
variable {k l : ℕ} [NeZero k] [NeZero l]
omit [NeZero k] [NeZero l] in
theorem tensor_mul_pair (a b : DirichletCharacter ℂ k) (c d : DirichletCharacter ℂ l) :
    tensor (a*b) (c*d)=tensor a c*tensor b d := by
  unfold tensor
  simp only [map_mul]
  exact mul_mul_mul_comm _ _ _ _
omit [NeZero k] [NeZero l] in
theorem tensor_inv_pair (a : DirichletCharacter ℂ k) (b : DirichletCharacter ℂ l) :
    tensor a⁻¹ b⁻¹=(tensor a b)⁻¹ := by
  unfold tensor
  simp only [map_inv,mul_inv_rev]
  exact mul_comm _ _
omit [NeZero k] [NeZero l] in
theorem tensor_pair_one : tensor (1:DirichletCharacter ℂ k) (1:DirichletCharacter ℂ l)=1 := by
  simp [tensor]
theorem tensor_eq_one_iff (h : k.Coprime l) (a : DirichletCharacter ℂ k) (b : DirichletCharacter ℂ l) :
    tensor a b=1 ↔ a=1 ∧ b=1 := by
  constructor
  · intro he
    constructor
    · by_contra! ha
      exact tensor_ne_one h ha b he
    · by_contra! hb
      exact nonprincipal_pair h a b (Or.inr hb) he
  · rintro ⟨rfl,rfl⟩
    exact tensor_pair_one
theorem tensor_pair_injective (h : k.Coprime l) :
    Function.Injective (fun x : DirichletCharacter ℂ k × DirichletCharacter ℂ l => tensor x.1 x.2) := by
  rintro ⟨a,c⟩ ⟨b,d⟩ he
  have h1 : tensor (a*b⁻¹) (c*d⁻¹)=1 := by
    rw [tensor_mul_pair,tensor_inv_pair]
    change tensor a c=tensor b d at he
    rw [he,mul_inv_cancel]
  obtain ⟨h2,h3⟩:=(tensor_eq_one_iff h _ _).mp h1
  exact Prod.ext (mul_inv_eq_one.mp h2) (mul_inv_eq_one.mp h3)
variable [NeZero (k*l)]
def pairCharacters (h : k.Coprime l) :
    DirichletCharacter ℂ k × DirichletCharacter ℂ l ≃ DirichletCharacter ℂ (k*l) :=
  Equiv.ofBijective _ ⟨tensor_pair_injective h, (Fintype.bijective_iff_injective_and_card _).2
    ⟨tensor_pair_injective h,by
      rw [Fintype.card_prod,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,
        ←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,Nat.totient_mul h]⟩ |>.2⟩
theorem pairCharacters_apply (h : k.Coprime l) (a : DirichletCharacter ℂ k) (b : DirichletCharacter ℂ l) :
    pairCharacters h (a,b)=tensor a b := rfl
theorem complete_pair_sum (h : k.Coprime l) (F : DirichletCharacter ℂ (k*l)→ℝ) :
    (∑ a : DirichletCharacter ℂ k,∑ b : DirichletCharacter ℂ l,F (tensor a b))=∑ χ,F χ := by
  calc
    _ = ∑ p∈(univ : Finset (DirichletCharacter ℂ k))×ˢ(univ : Finset (DirichletCharacter ℂ l)),F (tensor p.1 p.2) := (sum_product _ _ _).symm
    _ = _ := by
      rw [univ_product_univ]
      exact Equiv.sum_comp (pairCharacters h) F
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
variable (c : Cell)
theorem union_primes {s d e : Finset ℕ} {N U : ℕ}
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U) :
    ∀ p ∈ d ∪ e, p.Prime := by
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact (prime_mem_label hd hp).1
  · exact (prime_mem_label he hp).1
theorem union_level_coprime {s d e : Finset ℕ} {N U : ℕ}
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U) :
    (level s).Coprime (level (d ∪ e)) := by
  unfold level
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  have hpr : p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ level s * N ∧ p ≤ U := by
    rcases mem_union.mp hp with hp|hp
    · exact prime_mem_label hd hp
    · exact prime_mem_label he hp
  exact (hpr.1.coprime_iff_not_dvd.mpr
    (fun h => hpr.2.2.1 (dvd_mul_of_dvd_left h N))).symm
theorem union_level_odd {s d e : Finset ℕ} {N U : ℕ}
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U) :
    Odd (level (d ∪ e)) := by
  unfold level
  apply Finset.prod_induction _ Odd
  · exact fun _ _ ha hb => ha.mul hb
  · exact odd_one
  intro p hp
  have hpr : p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ level s * N ∧ p ≤ U := by
    rcases mem_union.mp hp with hp|hp
    · exact prime_mem_label hd hp
    · exact prime_mem_label he hp
  exact hpr.1.odd_of_ne_two (by omega)
theorem toCharacter_eq_one {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (ψ : LocalFamily s) : toCharacter s ψ = 1 ↔ ψ = (fun _ => 1) := by
  constructor
  · intro h
    exact toCharacter_injective hs (h.trans (toCharacter_principal s).symm)
  · rintro rfl
    exact toCharacter_principal s
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset Real DirichletCharacter
namespace Second.Frames
noncomputable section
def activeConductor (s : Finset ℕ) (ψ : LocalFamily s) : ℕ :=
  ∏ p : s,if ψ p=1 then 1 else p.val
theorem conductor_prod_dvd {m : ℕ} [NeZero m] {ι : Type*} (S : Finset ι)
    (χ : ι→DirichletCharacter ℂ m) (f : ι→ℕ) (hf : ∀ i∈S,(χ i).conductor∣f i) :
    (∏ i∈S,χ i).conductor∣∏ i∈S,f i := by
  induction S using Finset.induction_on with
  | empty => simp [conductor_one]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    refine (conductor_mul_dvd_lcm_conductor (χ i) (∏ j∈S,χ j)).trans (Nat.lcm_dvd ?_ ?_)
    · exact dvd_mul_of_dvd_left (hf i (mem_insert_self _ _)) _
    · exact dvd_mul_of_dvd_right (ih (fun j hj=>hf j (mem_insert_of_mem hj))) _
theorem activeConductor_pos {s : Finset ℕ} (hs : ∀ p∈s,p.Prime) (ψ : LocalFamily s) :
    0<activeConductor s ψ := by
  unfold activeConductor
  exact Nat.pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p _=>by
    split_ifs
    · decide
    · exact (hs p.val p.property).ne_zero)
theorem toCharacter_conductor_dvd {s : Finset ℕ} (hs : ∀ p∈s,p.Prime) (ψ : LocalFamily s) :
    (toCharacter s ψ).conductor∣activeConductor s ψ := by
  let : NeZero (level s) := ⟨(level_pos hs).ne'⟩
  unfold toCharacter activeConductor
  apply conductor_prod_dvd
  intro p hp
  let : NeZero p.val := ⟨(hs p.val p.property).ne_zero⟩
  change (changeLevel (show p.val∣level s from dvd_prod_of_mem (fun q=>q) p.property) (ψ p)).conductor∣ _
  rw [conductor_changeLevel]
  by_cases h : ψ p=1
  · rw [ite_eq_left h,h]
    simp [conductor_one]
  · rw [ite_eq_right h]
    exact (ψ p).conductor_dvd_level
theorem toCharacter_conductor_le {s : Finset ℕ} (hs : ∀ p∈s,p.Prime) (ψ : LocalFamily s) :
    (toCharacter s ψ).conductor≤activeConductor s ψ :=
  Nat.le_of_dvd (activeConductor_pos hs ψ) (toCharacter_conductor_dvd hs ψ)
theorem activeConductor_dvd {s : Finset ℕ} (ψ : LocalFamily s) : activeConductor s ψ∣level s := by
  unfold activeConductor level
  rw [←prod_coe_sort s (fun p : ℕ=>p)]
  apply prod_dvd_prod_of_dvd
  intro p hp
  split_ifs <;> simp
theorem lift_conductor_dvd {k l : ℕ} [NeZero (k*l)] (ψ : DirichletCharacter ℂ k)
    (χ : DirichletCharacter ℂ l) (f : ℕ) (hf : ψ.conductor∣f) :
    (changeLevel (dvd_mul_right k l) ψ*changeLevel (dvd_mul_left l k) χ).conductor∣f*l := by
  refine (conductor_mul_dvd_lcm_conductor _ _).trans (Nat.lcm_dvd ?_ ?_)
  · rw [conductor_changeLevel]
    exact dvd_mul_of_dvd_left hf l
  · rw [conductor_changeLevel]
    exact dvd_mul_of_dvd_right χ.conductor_dvd_level f
end
end Second.Frames
end
end

/- LoghatFrameScale -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Resolvent
open SpectralChen.Intervals.Rows
open ChenLoghat.Wide.Mixed (prob_mul)
variable {I K J : List ℕ} {z : ℝ}
set_option maxHeartbeats 2100000 in
lemma alpha_prob (N : ℕ) (hd : K.Nodup) (hk : ∀ p ∈ K, p.Prime) :
    baseAlpha K.toFinset N = prob N K := by
  induction K with
  | nil => simp [baseAlpha,prob,independent,prefixMask]
  | cons p K ih =>
    have hp := hk p (by simp)
    have hn : p ∉ K.toFinset := by simpa using (List.nodup_cons.mp hd).1
    rw [prob_cons hd,←ih (List.nodup_cons.mp hd).2 (fun _ h => hk _ (by simp [h]))]
    unfold baseAlpha
    rw [List.toFinset_cons,prod_insert hn,maskAlpha]
    have hu : IsUnit (N:ZMod p) ↔ ¬ p ∣ N := by
      rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    by_cases h : p ∣ N <;> simp [hu,h,g]
set_option maxHeartbeats 2100000 in
lemma prob_retain (N : ℕ) (hd : I.Nodup) : prob N I * retain N I = v I := by
  induction I with
  | nil => simp [prob,independent,prefixMask,retain,v]
  | cons p I ih =>
    have hr : retain N (p::I) = loss N p * retain N I := by simp [retain]
    rw [prob_cons hd,hr,v,←ih (List.nodup_cons.mp hd).2]
    by_cases h : p ∣ N <;> simp [h,loss] <;> ring
set_option maxHeartbeats 2100000 in
theorem unscale (N : ℕ) (J : List ℕ) (h : ChenLoghat.Wide.Frame z (I ++ K)) :
    baseAlpha K.toFinset N * v I * retain N J = V N z * retain N (J++I) := by
  obtain ⟨hi,hk,_⟩ := List.nodup_append.mp h.nodup
  have hK : ∀ p ∈ K, p.Prime :=
    fun p hp => ((h.exact_mask p).mp (List.mem_append_right I hp)).1
  have hr : retain N (J++I) = retain N J * retain N I := by simp [retain]
  rw [alpha_prob N hk hK,← h.full,prob_mul _ h.nodup,hr,← prob_retain N hi]
  ring
end Second.Frames.Window
end
end

/- LoghatFrameKeep -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
variable {r t : ℕ}
set_option maxHeartbeats 2100000 in
private lemma paid_once (P : List ℕ) (hd : P.Nodup) (h3 : ∀ p ∈ P, 3 ≤ p)
    (hn : n ≤ N) (hu : ¬ q ∣ N) (hq : q ∣ n)
    (hp : ∀ p ∈ P, p ≠ q → ¬ p ∣ n) (hf : ∀ p ∈ P, ¬ p ∣ N-n) :
    retain N P = adjust P q *
      ((P.map (dropAt N n)).map (fun y => 1-y)).prod := by
  induction P with
  | nil => simp [retain,adjust]
  | cons p P ih =>
    obtain ⟨hm,hd⟩ := List.nodup_cons.mp hd
    have h₁ := h3 p (by simp)
    have he := ih hd (fun u h => h3 u (by simp [h]))
      (fun u h => hp u (by simp [h])) (fun u h => hf u (by simp [h]))
    have hr : retain N (p::P) = loss N p * retain N P := by simp [retain]
    rw [hr,he,List.map_cons,List.map_cons,List.prod_cons]
    by_cases eq : p = q
    · subst p
      rw [drop_eq h₁ hu hn,ite_eq_left hq]
      have h' := adjust_live h₁
      simp only [loss,adjust,List.mem_cons,eq_self,true_or,ite_true,
        ite_eq_right hm,ite_eq_right hu,one_mul,←mul_assoc,h']
    have ha : adjust (p::P) q = adjust P q := by simp [adjust,Ne.symm eq]
    have hl : 1 - dropAt N n p = loss N p := by
      by_cases hm : p ∣ N
      · simp [dropAt,deviation,factor,loss,hm]
      rw [drop_eq h₁ hm hn,ite_eq_right (hp p (by simp) eq),
        ite_eq_right (hf p (by simp)),loss,ite_eq_right hm,sub_zero]
    rw [ha,hl]
    ring
set_option maxHeartbeats 2100000 in
theorem retained_bound (hd : P.Nodup) (h3 : ∀ p ∈ P, 3 ≤ p)
    (hn : n ≤ N) (hu : ¬ q ∣ N) (hq : q ∣ n)
    (hp : ∀ p ∈ P, p ≠ q → ¬ p ∣ n) (hf : ∀ p ∈ P, ¬ p ∣ N-n) :
    retain N P ≤ adjust P q * markup N n P := by
  rw [paid_once P hd h3 hn hu hq hp hf]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (adjust_at_least h3 q))
  apply (poly_sandwich (P.map (dropAt N n)) ?_).2.2.2.1
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact drop_bounds (h3 p hp) hn
set_option maxHeartbeats 2100000 in
theorem adjust_bound (h : ∀ p ∈ P, 3 ≤ p) {cap : ℝ} (hc : 1 ≤ cap)
    (hq : 3 ≤ q → 1 ≤ (cap-1)*((q:ℝ)-2)) :
    adjust P q ≤ cap := by
  unfold adjust
  split
  · rename_i hp
    have hq' : (3:ℝ) ≤ q := by exact_mod_cast h q hp
    rw [div_le_iff₀ (by linarith)]
    linarith only [hq (h q hp)]
  exact hc
set_option maxHeartbeats 2100000 in
theorem product_avoid (h : ∀ p ∈ P, p.Prime ∧ p < t) (ht : t.Prime) :
    ∀ p ∈ P, ¬ p ∣ t :=
  fun p hp hc => (h p hp).2.ne ((Nat.prime_dvd_prime_iff_eq (h p hp).1 ht).mp hc)
set_option maxHeartbeats 2100000 in
lemma isolated (h : ∀ p ∈ P, p.Prime ∧ p < r ∧ p < t)
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) :
    ∀ p ∈ P, p ≠ q → ¬ p ∣ q*r*t := by
  intro p hp he hd
  obtain ⟨hh,h₁,h₂⟩ := h p hp
  rcases hh.dvd_mul.mp hd with hd | hd
  · rcases hh.dvd_mul.mp hd with hd | hd
    · exact he ((Nat.prime_dvd_prime_iff_eq hh hq).mp hd)
    exact h₁.ne ((Nat.prime_dvd_prime_iff_eq hh hr).mp hd)
  exact h₂.ne ((Nat.prime_dvd_prime_iff_eq hh ht).mp hd)
end Second.Frames.Window
end
end

/- LoghatFrameExtra -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open ChenLoghat (inactiveMark)
open SpectralChen.Resolvent
variable {J : List ℕ} {E : ℝ}
set_option maxHeartbeats 2100000 in
theorem retain_est (N : ℕ) (hd : J.Nodup) (hp : ∀ p ∈ J, 3 ≤ p) :
    v J ≤ retain N J ∧ retain N J ≤ 1 ∧
    1-retain N J ≤ inactiveMark N J.toFinset := by
  induction J with
  | nil => simp [v,retain,inactiveMark]
  | cons p J ih =>
    obtain ⟨hm,hd⟩ := List.nodup_cons.mp hd
    have h₁ := hp p (by simp)
    have h₂ : ∀ q ∈ J, 3 ≤ q := fun q h => hp _ (by simp [h])
    obtain ⟨ha,hb,hc⟩ := ih hd h₂
    have hg := g_pos h₁
    have hd₁ : 1-g p ≤ loss N p := by
      unfold loss
      split
      · exact le_rfl
      exact sub_le_self _ hg.1.le
    have hd₂ : loss N p ≤ 1 := by
      unfold loss
      split
      · exact sub_le_self _ hg.1.le
      exact le_rfl
    have hr : retain N (p::J) = loss N p * retain N J := by simp [retain]
    rw [v,hr]
    refine ⟨mul_le_mul hd₁ ha (prob_range (N:=N) hd h₂).2.2.le (loss_pos _ h₁).le,
      (mul_le_of_le_one_left (retain_pos N h₂).le hd₂).trans hb,?_⟩
    have he : 1-loss N p = (if p ∣ N then 1/((p:ℝ)-1) else 0) := by
      by_cases h : p ∣ N <;> simp [loss,h,g]
    unfold inactiveMark at hc ⊢
    rw [List.toFinset_cons,sum_insert (by simpa using hm),← he]
    linarith only [hc,mul_nonneg (sub_nonneg.mpr hd₂) (sub_nonneg.mpr hb)]
set_option maxHeartbeats 2100000 in
theorem extra (N : ℕ) (hd : J.Nodup) (hp : ∀ p ∈ J, 3 ≤ p) (he : 2*E ≤ v J) :
    E / retain N J ≤ E + inactiveMark N J.toFinset/2 := by
  obtain ⟨ha,hb,hc⟩ := retain_est N hd hp
  have hR := retain_pos N hp
  rw [div_le_iff₀ hR]
  linarith only [mul_le_mul_of_nonneg_left hc hR.le,
    mul_le_mul_of_nonneg_right (he.trans ha) (sub_nonneg.mpr hb)]
end Second.Frames.Window
end
end

/- LoghatFrameBlock -/
section
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
variable (c : Cell) (N : ℕ)
def majorLocal (p : ℕ) (χ : DirichletCharacter ℂ p) : ℝ :=
  1/((p:ℝ)-2)+(if χ=1 then ((p:ℝ)-3)/((p:ℝ)-2) else 0)
def majorBase (s : Finset ℕ) (ψ : LocalFamily s) : ℝ :=
  ∏ p : s, majorLocal p.val (ψ p)
theorem majorLocal_nonneg {p : ℕ} (hp : 3≤ p) (χ : DirichletCharacter ℂ p) :
    0≤ majorLocal p χ := by
  have hp' : (3:ℝ)≤ p := by exact_mod_cast hp
  unfold majorLocal
  have h₁ : 0≤ 1/((p:ℝ)-2) := div_nonneg (by norm_num) (by linarith)
  have h₂ : 0≤ ((p:ℝ)-3)/((p:ℝ)-2) := div_nonneg (by linarith) (by linarith)
  split_ifs <;> linarith
theorem baseCoeff_major {p : ℕ} [Fact p.Prime] (hp : 3≤ p)
    (a : ZMod p) (χ : DirichletCharacter ℂ p) :
    ‖baseCoeff p a χ‖≤ maskAlpha p a*majorLocal p χ := by
  have hp' : (3:ℝ)≤ p := by exact_mod_cast hp
  by_cases hχ : χ=1
  · subst χ
    rw [baseCoeff_principal,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (maskAlpha_nonneg (by omega) a)]
    have he : majorLocal p 1=1 := by
      unfold majorLocal
      simp only [ite_true]
      field_simp [show (p:ℝ)-2≠0 by linarith]
      ring
    rw [he,mul_one]
  · by_cases ha : IsUnit a
    · rw [baseCoeff,ite_eq_left ha,ite_eq_right hχ,zero_sub,norm_neg,norm_div,
        character_norm_unit p χ _ ha.inv,maskAlpha,ite_eq_left ha,majorLocal,ite_eq_right hχ,add_zero]
      rw [← Complex.ofReal_natCast,show (1:ℂ)=((1:ℝ):ℂ) by norm_num,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      apply le_of_eq
      field_simp [show (p:ℝ)-2≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
      ring
    · simp only [baseCoeff,ite_eq_right ha,ite_eq_right hχ,norm_zero,maskAlpha,one_mul]
      exact majorLocal_nonneg hp χ
theorem baseTensor_major {s : Finset ℕ} (hs : ∀ p∈ s,p.Prime) (h3 : ∀ p∈ s,3≤ p)
    (ψ : LocalFamily s) : ‖baseTensorCoeff s N ψ‖≤ baseAlpha s N*majorBase s ψ := by
  unfold baseTensorCoeff baseAlpha majorBase
  rw [norm_prod,←prod_coe_sort s (fun p=>maskAlpha p N),←prod_mul_distrib]
  apply prod_le_prod₀
  · intro p hp; exact norm_nonneg _
  · intro p hp
    let : Fact p.val.Prime := ⟨hs p.val p.property⟩
    exact baseCoeff_major (h3 p.val p.property) (N : ZMod p.val) (ψ p)
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
variable {s : Finset ℕ}
def blockWeight (t : Finset s) : ℝ :=
  (∏ p∈ t,1/((p.val:ℝ)-2)) * ∏ p∈ (univ\t),((p.val:ℝ)-3)/((p.val:ℝ)-2)
def outsidePrincipal (t : Finset s) (ψ : LocalFamily s) : Prop :=
  ∀ p : s, p∉t → ψ p=1
instance (t : Finset s) (ψ : LocalFamily s) : Decidable (outsidePrincipal t ψ) :=
  Classical.propDecidable _
theorem blockWeight_nonneg (h3 : ∀ p∈ s,3≤ p) (t : Finset s) : 0≤ blockWeight t := by
  unfold blockWeight
  apply mul_nonneg
  · apply prod_nonneg
    intro p hp
    have hh : (3:ℝ)≤ p.val := by exact_mod_cast h3 p.val p.property
    exact div_nonneg (by norm_num) (by linarith)
  · apply prod_nonneg
    intro p hp
    have hh : (3:ℝ)≤ p.val := by exact_mod_cast h3 p.val p.property
    exact div_nonneg (by linarith) (by linarith)
theorem majorBase_blocks (ψ : LocalFamily s) :
    majorBase s ψ=∑ t∈ (univ : Finset s).powerset,if outsidePrincipal t ψ then blockWeight t else 0 := by
  unfold majorBase majorLocal
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro t ht
  unfold blockWeight
  by_cases h : outsidePrincipal t ψ
  · rw [ite_eq_left h]
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [ite_eq_left (h p (mem_sdiff.mp hp).2)]
  · rw [ite_eq_right h]
    unfold outsidePrincipal at h
    push Not at h
    obtain ⟨p,hp,hχ⟩:=h
    rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ p,hp⟩) (ite_eq_right hχ),mul_zero]
theorem majorBase_sum_blocks (s : Finset ℕ) (F : LocalFamily s→ℝ) :
    (∑ ψ : LocalFamily s,majorBase s ψ*F ψ)=
      ∑ t∈ (univ : Finset s).powerset,blockWeight t*
        ∑ ψ∈ univ.filter (outsidePrincipal t),F ψ := by
  simp_rw [majorBase_blocks,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro ψ hψ
  by_cases h:outsidePrincipal t ψ <;> simp [h]
abbrev BlockFamily (t : Finset s) := ∀ p : t, DirichletCharacter ℂ p.val.val
def extendBlock (t : Finset s) (χ : BlockFamily t) : LocalFamily s :=
  fun p=>if hp : p∈ t then χ ⟨p,hp⟩ else 1
theorem extendBlock_outside (t : Finset s) (χ : BlockFamily t) : outsidePrincipal t (extendBlock t χ) := by
  intro p hp
  simp [extendBlock,hp]
theorem extendBlock_injective (t : Finset s) : Function.Injective (extendBlock t) := by
  intro χ ψ h
  funext p
  have hh:=congrFun h p.val
  simpa [extendBlock,p.property] using hh
theorem block_image (t : Finset s) :
    (univ : Finset (BlockFamily t)).image (extendBlock t)=univ.filter (outsidePrincipal t) := by
  ext ψ
  simp only [mem_image,mem_univ,true_and,mem_filter]
  constructor
  · rintro ⟨χ,rfl⟩; exact extendBlock_outside t χ
  · intro hψ
    refine ⟨fun p=>ψ p.val,?_⟩
    funext p
    by_cases hp:p∈ t
    · simp [extendBlock,hp]
    · exact (by simp [extendBlock,hp] : extendBlock t (fun p=>ψ p.val) p=1).trans (hψ p hp).symm
theorem complete_block_sum (t : Finset s) (F : LocalFamily s→ℝ) :
    (∑ ψ∈ univ.filter (outsidePrincipal t),F ψ)=∑ χ : BlockFamily t,F (extendBlock t χ) := by
  rw [←block_image,sum_image (extendBlock_injective t).injOn]
theorem majorBase_complete_blocks (s : Finset ℕ) (F : LocalFamily s→ℝ) :
    (∑ ψ : LocalFamily s,majorBase s ψ*F ψ)=
      ∑ t∈ (univ : Finset s).powerset,blockWeight t*∑ χ : BlockFamily t,F (extendBlock t χ) := by
  rw [majorBase_sum_blocks]
  exact sum_congr rfl fun t _=>by rw [complete_block_sum]
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset DirichletCharacter
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows.Quadratic.Local (tensor)
variable {s : Finset ℕ}
def blockPrimes (t : Finset s) : Finset ℕ := t.image Subtype.val
theorem blockPrimes_subset (t : Finset s) : blockPrimes t⊆s := by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
  exact q.property
def blockIndex (t : Finset s) : t ≃ blockPrimes t where
  toFun p := ⟨p.val.val,mem_image.mpr ⟨p.val,p.property,rfl⟩⟩
  invFun p := ⟨⟨p.val,blockPrimes_subset t p.property⟩,by
    obtain ⟨q,hq,he⟩:=mem_image.mp p.property
    have h : q=⟨p.val,blockPrimes_subset t p.property⟩ := Subtype.ext he
    exact h ▸ hq⟩
  left_inv p := Subtype.ext (Subtype.ext rfl)
  right_inv p := Subtype.ext rfl
def blockToLocal (t : Finset s) : BlockFamily t ≃ LocalFamily (blockPrimes t) where
  toFun χ p := χ ((blockIndex t).symm p)
  invFun χ p := χ (blockIndex t p)
  left_inv χ := by funext p; rfl
  right_inv χ := by funext p; rfl
theorem blockToLocal_principal (t : Finset s) : blockToLocal t (fun _=>1)=fun _=>1 := rfl
theorem extendBlock_one_iff (t : Finset s) (χ : BlockFamily t) :
    extendBlock t χ=(fun _=>1) ↔ χ=(fun _=>1) := by
  constructor
  · intro h
    funext p
    simpa [extendBlock,p.property] using congrFun h p.val
  · rintro rfl
    funext p
    by_cases hp:p∈ t <;> simp [extendBlock,hp]
theorem block_eval (t : Finset s) (χ : BlockFamily t) {n : ℕ}
    (hunit : n.Coprime (level s)) :
    localEval s (extendBlock t χ) n=localEval (blockPrimes t) (blockToLocal t χ) n := by
  unfold localEval
  have hprincipal (p : s) (hp : p∉t) : extendBlock t χ p n=1 := by
    rw [extendBlock,dite_eq_right hp]
    apply MulChar.one_apply
    rw [ZMod.isUnit_iff_coprime]
    exact hunit.of_dvd_right (show p.val∣ level s from dvd_prod_of_mem (fun q : ℕ=>q) p.property)
  calc
    _ = ∏ p∈ t,extendBlock t χ p n := by
      rw [←prod_filter_mul_prod_filter_not univ (fun p:s=>p∈ t) (fun p=>extendBlock t χ p n)]
      have hh : (univ.filter (fun p:s=>p∈ t))=t := by ext p; simp
      rw [hh]
      rw [prod_eq_one (fun p hp=>hprincipal p (mem_filter.mp hp).2),mul_one]
    _ = ∏ p : t,χ p n := by
      rw [←prod_coe_sort t (fun p=>extendBlock t χ p n)]
      apply prod_congr rfl
      intro p hp
      simp [extendBlock,p.property]
    _ = _ := by
      exact Equiv.prod_comp (blockIndex t) (fun p: blockPrimes t=>(blockToLocal t χ p) n)
end
end Second.Frames
end
end

/- WideMomentPrimitive -/
section
noncomputable section
namespace ChenLoghat.WindowWide.Bill
open Real MeasureTheory
def poly (r J v : ℝ) :=
  v^4/r + 4*J*v^3/r^2 + 12*J^2*v^2/r^3 + 24*J^3*v/r^4 + 24*J^4/r^5
def V (C J t : ℝ) := C + J*log (4+t)
def A (k : ℕ) (C J t : ℝ) := poly (↑k+1) J (V C J t) / (4+t)^(k+1)
private lemma poly_deriv {v : ℝ → ℝ} {r t z J : ℝ} (hv : HasDerivAt v (J/z) t)
    (hr : 0 < r) (hz : 0 < z) :
    HasDerivAt (fun u => poly r J (v u)) ((r*poly r J (v t) - (v t)^4)/z) t := by
  have h₀ := (hv.pow 4).div_const r
  have h₁ := ((hv.pow 3).const_mul (4*J)).div_const (r^2)
  have h₂ := ((hv.pow 2).const_mul (12*J^2)).div_const (r^3)
  have h₃ := (hv.const_mul (24*J^3)).div_const (r^4)
  convert ((((h₀.add h₁).add h₂).add h₃).add_const (24*J^4/r^5)) using 1
  · rfl
  unfold poly
  field_simp
  ring
lemma A_deriv (k : ℕ) (C J : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (A k C J) (-(V C J t)^4 / (4+t)^(k+2)) t := by
  have hz : 0 < 4+t := by positivity
  have ht' := (hasDerivAt_id' t).const_add (4:ℝ)
  have hv : HasDerivAt (V C J) (J/(4+t)) t := by
    convert (((ht'.log hz.ne').const_mul J).const_add C) using 1
    · rfl
    ring
  have hp := poly_deriv hv (show 0 < (k:ℝ)+1 by positivity) hz
  convert hp.div (ht'.pow (k+1)) (pow_ne_zero _ hz.ne') using 1
  · rfl
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  rw [pow_succ _ (k+1),pow_succ _ k]
  field_simp
  ring
def upper (z : ℝ) :=
  1/z^2 + 8/z^3 + 96/z^4 - 1024/z^5 + 2048/z^6
def tail (C J t : ℝ) :=
  A 0 C J t + 8*A 1 C J t + 96*A 2 C J t - 1024*A 3 C J t + 2048*A 4 C J t
lemma tail_deriv (C J : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u => -tail C J u) ((V C J t)^4 * upper (4+t)) t := by
  have h (k : ℕ) := A_deriv k C J ht
  have h₀ := ((h 0).add ((h 1).const_mul 8)).add ((h 2).const_mul 96)
  convert ((h₀.sub ((h 3).const_mul 1024)).add ((h 4).const_mul 2048)).neg using 1
  · rfl
  unfold upper
  ring
lemma upper_le {t : ℝ} (ht : 0 ≤ t) : 1 / (16+t^2) ≤ upper (4+t) := by
  have he : upper (4+t) - 1/(16+t^2) = 64*t^2*(4-t)^2/((4+t)^6*(16+t^2)) := by
    unfold upper
    field_simp
    ring
  rw [← sub_nonneg,he]
  positivity
end ChenLoghat.WindowWide.Bill
end
end

/- WideMomentPrice -/
section
noncomputable section
namespace ChenLoghat.WindowWide.Bill
open Real SpectralChen.Intervals.Rows.Ordered
private lemma pos_poly {J v : ℝ} (hJ : 0 ≤ J) (hv : 0 ≤ v) :
    4*poly 4 J v ≤ poly 1 J v ∧ 2*poly 4 J v ≤ poly 2 J v ∧
    (4/3)*poly 4 J v ≤ poly 3 J v := by
  unfold poly
  refine ⟨?_,?_,?_⟩ <;> linarith only [show 0 ≤ J*v^3 by positivity,
    show 0 ≤ J^2*v^2 by positivity,show 0 ≤ J^3*v by positivity,show 0 ≤ J^4 by positivity]
lemma tail_pos {C J t : ℝ} (hJ : 0 ≤ J) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    0 ≤ tail C J t := by
  have hv : 0 ≤ V C J t := add_nonneg hC (mul_nonneg hJ (log_nonneg (by linarith)))
  have h4 : 0 ≤ poly 4 J (V C J t) := by unfold poly; positivity
  have h5 : 0 ≤ A 4 C J t := by unfold A poly; positivity
  obtain ⟨h₁,h₂,h₃⟩ := pos_poly hJ hv
  have hz : (4:ℝ) ≤ 4+t := by linarith
  have ha : 256*A 3 C J t ≤ A 0 C J t := by
    norm_num [A]
    field_simp
    rw [mul_comm ((4+t)^_)]
    exact (show 256 * poly 4 J (V C J t) = 4*poly 4 J (V C J t)*4^3 by ring).trans_le
      (mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num) hz 3) (by norm_num)
        ((by positivity : 0 ≤ 4*poly 4 J (V C J t)).trans h₁))
  have hb : 32*A 3 C J t ≤ A 1 C J t := by
    norm_num [A]
    field_simp
    rw [mul_comm ((4+t)^_)]
    exact (show 32 * poly 4 J (V C J t) = 2*poly 4 J (V C J t)*4^2 by ring).trans_le
      (mul_le_mul h₂ (pow_le_pow_left₀ (by norm_num) hz 2) (by norm_num)
        ((by positivity : 0 ≤ 2*poly 4 J (V C J t)).trans h₂))
  have hc : 16/3*A 3 C J t ≤ A 2 C J t := by
    norm_num [A]
    field_simp
    linarith only [mul_le_mul h₃ hz (by norm_num)
      ((by positivity : 0 ≤ 4/3*poly 4 J (V C J t)).trans h₃)]
  unfold tail
  linarith only [ha,hb,hc,h5]
def P (J x : ℝ) :=
  2/5*x^4 + 223/150*J*x^3 + 1447/375*J^2*x^2 + 310331/45000*J^3*x +
    17400847/2700000*J^4
lemma tail_zero (C J : ℝ) : tail C J 0 = P J (C+J*log 4) := by
  norm_num [tail,A,V,poly,P]
  ring
private lemma P_mono {J x y : ℝ} (hJ : 0 ≤ J) (hx : 0 ≤ x) (h : x ≤ y) :
    P J x ≤ P J y := by
  unfold P
  gcongr
private lemma P_price {J D : ℝ} (hJ : 0 ≤ J) (hD : 0 ≤ D) :
    3*P J (D+2*J+J*1.387) ≤ 3.14 * (2.42 * Moment.price (D+2*J) J)^2 := by
  rw [← sub_nonneg]
  have he : 3.14 * (2.42 * Moment.price (D+2*J) J)^2 - 3*P J (D+2*J+J*1.387) =
      4194868597/125000000000*D^4 + 23374791089/15625000000*D^3*J +
      5085182629/390625000*D^2*J^2 + 3154315618987/93750000000*D*J^3 +
      118831449977243/22500000000000*J^4 := by
    unfold P Moment.price
    ring
  rw [he]
  positivity
theorem tail_price {C J : ℝ} (hJ : 0 ≤ J) (hC : 2*J ≤ C) :
    3 * tail C J 0 ≤ π * (2.42 * Moment.price C J)^2 := by
  have hC' : 0 ≤ C := by linarith
  have hl : log 4 ≤ 1.387 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hp := P_price hJ (sub_nonneg.mpr hC)
  rw [sub_add_cancel] at hp
  rw [tail_zero]
  refine le_trans (mul_le_mul_of_nonneg_left (P_mono hJ
    (add_nonneg hC' (mul_nonneg hJ (log_nonneg (by norm_num : (1:ℝ) ≤ 4))))
    (add_le_add_right (mul_le_mul_of_nonneg_left hl hJ) C)) (by norm_num)) ?_
  exact hp.trans (mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg _))
end ChenLoghat.WindowWide.Bill
end
end
