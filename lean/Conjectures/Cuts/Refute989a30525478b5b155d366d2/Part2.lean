import Conjectures.Cuts.Refute989a30525478b5b155d366d2.Part1

section SN15FarLarge
/- SPDX-License-Identifier: Apache-2.0
Adapted from the large-N argument of Conjectures.TriangleLogSaving.SN12.
The additional growth comparison uses the exponent 1/40. -/
namespace TriangleSN15.Far
open Real Filter
noncomputable section

def Large (N : ℕ) : Prop :=
  let A := (N:ℝ)^(1/4:ℝ)
  let X := (N:ℝ)/2
  let η := (N:ℝ)^(-1/10:ℝ)
  100 ≤ N ∧ 10 ≤ A ∧ 12 ≤ log A ∧ A+10 ≤ √N/4 ∧
  π ≤ log X ∧ 1 ≤ log N^2 ∧ η ≤ 1/3 ∧ log N^2 + 2 ≤ η * √A

theorem eventually_large : ∀ᶠ N : ℕ in atTop, Large N := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N:ℝ)/2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/40)).bound
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [eventually_ge_atTop 100,hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop π),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 2),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/3)),
    hn.eventually hs] with N hN ha hal hxl hnl het h
  have h0 : (0:ℝ) < N := by positivity
  have hsq : ((N:ℝ)^(1/4:ℝ))^2 = √N := by
    rw [← Real.rpow_mul_natCast h0.le,Real.sqrt_eq_rpow]
    norm_num
  have hsc : (N:ℝ)^(-1/10:ℝ) * √((N:ℝ)^(1/4:ℝ)) = (N:ℝ)^(1/40:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    norm_num
  refine ⟨hN,by linarith,hal,by nlinarith,hxl,by nlinarith,?_,?_⟩
  · rw [neg_div]
    exact le_of_lt het
  rw [hsc]
  simp only [Real.norm_eq_abs,show Real.log N ^ (2:ℝ) = Real.log N ^ (2:ℕ) by
    simp,
    abs_of_nonneg (sq_nonneg (Real.log N)),abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  nlinarith

end
end TriangleSN15.Far
end SN15FarLarge


section SN15FarParts
namespace TriangleSN15.Far
open MeasureTheory
noncomputable section

/-- A first derivative bound in product form. Neither the derivative nor the
    amplitude has to be real. -/
theorem quotient_bound {a b M B : ℝ} {g U d : ℝ → ℂ} {k : ℂ}
    (hab : a ≤ b) (hB : 0 < B) (hM : 0 ≤ M)
    (hg : ContinuousOn g (Set.Icc a b))
    (hu : ∀ x ∈ Set.Icc a b, HasDerivAt U (g x * d x) x)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt d k x)
    (huM : ∀ x ∈ Set.Icc a b, ‖U x‖ ≤ M)
    (hdB : ∀ x ∈ Set.Icc a b, B ≤ ‖d x‖)
    (hk : ‖k‖ * (b-a) ≤ B) :
    ‖∫ x in a..b, g x‖ ≤ 3*M/B := by
  let R := fun x => U x * k / d x ^ 2
  have hn (x) (hx : x ∈ Set.Icc a b) : d x ≠ 0 :=
    norm_pos_iff.mp (hB.trans_le (hdB x hx))
  have hc : ContinuousOn U (Set.Icc a b) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hd' : ContinuousOn d (Set.Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hr : ContinuousOn R (Set.Icc a b) :=
    (hc.mul continuousOn_const).div (hd'.pow 2) (fun x hx => pow_ne_zero 2 (hn x hx))
  have hD (x) (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (fun t => U t / d t) (g x - R x) x := by
    rw [Set.uIcc_of_le hab] at hx
    convert (hu x hx).fun_div (hd x hx) (hn x hx) using 1
    unfold R
    field_simp [hn x hx]
  have hi : IntervalIntegrable g volume a b :=
    hg.intervalIntegrable_of_Icc hab
  have hj : IntervalIntegrable R volume a b :=
    hr.intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => g x - R x) hD (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj, sub_eq_iff_eq_add] at he
  have hbound (x) (hx : x ∈ Set.Icc a b) : ‖U x / d x‖ ≤ M/B := by
    rw [norm_div]
    exact div_le_div₀ hM (huM x hx) hB (hdB x hx)
  have hR : ‖∫ x in a..b, R x‖ ≤ M*‖k‖/B^2 * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have h : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2⟩
    unfold R
    rw [norm_div, norm_mul, norm_pow]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (huM x h) (norm_nonneg _))
      (by positivity) (pow_le_pow_left₀ hB.le (hdB x h) 2)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hR
  have he' : M*‖k‖/B^2 * (b-a) ≤ M/B := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hk hM]
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hbound b ⟨hab,le_rfl⟩) (hbound a ⟨le_rfl,hab⟩))) (hR.trans he')).trans ?_)
  exact le_of_eq (by ring)

end
end TriangleSN15.Far
end SN15FarParts


section SN15FarPower
namespace TriangleSN15.Far
open Real MeasureTheory TriangleSN15.Prime
noncomputable section

def alpha (s : ℝ) : ℂ := 1/2 + (s:ℂ)*Complex.I
def tone (s x : ℝ) : ℂ := phase (log x) s / (√x : ℂ)
def prim (s x : ℝ) : ℂ := (√x : ℂ) * phase (log x) s

theorem alpha_im (s : ℝ) : (alpha s).im = s := by simp [alpha]
theorem alpha_lower (s : ℝ) : |s| ≤ ‖alpha s‖ := by
  simpa only [alpha_im] using Complex.abs_im_le_norm (alpha s)
theorem alpha_upper (s : ℝ) : ‖alpha s‖ ≤ 1 + |s| := by
  unfold alpha
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_one,Complex.norm_two,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem prim_norm (s x : ℝ) : ‖prim s x‖ = √x := by
  rw [prim,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg x)]

theorem prim_factor (s : ℝ) {x : ℝ} (hx : 0 < x) : prim s x = (x:ℂ)*tone s x := by
  have hx' : (√x : ℂ)^2 = x := by exact_mod_cast Real.sq_sqrt hx.le
  have hr := Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos hx).ne'
  unfold prim tone
  field_simp
  linear_combination phase (log x) s * hx'

theorem prim_deriv (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (prim s) (alpha s * tone s x) x := by
  have hph : (fun z => phase (log z) s) = phase s ∘ Real.log := by
    funext z
    simp only [phase,Function.comp_apply,mul_comm s (log z)]
  have h := (Real.hasDerivAt_sqrt hx.ne').ofReal_comp.fun_mul
    ((phase_deriv s (log x)).scomp x (Real.hasDerivAt_log hx.ne'))
  rw [← hph] at h
  have hsq : (√x : ℂ)^2 = x := by exact_mod_cast Real.sq_sqrt hx.le
  have hr := Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos hx).ne'
  convert h using 1
  · rfl
  unfold alpha tone phD phase
  rw [Complex.real_smul,mul_comm s (log x)]
  push_cast
  rw [← hsq]
  field_simp

theorem tone_cont (s : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (tone s) (Set.Icc a b) := by
  have hp (x : ℝ) (hx : x ∈ Set.Icc a b) := ha.trans_le hx.1
  have hlog : ContinuousOn log (Set.Icc a b) := continuousOn_id.log fun x hx => (hp x hx).ne'
  have hw : Continuous (fun t => phase t s) := by unfold phase; fun_prop
  exact (hw.comp_continuousOn hlog).div (Complex.continuous_ofReal.comp
    continuous_sqrt).continuousOn (fun x hx => Complex.ofReal_ne_zero.mpr
      (sqrt_pos_of_pos (hp x hx)).ne')

theorem tone_integral {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 < |s|) :
    (∫ x in a..b, tone s x) = (prim s b - prim s a) / alpha s := by
  have hn := norm_pos_iff.mp (hs.trans_le (alpha_lower s))
  have hi : IntervalIntegrable (tone s) volume a b :=
    (tone_cont s ha).intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := prim s)
    (f' := fun x => alpha s * tone s x)
    (a := a) (b := b) (fun x hx => prim_deriv s (ha.trans_le
      ((Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))) (hi.const_mul _)
  rw [intervalIntegral.integral_const_mul] at h
  rw [← h, mul_div_cancel_left₀ _ hn]

end
end TriangleSN15.Far
end SN15FarPower


section SN15FarGap
namespace TriangleSN15.Far
open Real
noncomputable section

/-- p and q are the left heights of the two windows. -/
structure Separated (a b p q s t : ℝ) : Prop where
  ha : 0 < a
  hab : a ≤ b
  hb : b ≤ 2*a
  hp : 2 ≤ p
  hpq : p < q
  hs : p/2 ≤ |s|
  ht : q/2 ≤ |t|
  ht' : |t| ≤ 2*q
  gap : (q-p)/2 ≤ |t|-|s|
  short : 24*(b-a)*q ≤ a*(q-p)

def divisor (N s t x : ℝ) :=
  alpha s * ((N-x:ℝ):ℂ) - (1+alpha t) * (x:ℂ)

def slope (s t : ℝ) : ℂ := -(alpha s + (1+alpha t))

theorem divisor_deriv (N s t x : ℝ) :
    HasDerivAt (divisor N s t) (slope s t) x := by
  have h := (((hasDerivAt_id' x).const_sub N).ofReal_comp.const_mul (alpha s)).sub
    ((hasDerivAt_id' x).ofReal_comp.const_mul (1+alpha t))
  convert h using 1
  · rfl
  unfold slope
  push_cast
  ring

variable {a b p q s t : ℝ}

theorem divisor_lower (h : Separated a b p q s t) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    a*(q-p)/4 ≤ ‖divisor (a+b) s t x‖ := by
  obtain ⟨ha,hab,hb,hp,hpq,hs,ht,ht',hgap,hshort⟩ := h
  have hx0 := ha.trans_le hx.1
  have hy0 : 0 < a+b-x := by linarith [hx.2]
  have hh : (divisor (a+b) s t x).im = s*(a+b-x) - t*x := by
    simp [divisor,alpha_im]
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [hh,abs_sub_comm]
  apply le_trans _ (abs_sub_abs_le_abs_sub (t*x) (s*(a+b-x)))
  rw [abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos hy0]
  have hu : |s| ≤ 2*q := by linarith
  have h1 := mul_le_mul_of_nonneg_right hx.1 (abs_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left (by linarith [hx.1] : a+b-x ≤ b) (abs_nonneg s)
  have h3 := mul_le_mul_of_nonneg_left hgap ha.le
  have h4 := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hab)
  have h5 := mul_pos ha (sub_pos.mpr hpq)
  linarith

theorem slope_length (h : Separated a b p q s t) :
    ‖slope s t‖ * (b-a) ≤ a*(q-p)/4 := by
  obtain ⟨ha,hab,hb,hp,hpq,hs,ht,ht',hgap,hshort⟩ := h
  have hu : ‖slope s t‖ ≤ 6*q := by
    rw [slope,norm_neg]
    apply (norm_add_le _ _).trans
    have hh := norm_add_le (1:ℂ) (alpha t)
    rw [norm_one] at hh
    linarith [alpha_upper s,alpha_upper t]
  linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hab)]

end
end TriangleSN15.Far
end SN15FarGap


section SN15FarProduct
namespace TriangleSN15.Far
open Real MeasureTheory
noncomputable section

def product (N s t x : ℝ) :=
  prim s x * (((N-x : ℝ):ℂ) * prim t (N-x))

def integrand (N s t x : ℝ) := tone s x * prim t (N-x)

theorem product_deriv {N x : ℝ} (s t : ℝ) (hx : 0 < x) (hy : 0 < N-x) :
    HasDerivAt (product N s t) (integrand N s t x * divisor N s t x) x := by
  have h := (hasDerivAt_id' x).const_sub N
  have ht := (prim_deriv t hy).scomp x h
  have ht' : HasDerivAt (fun z => prim t (N-z)) (-(alpha t * tone t (N-x))) x := by
    simpa only [Function.comp_def,neg_smul,one_smul] using ht
  have hu := (prim_deriv s hx).fun_mul (h.ofReal_comp.fun_mul ht')
  convert hu using 1
  · rfl
  unfold integrand divisor
  rw [prim_factor s hx, prim_factor t hy]
  push_cast
  ring

theorem reflect_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    a+b-x ∈ Set.Icc a b := ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem integrand_cont {a b : ℝ} (ha : 0 < a) (s t : ℝ) :
    ContinuousOn (integrand (a+b) s t) (Set.Icc a b) := by
  have hp : ContinuousOn (prim t) (Set.Icc a b) :=
    fun y hy => (prim_deriv t (ha.trans_le hy.1)).continuousAt.continuousWithinAt
  exact (tone_cont s ha).mul (hp.comp (continuousOn_const.sub continuousOn_id)
    (fun _ hx => reflect_mem hx))

theorem product_norm {a b : ℝ} (ha : 0 < a) (s t x : ℝ) (hx : x ∈ Set.Icc a b) :
    ‖product (a+b) s t x‖ ≤ b^2 := by
  have hy := reflect_mem hx
  have hy0 := ha.trans_le hy.1
  have hb := ha.trans_le (hx.1.trans hx.2)
  rw [product,norm_mul,norm_mul,prim_norm,prim_norm,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hy0]
  calc
    _ ≤ √b * (b * √b) := by
      gcongr
      · exact hx.2
      · exact hy.2
      · exact hy.2
    _ = _ := by rw [← mul_assoc, mul_comm (√b), mul_assoc, Real.mul_self_sqrt hb.le, sq]

theorem oscillatory {a b p q s t : ℝ} (h : Separated a b p q s t) :
    ‖∫ x in a..b, integrand (a+b) s t x‖ ≤ 24*b/(q-p) := by
  have ha := h.ha
  have hb := h.hb
  have hpq := sub_pos.mpr h.hpq
  have hv := quotient_bound (g := integrand (a+b) s t) (U := product (a+b) s t)
    (d := divisor (a+b) s t) (k := slope s t) (B := a*(q-p)/4) (M := b^2)
    h.hab (by positivity) (sq_nonneg _) (integrand_cont ha s t)
    (fun _ hx => product_deriv s t (ha.trans_le hx.1) (ha.trans_le (reflect_mem hx).1))
    (fun x _ => divisor_deriv _ _ _ x) (product_norm ha s t)
    (divisor_lower h) (slope_length h)
  refine hv.trans ?_
  have hb0 := ha.trans_le h.hab
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb hb0.le]

end
end TriangleSN15.Far
end SN15FarProduct


section SN15FarKernel
namespace TriangleSN15.Far
open MeasureTheory Real
noncomputable section

def triangle (a b : ℝ) (f g : ℝ → ℂ) :=
  ∫ x in a..b, f x * ∫ y in a..(a+b-x), g y

def row (a b s t x : ℝ) :=
  (integrand (a+b) s t x - tone s x * prim t a) / alpha t

theorem row_cont {a b : ℝ} (ha : 0 < a) (s t : ℝ) :
    ContinuousOn (row a b s t) (Set.Icc a b) :=
  ((integrand_cont ha s t).sub ((tone_cont s ha).mul continuousOn_const)).div_const _

theorem row_eq {a b s t x : ℝ} (ha : 0 < a) (ht : 0 < |t|) (hx : x ∈ Set.Icc a b) :
    tone s x * (∫ y in a..(a+b-x), tone t y) = row a b s t x := by
  rw [tone_integral ha (reflect_mem hx).1 ht, row,integrand,← mul_div_assoc,mul_sub]

theorem triangle_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s t : ℝ) (ht : 0 < |t|) :
    triangle a b (tone s) (tone t) = ∫ x in a..b, row a b s t x := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  exact fun _ hx => row_eq ha ht hx

theorem boundary {a b p s t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hp : 0 < p) (hs : p/2 ≤ |s|) :
    ‖(∫ x in a..b, tone s x) * prim t a‖ ≤ 4*b/p := by
  have hsp : 0 < |s| := by linarith
  rw [tone_integral ha hab hsp,norm_mul,norm_div,prim_norm]
  have hh : ‖prim s b - prim s a‖ ≤ 2 * √b := by
    have h := norm_sub_le (prim s b) (prim s a)
    rw [prim_norm,prim_norm] at h
    linarith [sqrt_le_sqrt hab]
  have h1 := div_le_div₀ (by positivity) hh (by positivity : 0 < p/2) (hs.trans (alpha_lower s))
  apply (mul_le_mul h1 (sqrt_le_sqrt hab) (sqrt_nonneg _) (by positivity)).trans
  have hbb := Real.sq_sqrt (ha.le.trans hab)
  apply le_of_eq
  field_simp
  nlinarith

def kernelBound (b p q : ℝ) := 48*b/q * (1/(q-p) + 1/p)

/-- The inner integral is evaluated exactly, including its lower endpoint. -/
theorem kernel_bound {a b p q s t : ℝ} (h : Separated a b p q s t) :
    ‖triangle a b (tone s) (tone t)‖ ≤ kernelBound b p q := by
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) h.hp
  have hq := hp.trans h.hpq
  have ht : 0 < |t| := (half_pos hq).trans_le h.ht
  have hb := h.ha.trans_le h.hab
  have hd := sub_pos.mpr h.hpq
  have hi : IntervalIntegrable (integrand (a+b) s t) volume a b :=
    (integrand_cont h.ha s t).intervalIntegrable_of_Icc h.hab
  have hj : IntervalIntegrable (fun x => tone s x * prim t a) volume a b :=
    (((tone_cont s h.ha).mul continuousOn_const).intervalIntegrable_of_Icc h.hab)
  rw [triangle_eq h.ha h.hab s t ht]
  unfold row
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_mul_const, norm_div]
  have he := (norm_sub_le _ _).trans (add_le_add (oscillatory h)
    (boundary (t := t) h.ha h.hab hp h.hs))
  refine (div_le_div₀ (by positivity) he (half_pos hq) (h.ht.trans (alpha_lower t))).trans ?_
  unfold kernelBound
  have hw : 4*b/p ≤ 24*b/p := div_le_div_of_nonneg_right (by linarith) hp.le
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl hw) (half_pos hq).le).trans ?_
  exact le_of_eq (by ring)

end
end TriangleSN15.Far
end SN15FarKernel


section SN15FarWindows
namespace TriangleSN15.Far
open Finset MeasureTheory TriangleSN15.Moment
noncomputable section

theorem wave_sum (J : Finset ℝ) (s : ℝ → ℝ) (x : ℝ) :
    mainWave J s x = ∑ y ∈ J, Moment.multiplicity y * tone (s y) x := by
  unfold mainWave series tone
  rw [Finset.sum_div]
  exact sum_congr rfl fun y _ => by ring

theorem wave_inner {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (K : Finset ℝ) (t : ℝ → ℝ) :
    (∫ y in a..b, mainWave K t y) =
    ∑ z ∈ K, Moment.multiplicity z * ∫ y in a..b, tone (t z) y := by
  have hi (z) (_ : z ∈ K) :
      IntervalIntegrable (fun y => Moment.multiplicity z * tone (t z) y) volume a b :=
    (continuousOn_const.mul (tone_cont _ ha)).intervalIntegrable_of_Icc hab
  simp_rw [wave_sum]
  rw [intervalIntegral.integral_finsetSum hi]
  exact sum_congr rfl fun z _ => intervalIntegral.integral_const_mul _ _

theorem triangle_sum {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (J K : Finset ℝ) (s t : ℝ → ℝ)
    (ht : ∀ z ∈ K, 0 < |t z|) :
    triangle a b (mainWave J s) (mainWave K t) =
      ∑ y ∈ J, ∑ z ∈ K, (Moment.multiplicity y * Moment.multiplicity z) *
        triangle a b (tone (s y)) (tone (t z)) := by
  let F := fun y z x => (Moment.multiplicity y * Moment.multiplicity z) * row a b (s y) (t z) x
  have hc (y z : ℝ) : ContinuousOn (F y z) (Set.Icc a b) :=
    continuousOn_const.mul (row_cont ha _ _)
  have hG (y : ℝ) (_ : y ∈ J) :
      IntervalIntegrable (fun x => ∑ z ∈ K, F y z x) volume a b :=
    (continuousOn_finsetSum K fun z _ => hc y z).intervalIntegrable_of_Icc hab
  have he : triangle a b (mainWave J s) (mainWave K t) =
      ∫ x in a..b, ∑ y ∈ J, ∑ z ∈ K, F y z x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    intro x hx
    dsimp only
    rw [wave_sum J s x, wave_inner ha (reflect_mem hx).1, Finset.sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun z hz => ?_
    unfold F
    rw [← row_eq ha (ht z hz) hx]
    ring
  rw [he,intervalIntegral.integral_finsetSum hG]
  refine sum_congr rfl fun y _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun z (_ : z ∈ K) =>
    (hc y z).intervalIntegrable_of_Icc hab)]
  refine sum_congr rfl fun z hz => ?_
  rw [triangle_eq ha hab _ _ (ht z hz)]
  exact intervalIntegral.integral_const_mul _ _

theorem windows_bound {a b p q : ℝ} {J K : Finset ℝ} {s t : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : ∀ z ∈ K, 0 < |t z|)
    (hsep : ∀ y ∈ J, ∀ z ∈ K, Separated a b p q (s y) (t z)) :
    ‖triangle a b (mainWave J s) (mainWave K t)‖ ≤ mass J * mass K * kernelBound b p q := by
  rw [triangle_sum ha hab J K s t ht, mass,mass, Finset.sum_mul, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun y hy => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun z hz => ?_
  rw [norm_mul,norm_mul]
  have hm (u : ℝ) : ‖Moment.multiplicity u‖ = (znM u:ℝ) := by simp [Moment.multiplicity]
  rw [hm,hm]
  exact mul_le_mul_of_nonneg_left (kernel_bound (hsep y hy z hz)) (by positivity)

end
end TriangleSN15.Far
end SN15FarWindows


section SN15FarSquare
namespace TriangleSN15.Far
open Real Finset TriangleSN15.Moment
noncomputable section

theorem scaled_gap {p q : ℝ} {i j : ℕ}
    (hp : 0 < p) (hpq : p < q) (hij : i < j)
    (hd : ((j:ℝ)-i)*√p ≤ q-p) :
    p * (1/(q-p)+1/p)^2 ≤ 4 * (1/p + gapWeight j i) := by
  have hji : (i:ℝ) < j := by exact_mod_cast hij
  have hj := sub_pos.mpr hji
  have hq := sub_pos.mpr hpq
  have hs := pow_le_pow_left₀ (mul_nonneg hj.le (sqrt_nonneg p)) hd 2
  rw [mul_pow, Real.sq_sqrt hp.le] at hs
  have hdiv : p * (1/(q-p))^2 ≤ 1/((j:ℝ)-i)^2 := by
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hbound := hdiv.trans (gapWeight_lower hij)
  have hsub := mul_nonneg hp.le (sq_nonneg (1/(q-p) - 1/p))
  have hpp : p*(1/p)^2 = 1/p := by field_simp
  linarith only [hbound,hsub,hpp,one_div_pos.mpr hp]

theorem kernel_nonneg {b p q : ℝ} (hb : 0 ≤ b) (hp : 0 < p) (hpq : p < q) :
    0 ≤ kernelBound b p q := by
  have hq := hp.trans hpq
  have hd := sub_pos.mpr hpq
  unfold kernelBound
  positivity

theorem mass_nonneg (J : Finset ℝ) : 0 ≤ mass J :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- This is exactly the far pair of terms used in WindowBound, with x_i = 1/p. -/
theorem square_bound {a b p q L : ℝ} {J K : Finset ℝ} {s t : ℝ → ℝ} {i j : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) (hpq : p < q)
    (hij : i < j) (hd : ((j:ℝ)-i)*√p ≤ q-p)
    (ht : ∀ z ∈ K, 0 < |t z|)
    (hsep : ∀ y ∈ J, ∀ z ∈ K, Separated a b p q (s y) (t z))
    (hJ : mass J ≤ √p * L) (hK : mass K ≤ √q * L) :
    ‖triangle a b (mainWave J s) (mainWave K t)‖^2 ≤
      (96*b*L^2)^2 * ((1/p)*(1/q) + (1/q)*gapWeight j i) := by
  have hq := hp.trans hpq
  have hker := kernel_nonneg (ha.le.trans hab) hp hpq
  have hM := mul_le_mul hJ hK (mass_nonneg K) ((mass_nonneg J).trans hJ)
  have hu := (windows_bound ha hab ht hsep).trans (mul_le_mul_of_nonneg_right hM hker)
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  have he : (√p * L * (√q * L) * kernelBound b p q)^2 =
      ((48*b*L^2)^2/q) * (p * (1/(q-p)+1/p)^2) := by
    unfold kernelBound
    simp only [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]
    field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_left (scaled_gap hp hpq hij hd)
    (by positivity : 0 ≤ (48*b*L^2)^2/q)).trans ?_
  exact le_of_eq (by ring)

end
end TriangleSN15.Far
end SN15FarSquare


section SN15FarSteps
namespace TriangleSN15.Far
open Real
noncomputable section

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

theorem step (h : admissible N W T Γ) {i : ℕ} (hi : i < W) :
    T i < T (i+1) ∧ T (i+1) = min (T W) (T i + log N ^ 2 * √(T i)) :=
  h.2.2.1 i hi

theorem step_mono (h : admissible N W T Γ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W) :
    T i ≤ T j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (step h (i := k) (by omega)).1.le

/-- Between two window starts all steps are full. Only the step ending at
    T W can be clipped, and it is never used in this lower bound. -/
theorem step_gap (h : admissible N W T Γ) (hL : 1 ≤ log N ^ 2)
    {i j : ℕ} (hij : i ≤ j) (hj : j < W) :
    ((j:ℝ)-i)*√(T i) ≤ T j - T i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hkw : k < W := by omega
    have hlt : T (k+1) < T W := by
      have hh := step h hj
      exact hh.1.trans_le (hh.2.trans_le (min_le_left _ _))
    have he := (step h hkw).2
    have hu : T k + log N ^ 2 * √(T k) < T W := by
      by_contra! hn
      rw [min_eq_left hn] at he
      exact hlt.ne he
    rw [min_eq_right hu.le] at he
    have hm := sqrt_le_sqrt (step_mono h hik hkw.le)
    have hh := mul_le_mul_of_nonneg_right hL (sqrt_nonneg (T k))
    push_cast
    linarith [ih hkw]

theorem step_short (h : admissible N W T Γ) (h0 : 2 ≤ T 0)
    {η : ℝ} (he : 0 ≤ η) (hL : log N ^ 2 + 2 ≤ η * √(T 0))
    {i : ℕ} (hi : i < W) :
    T (i+1) + 2 ≤ T i + η * T i := by
  have hm := step_mono h (Nat.zero_le i) hi.le
  have ht : 1 ≤ T i := by linarith
  have hs : 1 ≤ √(T i) := Real.one_le_sqrt.mpr ht
  have hscale := hL.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm) he)
  have hh := mul_le_mul_of_nonneg_right hscale (sqrt_nonneg (T i))
  rw [mul_assoc η, Real.mul_self_sqrt (by linarith : 0 ≤ T i)] at hh
  have hu := (step h hi).2.trans_le (min_le_right _ _)
  linarith

end
end TriangleSN15.Far
end SN15FarSteps


section SN15FarSnap
namespace TriangleSN15.Far
open Real Finset TriangleSN15.Moment
noncomputable section

def signedSnap (δ c : ℝ) (neg : Bool) (y : ℝ) :=
  if neg then -snap δ c y else snap δ c y

theorem signed_range {δ y : ℝ} (hd : 0 < δ) (hd' : δ ≤ 2) (hy : 0 ≤ y)
    (c : ℝ) (neg : Bool) :
    y-1 ≤ |signedSnap δ c neg y| ∧ |signedSnap δ c neg y| ≤ y+1 := by
  have he : |signedSnap δ c neg y| = |snap δ c y| := by cases neg <;> simp [signedSnap]
  rw [he]
  have h : |snap δ c y - y| ≤ 1 := (snapped_distance y c δ hd).trans (by linarith)
  have hb := abs_abs_sub_abs_le_abs_sub (snap δ c y) y
  rw [abs_of_nonneg hy] at hb
  exact ⟨by linarith [(abs_le.mp (hb.trans h)).1],by linarith [(abs_le.mp (hb.trans h)).2]⟩

def block (Γ : Finset ℝ) (T : ℕ → ℝ) (i : ℕ) := znJ Γ (T i) (T (i+1))

theorem band_short {X η p q : ℝ} (hX : 0 < X) (he : 0 < η) (he' : η ≤ 1/3)
    (hq : 0 < q) (hfar : 100*η*q < q-p) :
    24*(X*(1+η) - X*(1-η))*q ≤ X*(1-η)*(q-p) := by
  have hd : 0 < q-p := lt_trans (by positivity) hfar
  have h1 := mul_le_mul_of_nonneg_right he' hd.le
  have hh : 48*η*q ≤ (1-η)*(q-p) := by linarith [show 0 < η*q by positivity]
  linarith [mul_le_mul_of_nonneg_left hh hX.le]

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ} {X η δ L : ℝ}

/- No phase or separation condition is imposed on individual ordinates.
    The far test uses the two left heights and works for either sign. -/
set_option maxHeartbeats 750000 in
theorem far_pair (h : admissible N W T Γ) (h0 : 2 ≤ T 0) (hl : 1 ≤ log N ^ 2)
    (hX : 0 < X) (he : 0 < η) (he' : η ≤ 1/3) (hd : 0 < δ) (hd' : δ ≤ 2)
    (hscale : log N ^ 2 + 2 ≤ η * √(T 0))
    (hM : ∀ k < W, mass (block Γ T k) ≤ √(T k) * L)
    {i j : ℕ} (hj : j < W) (hij : i < j) (hfar : 100*η*T j < T j - T i)
    (c d : ℝ) (σ τ : Bool) :
    ‖triangle (X*(1-η)) (X*(1+η))
      (mainWave (block Γ T i) (signedSnap δ c σ))
      (mainWave (block Γ T j) (signedSnap δ d τ))‖^2 ≤
      (96*(X*(1+η))*L^2)^2 *
        ((1/T i)*(1/T j) + (1/T j)*gapWeight j i) := by
  have hi := hij.trans hj
  have hp := h0.trans (step_mono h (Nat.zero_le i) hi.le)
  have hq := h0.trans (step_mono h (Nat.zero_le j) hj.le)
  have hq0 : 0 < T j := by linarith
  have hpq : T i < T j := by linarith [show 0 < 100*η*T j by positivity]
  have ha := mul_pos hX (by linarith : 0 < 1-η)
  have hab : X*(1-η) ≤ X*(1+η) := by nlinarith
  have hb : X*(1+η) ≤ 2*(X*(1-η)) := by nlinarith
  have hu := step_short h h0 he.le hscale hi
  have hv := step_short h h0 he.le hscale hj
  have ht (z) (hz : z ∈ block Γ T j) :
      T j/2 ≤ |signedSnap δ d τ z| ∧ |signedSnap δ d τ z| ≤ 2*T j := by
    obtain ⟨_,hz1,hz2⟩ := mem_filter.mp hz
    obtain ⟨hz3,hz4⟩ := signed_range hd hd' (by linarith : 0 ≤ z) d τ
    constructor <;> nlinarith
  refine square_bound ha hab (by linarith) hpq hij (step_gap h hl hij.le hj)
    (fun z hz => (half_pos hq0).trans_le (ht z hz).1) ?_ (hM i hi) (hM j hj)
  intro y hy z hz
  obtain ⟨_,hy1,hy2⟩ := mem_filter.mp hy
  obtain ⟨hzL,hzU⟩ := ht z hz
  obtain ⟨_,hz1,hz2⟩ := mem_filter.mp hz
  obtain ⟨hy3,hy4⟩ := signed_range hd hd' (by linarith : 0 ≤ y) c σ
  obtain ⟨hz3,_⟩ := signed_range hd hd' (by linarith : 0 ≤ z) d τ
  exact ⟨ha,hab,hb,hp,hpq,by linarith,hzL,hzU,
    by nlinarith [mul_le_mul_of_nonneg_left hpq.le he.le],band_short hX he he' hq0 hfar⟩

end
end TriangleSN15.Far
end SN15FarSnap


section SN15FarMass
/- SPDX-License-Identifier: Apache-2.0
The three estimates ynMain, ynCap and ynMass are adapted from Goldbach
community Conjectures.TriangleLogSaving.SN12, lines 293–354. The application
below keeps the local height instead of maximizing it over all windows. -/
namespace TriangleSN15.Far
open Finset TriangleSN15.Moment
noncomputable section

lemma ynMain {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hla : 12 ≤ Real.log a) :
    b-a ≤ znMain b-znMain a ∧ znMain b-znMain a ≤ (b-a)*Real.log b := by
  have ha0 : 0 < a := by linarith
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have h1 := Real.log_le_log ha0 hab
  have h2 := Real.log_nonneg hp
  have h3 : Real.log (2*Real.pi) ≤ 3 := by
    have h := Real.log_le_log (by positivity : 0 < 2*Real.pi)
      (show 2*Real.pi ≤ 2^3 by linarith [Real.pi_le_four])
    rw [Real.log_pow] at h
    norm_num at h;linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h4 : a*(Real.log b-Real.log a) ≤ b-a := by
    rw [← Real.log_div (ha0.trans_le hab).ne' ha0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le hab) ha0)
    rw [div_sub_one ha0.ne',le_div_iff₀ ha0] at h
    rwa [mul_comm]
  have he : znMain b-znMain a = ((b-a)*(Real.log b-Real.log (2*Real.pi)-1)+
      a*(Real.log b-Real.log a))/(2*Real.pi) := by
    rw [znMain,znMain,Real.log_div (ha0.trans_le hab).ne' (by positivity),
      Real.log_div ha0.ne' (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp]
    ring
  rw [he,le_div_iff₀ (by positivity)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left
      (show 2*Real.pi ≤ Real.log b-Real.log (2*Real.pi)-1 by linarith [Real.pi_le_four])
      (sub_nonneg.mpr hab),mul_nonneg ha0.le (sub_nonneg.mpr h1)]
  refine le_trans (b:=(b-a)*Real.log b/(2*Real.pi)) ?_
    (div_le_self (mul_nonneg (sub_nonneg.mpr hab) (by linarith)) hp)
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) h2]) (by positivity)

private lemma ynCap (Z : ZeroCount) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y)
    (hc : ((∑ y ∈ Γ, znM y:ℕ):ℝ) ≤ Real.sqrt N/4)
    (he : A+10 ≤ Real.sqrt N/4) : B ≤ Real.sqrt N := by
  have h := znDisc Z rh (by linarith : 3 ≤ A) hab Γ (fun y hy hy' =>
    (hg y).trans ⟨fun hh => hh.2.2,fun hh => ⟨hy,hy',hh⟩⟩)
  have heq : znJ Γ A B = Γ := filter_eq_self.mpr fun y hy =>
    ⟨((hg y).mp hy).1,((hg y).mp hy).2.1⟩
  rw [znCnt,heq] at h
  rw [Nat.cast_sum] at hc
  linarith [(abs_le.mp h).1,(ynMain ha hab hla).1,Real.log_le_log (by linarith) hab,
    Real.log_le_sub_one_of_pos (show 0 < B by linarith)]

private lemma ynMass (Z : ZeroCount) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {a b N : ℝ} (ha : 10 ≤ a) (hla : 12 ≤ Real.log a) (hab : a ≤ b) (hb : b ≤ N)
    (hs : b-a ≤ Real.log N^2*Real.sqrt a)
    (hg : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    znCnt Γ a b ≤ 2*Real.log N^3*Real.sqrt a := by
  have h1 := Real.log_le_log (by linarith : 0 < a) hab
  have h2 := Real.log_le_log (by linarith : 0 < b) hb
  have hl : 12 ≤ Real.log N := by linarith
  have h := znDisc Z rh (by linarith : 3 ≤ a) hab Γ hg
  have h3 := mul_le_mul hs h2 (by linarith) (by positivity)
  have h4 := one_le_pow₀ (by linarith : 1 ≤ Real.log N) (n:=2)
  have h5 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr (by linarith)
  have h6 : 2*Real.log N ≤ Real.log N^3*Real.sqrt a := by
    have hh : 2 ≤ Real.log N^2 := by nlinarith
    exact (show 2*Real.log N ≤ Real.log N^3 by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) h5)
  linarith [(abs_le.mp h).2,(ynMain ha hab hla).2]

theorem window_mass (Z : ZeroCount) (rh : RiemannHypothesis)
    {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ} (h : admissible N W T Γ)
    (hn : 100 ≤ N) (ha : 10 ≤ T 0) (hla : 12 ≤ Real.log (T 0))
    (hc : T 0 + 10 ≤ Real.sqrt N/4) :
    T W ≤ Real.sqrt N ∧ ∀ i < W,
      mass (block Γ T i) ≤ Real.sqrt (T i) * (2*Real.log N^3) := by
  have hn0 : 0 < (N:ℝ) := by positivity
  have hg : ∀ y : ℝ, y ∈ Γ ↔ T 0 < y ∧ y ≤ T W ∧ 0 < znM y := by
    rw [h.2.1]
    exact h.2.2.2.1
  have hm : (∑ y ∈ Γ,znM y) ≤
      ⌊Real.sqrt ((N:ℝ)/2*(1-(N:ℝ)^(-1/10:ℝ)))/4⌋₊ := h.2.2.2.2.2.1
  have he : 0 < (N:ℝ)^(-1/10:ℝ) := by positivity
  have hb : T W ≤ Real.sqrt N := by
    refine ynCap Z rh Γ ha hla (step_mono h (Nat.zero_le W) le_rfl) hg ?_ hc
    exact (Nat.cast_le.mpr hm).trans ((Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)))
  have hn1 : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hb1 : Real.sqrt N ≤ (N:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]
  refine ⟨hb,?_⟩
  intro i hi
  have low := step_mono h (Nat.zero_le i) hi.le
  have hnext : T (i+1) ≤ T W := step_mono h hi le_rfl
  have len : T (i+1) - T i ≤ Real.log N^2*Real.sqrt (T i) := by
    linarith [(step h hi).2.trans_le (min_le_right _ _)]
  rw [mul_comm]
  exact ynMass Z rh Γ (ha.trans low) (hla.trans (Real.log_le_log (by linarith) low))
    (step h hi).1.le (hnext.trans (hb.trans hb1)) len (by
      intro y hy hz
      rw [hg]
      exact ⟨fun h => h.2.2,fun h => ⟨low.trans_lt hy,hz.trans hnext,h⟩⟩)

end
end TriangleSN15.Far
end SN15FarMass


section SN15FarSum
namespace TriangleSN15.Far
open Finset Real
noncomputable section

theorem inverse_step {x y : ℝ} (hx : 1 ≤ x) (hy : √x ≤ y-x) :
    1/x ≤ 4 * (1/√x - 1/√y) := by
  have hs := Real.one_le_sqrt.mpr hx
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have hdiff : 1/3 ≤ √y - √x := by
    by_contra! h
    nlinarith [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le,
      mul_pos (by linarith : 0 < √x+1/3-√y) (by positivity : 0 < √x+1/3+√y)]
  have h1 : √y ≤ 4*√x*(√y-√x) := by
    nlinarith [mul_le_mul_of_nonneg_left hdiff (by linarith : 0 ≤ 4*√x-1)]
  have h2 := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg x)
  rw [show 1/x = 1/(√x)^2 by rw [Real.sq_sqrt hp.le]]
  field_simp
  linarith

theorem inverse_sum {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}
    (h : admissible N W T Γ) (ha : 1 ≤ T 0) (hl : 1 ≤ log N ^ 2) :
    (∑ i ∈ range W, 1/T i) ≤ 4/√(T 0) := by
  let F := fun i => if i < W then 1/√(T i) else 0
  have ht (i) (hi : i ∈ range W) : 1/T i ≤ 4*F i - 4*F (i+1) := by
    have h0 := mem_range.mp hi
    have h1 := ha.trans (step_mono h (Nat.zero_le i) h0.le)
    unfold F
    rw [ite_eq_left h0]
    by_cases h2 : i+1 < W
    · rw [ite_eq_left h2, ← mul_sub]
      have hh := step_gap h hl (Nat.le_succ i) h2
      push_cast at hh
      rw [add_sub_cancel_left, one_mul] at hh
      exact inverse_step h1 hh
    · rw [ite_eq_right h2,mul_zero,sub_zero,mul_one_div]
      have hp : 0 < T i := by linarith
      rw [div_le_div_iff₀ hp (sqrt_pos_of_pos hp)]
      nlinarith [Real.sq_sqrt hp.le]
  refine (sum_le_sum ht).trans ?_
  rw [sum_range_sub' (fun i => 4 * F i)]
  simp [F,h.1,div_eq_mul_inv]

/-- A bound for all pairs supported on the far region. -/
theorem far_energy {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ} {C : ℕ → ℕ → ℂ} {U : ℝ}
    (h : admissible N W T Γ) (ha : 1 ≤ T 0) (hl : 1 ≤ log N ^ 2) (hU : 0 ≤ U)
    (hp : ∀ j < W, ∀ i < j,
      ‖C i j‖^2 ≤ U*((1/T i)*(1/T j)+(1/T j)*gapWeight j i)) :
    (∑ j ∈ range W, ∑ i ∈ range j, ‖C i j‖^2) ≤ U * (20/√(T 0)) := by
  let x := fun i => if i < W then 1/T i else 0
  have hx (i) : 0 ≤ x i := by
    unfold x
    split
    · next hi => exact one_div_nonneg.mpr (by linarith [step_mono h (Nat.zero_le i) hi.le])
    · exact le_rfl
  have h0 := Real.one_le_sqrt.mpr ha
  have hs : (∑ i ∈ range W, x i) ≤ 4/√(T 0) := by
    refine le_trans (le_of_eq ?_) (inverse_sum h ha hl)
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have hsq : (∑ i ∈ range W, x i)^2 ≤ 4 * ∑ i ∈ range W, x i := by
    have hh : (∑ i ∈ range W, x i) ≤ 4 :=
      hs.trans (div_le_self (by norm_num) h0)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hh (sum_nonneg fun i _ => hx i)
  apply energy_le
  refine ⟨U,0,fun _ => 0,x,fun _ _ => false,hU,le_rfl,fun _ => le_rfl,hx,?_,?_⟩
  · intro j hj i hi
    simpa [x,hj,hi.trans hj] using hp j hj i hi
  · apply mul_le_mul_of_nonneg_left _ hU
    simp [budget]
    rw [show 20 / √(T 0) = 5*(4 / √(T 0)) by ring]
    linarith only [hs,hsq]

end
end TriangleSN15.Far
end SN15FarSum


section SN15FarFinal
namespace TriangleSN15.Far
open Finset Real Filter TriangleSN15.Moment
noncomputable section

/-- Continuous triangle on far pairs, zero otherwise. Phases and signs may
    vary independently with the pair. -/
def farTerm (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (c d : ℕ → ℕ → ℝ)
    (σ τ : ℕ → ℕ → Bool) (i j : ℕ) : ℂ :=
  let X := (N:ℝ)/2
  let η := (N:ℝ)^(-1/10:ℝ)
  let δ := 2*π/log X
  if 100*η*T j < T j - T i then
    triangle (X*(1-η)) (X*(1+η))
      (mainWave (block Γ T i) (signedSnap δ (c i j) (σ i j)))
      (mainWave (block Γ T j) (signedSnap δ (d i j) (τ i j)))
  else 0

set_option maxHeartbeats 750000 in
theorem far_total (Z : ZeroCount) (rh : RiemannHypothesis)
    {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}
    (hN : Large N) (h : admissible N W T Γ)
    (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool) :
    (∑ j ∈ range W, ∑ i ∈ range j, ‖farTerm N T Γ c d σ τ i j‖^2) ≤
      2949120 * (N:ℝ)^2 * log N^12 / (N:ℝ)^(1/8:ℝ) := by
  let X := (N:ℝ)/2
  let η := (N:ℝ)^(-1/10:ℝ)
  let U := (96*(X*(1+η))*(2*log N^3)^2)^2
  obtain ⟨hn,ha,hla,hcap,hx,hl,he,hscale⟩ := hN
  have h0 := h.2.1
  rw [← h0] at ha hla hcap hscale
  have hpos : (0:ℝ) < N := by positivity
  have hx0 : 0 < X := by unfold X; positivity
  have heta : 0 < η := by unfold η; positivity
  have hlog : 0 < log X := pi_pos.trans_le hx
  have hδ : 0 < 2*π/log X := by positivity
  have hδ' : 2*π/log X ≤ 2 := (div_le_iff₀ hlog).mpr (by linarith)
  have hM := (window_mass Z rh h hn ha hla hcap).2
  have hU : 0 ≤ U := sq_nonneg _
  have hp (j) (hj : j < W) (i) (hi : i < j) :
      ‖farTerm N T Γ c d σ τ i j‖^2 ≤
        U*((1/T i)*(1/T j)+(1/T j)*gapWeight j i) := by
    unfold farTerm
    dsimp only
    split
    · next hfar =>
        exact far_pair h (by linarith) hl hx0 heta he hδ hδ' hscale hM hj hi hfar
          (c i j) (d i j) (σ i j) (τ i j)
    · have hti : 0 < T i := by linarith [step_mono h (Nat.zero_le i) (hi.trans hj).le]
      have htj : 0 < T j := by linarith [step_mono h (Nat.zero_le j) hj.le]
      have hg : 0 ≤ gapWeight j i := by
        linarith [gapWeight_lower hi,show (0:ℝ) ≤ 1/((j:ℝ)-i)^2 by positivity]
      rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  refine (far_energy h (by linarith) hl hU hp).trans ?_
  have hb : X*(1+η) ≤ (N:ℝ) := by
    change η ≤ 1/3 at he
    unfold X
    nlinarith
  have hroot : √(T 0) = (N:ℝ)^(1/8:ℝ) := by
    rw [h0,Real.sqrt_eq_rpow,← Real.rpow_mul hpos.le]
    norm_num
  have hu : U ≤ (96*(N:ℝ)*(2*log N^3)^2)^2 := by
    unfold U
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 96)) (sq_nonneg _)) 2
  rw [hroot]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 20/(N:ℝ)^(1/8:ℝ))).trans ?_
  exact le_of_eq (by ring)

theorem eventually_far (Z : ZeroCount) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ W T Γ, admissible N W T Γ →
    ∀ (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool),
    (∑ j ∈ range W, ∑ i ∈ range j, ‖farTerm N T Γ c d σ τ i j‖^2) ≤
      2949120 * (N:ℝ)^2 * log N^12 / (N:ℝ)^(1/8:ℝ) :=
  eventually_large.mono (fun _ hn _ _ _ h => far_total Z rh hn h)

end
end TriangleSN15.Far
end SN15FarFinal


section SN15MoveMixed
namespace TriangleSN15.Move
open MeasureTheory Finset ArithmeticFunction TriangleSN15.Far
noncomputable section

def atom (f : ℝ → ℂ) (n : ℕ) := (vonMangoldt n : ℂ) * f n

def cut (I : Finset ℕ) (f : ℝ → ℂ) (u : ℝ) :=
  ∑ n ∈ I, if (n:ℝ) ≤ u then atom f n else 0

def discrete (N : ℕ) (I : Finset ℕ) (f g : ℝ → ℂ) :=
  ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then
    ((vonMangoldt n * vonMangoldt m : ℝ):ℂ) * f n * g m else 0

def mixed (a b : ℝ) (I : Finset ℕ) (f g : ℝ → ℂ) :=
  ∑ m ∈ I, (∫ x in a..(a+b-m), f x) * atom g m

theorem atom_norm (f : ℝ → ℂ) (n : ℕ) :
    ‖atom f n‖ = vonMangoldt n * ‖f n‖ := by
  rw [atom,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]

theorem discrete_cols {N : ℕ} {a b : ℝ} (he : a+b = N) (I : Finset ℕ)
    (f g : ℝ → ℂ) :
    discrete N I f g = ∑ m ∈ I, cut I f (a+b-m) * atom g m := by
  unfold discrete cut
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun n _ => ?_
  have hn : (n:ℝ) ≤ a+b-m ↔ n+m ≤ N := by
    rw [he,le_sub_iff_add_le]
    exact_mod_cast Iff.rfl
  simp only [hn,atom,Complex.ofReal_mul]
  split <;> ring

def rowTerm (a b : ℝ) (f g : ℝ → ℂ) (m : ℕ) : ℝ → ℂ :=
  (Set.Iic (a+b-m)).indicator (fun x => f x * atom g m)

theorem row_integrable {a b : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc a b))
    (g : ℝ → ℂ) (m : ℕ) : IntegrableOn (rowTerm a b f g m) (Set.Ioc a b) :=
  ((hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_const
    (atom g m)).indicator measurableSet_Iic

theorem mixed_rows {a b : ℝ} {I : Finset ℕ} {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc a b))
    (hI : ∀ n ∈ I, (n:ℝ) ∈ Set.Icc a b) (g : ℝ → ℂ) :
    IntegrableOn (fun x => f x * cut I g (a+b-x)) (Set.Ioc a b) ∧
    mixed a b I f g = ∫ x in Set.Ioc a b, f x * cut I g (a+b-x) := by
  have he : (fun x => f x * cut I g (a+b-x)) =
      fun x => ∑ m ∈ I, rowTerm a b f g m x := by
    funext x
    rw [cut,Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have hh : (m:ℝ) ≤ a+b-x ↔ x ≤ a+b-m := by constructor <;> intro <;> linarith
    simp [rowTerm,Set.indicator,hh,mul_ite]
  rw [he]
  have hi := fun m (_ : m ∈ I) => row_integrable hf g m
  refine ⟨integrable_finsetSum I hi,?_⟩
  rw [integral_finsetSum I hi]
  refine sum_congr rfl fun m hm => ?_
  have hx := reflect_mem (hI m hm)
  have hset : Set.Ioc a b ∩ Set.Iic (a+b-m) = Set.Ioc a (a+b-m) := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hx.2⟩,h.2⟩⟩
  rw [rowTerm,setIntegral_indicator measurableSet_Iic,hset,
    ← intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_mul_const]

end
end TriangleSN15.Move
end SN15MoveMixed


section SN15MoveReplace
namespace TriangleSN15.Move
open MeasureTheory Finset ArithmeticFunction TriangleSN15.Far
noncomputable section

def PrefixBound (I : Finset ℕ) (a b : ℝ) (f : ℝ → ℂ) (E : ℝ) :=
  ∀ u ∈ Set.Icc a b, ‖cut I f u - ∫ x in a..u, f x‖ ≤ E

theorem first_swap {N : ℕ} {a b E : ℝ} {I : Finset ℕ} {f : ℝ → ℂ}
    (he : a+b = N) (hI : ∀ n ∈ I, (n:ℝ) ∈ Set.Icc a b)
    (hcut : PrefixBound I a b f E) (g : ℝ → ℂ) :
    ‖discrete N I f g - mixed a b I f g‖ ≤ E * ∑ m ∈ I, vonMangoldt m * ‖g m‖ := by
  rw [discrete_cols he,mixed,← sum_sub_distrib,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun m hm => ?_
  rw [← sub_mul,norm_mul,← atom_norm]
  exact mul_le_mul_of_nonneg_right (hcut _ (reflect_mem (hI m hm))) (norm_nonneg _)

theorem second_swap {a b E : ℝ} {I : Finset ℕ} {f g : ℝ → ℂ} (hab : a ≤ b)
    (hI : ∀ n ∈ I, (n:ℝ) ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hcut : PrefixBound I a b g E) :
    ‖mixed a b I f g - triangle a b f g‖ ≤ (∫ x in Set.Ioc a b, ‖f x‖) * E := by
  obtain ⟨hi,hrow⟩ := mixed_rows hf hI g
  have hc : ContinuousOn (fun y => ∫ v in a..y, g v) (Set.Icc a b) := by
    have hh := intervalIntegral.continuousOn_primitive_interval'
      (hg.intervalIntegrable_of_Icc (μ := volume) hab) (a := a) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hab] at hh
  have hj : IntegrableOn (fun x => f x * ∫ y in a..(a+b-x), g y) (Set.Ioc a b) :=
    (hf.mul (hc.comp (continuousOn_const.sub continuousOn_id)
      (fun _ hx => reflect_mem hx))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hrow,triangle,intervalIntegral.integral_of_le hab,← integral_sub hi hj,
    ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  have hk : IntegrableOn (fun x => ‖f x‖ * E) (Set.Ioc a b) :=
    (hf.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_const E
  refine setIntegral_mono_on (hi.sub hj).norm hk measurableSet_Ioc ?_
  intro x hx
  change ‖f x * cut I g (a+b-x) - f x * (∫ y in a..(a+b-x), g y)‖ ≤ ‖f x‖ * E
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (hcut _ (reflect_mem ⟨hx.1.le,hx.2⟩)) (norm_nonneg _)

/-- The two replacements cost one first moment each. -/
theorem replace_both {N : ℕ} {a b E F : ℝ} {I : Finset ℕ} {f g : ℝ → ℂ}
    (hab : a ≤ b) (he : a+b = N) (hI : ∀ n ∈ I, (n:ℝ) ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hc : PrefixBound I a b f E) (hd : PrefixBound I a b g F) :
    ‖discrete N I f g - triangle a b f g‖ ≤
      E * (∑ m ∈ I, vonMangoldt m * ‖g m‖) + (∫ x in Set.Ioc a b, ‖f x‖) * F :=
  (norm_sub_le_norm_sub_add_norm_sub _ (mixed a b I f g) _).trans
    (add_le_add (first_swap he hI hc g) (second_swap hab hI hf hg hd))

end
end TriangleSN15.Move
end SN15MoveReplace


section SN15MoveAxis
namespace TriangleSN15.Move
open Finset MeasureTheory Real TriangleSN15.Prime TriangleSN15.Far
noncomputable section

def covers (I : Finset ℕ) (a b : ℝ) :=
  ∀ n : ℕ, n ∈ I ↔ a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b

theorem wt_log {x : ℝ} (hx : 0 < x) : wt (log x) = (√x)⁻¹ := by
  rw [wt,neg_div,Real.exp_neg,Real.exp_half,Real.exp_log hx]

theorem phase_flip (s t : ℝ) : phase s t = phase t s := by
  unfold phase
  rw [mul_comm s t]

theorem density_axis {a u : ℝ} (ha : 0 < a) (hu : a ≤ u) (s : ℝ) :
    (∫ v in log a..log u, realDensity s v) = ∫ x in a..u, tone s x := by
  have hx (x) (hh : x ∈ Set.uIcc a u) : 0 < x := by
    rw [Set.uIcc_of_le hu] at hh
    exact ha.trans_le hh.1
  have hc : Continuous (realDensity s) := by
    have h := raw_cont s
    unfold realDensity wt
    fun_prop
  have he := intervalIntegral.integral_deriv_smul_comp (f := log) (f' := fun x => x⁻¹)
    (a := a) (b := u) (fun x h => Real.hasDerivAt_log (hx x h).ne')
    (continuousOn_id.inv₀ fun x h => (hx x h).ne') hc
  rw [← he]
  refine intervalIntegral.integral_congr fun x h => ?_
  dsimp only [Function.comp_apply]
  rw [realDensity,raw,Real.exp_log (hx x h),wt_log (hx x h),phase_flip s,
    tone,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_inv]
  have hn := Complex.ofReal_ne_zero.mpr (hx x h).ne'
  rw [div_eq_mul_inv]
  field_simp

theorem pts_log (A j : ℕ) : pts A j = log ((A+1+j:ℕ):ℝ) := by
  unfold pts mesh
  push_cast
  congr 1
  ring

theorem atom_axis (A j : ℕ) (s : ℝ) : realAtoms A s j = atom (tone s) (A+1+j) := by
  have hp : 0 < ((A+1+j:ℕ):ℝ) := by positivity
  rw [realAtoms,lam,pts_log,wt_log hp,Complex.ofReal_inv,phase_flip s,atom,tone,div_eq_mul_inv,
    mul_assoc]

theorem grid_cut {A n : ℕ} {I : Finset ℕ} {a b u : ℝ} (ha : (A:ℝ) < a)
    (hb : b ≤ (A:ℝ)+n) (hI : covers I a b) (hu : u ∈ Set.Icc a b) (s : ℝ) :
    (∑ j ∈ range n, if pts A j ∈ Set.Icc (log a) (log u) then realAtoms A s j else 0) =
      cut I (tone s) u := by
  have ha0 := lt_of_le_of_lt (Nat.cast_nonneg A) ha
  have hu0 := ha0.trans_le hu.1
  have hpts (j : ℕ) : pts A j ∈ Set.Icc (log a) (log u) ↔
      a ≤ ((A+1+j:ℕ):ℝ) ∧ ((A+1+j:ℕ):ℝ) ≤ u := by
    have hj : 0 < ((A+1+j:ℕ):ℝ) := by positivity
    rw [pts_log,Set.mem_Icc,log_le_log_iff ha0 hj,log_le_log_iff hj hu0]
  unfold cut
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => A+1+j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl,hr⟩ := (hpts j).mp (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨(hI _).mpr ⟨hl,hr.trans hu.2⟩,hr⟩
  · intro i _ j _ h
    omega
  · intro k hk
    obtain ⟨hki,hku⟩ := mem_filter.mp hk
    obtain ⟨hka,hkb⟩ := (hI k).mp hki
    have h1 : A < k := by exact_mod_cast ha.trans_le hka
    have h2 : k ≤ A+n := by exact_mod_cast hkb.trans hb
    have he : A+1+(k-(A+1)) = k := by omega
    refine ⟨k-(A+1), mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩, he⟩
    rw [hpts,he]
    exact ⟨hka,hku⟩
  · exact fun j _ => atom_axis A j s

theorem closed_axis {A n : ℕ} {I : Finset ℕ} {a b u : ℝ} (ha : (A:ℝ) < a)
    (hb : b ≤ (A:ℝ)+n) (hI : covers I a b) (hu : u ∈ Set.Icc a b) (s : ℝ) :
    closedError A n s (log a) (log u) = cut I (tone s) u - ∫ x in a..u, tone s x := by
  rw [closedError,grid_cut ha hb hI hu,density_axis (lt_of_le_of_lt (Nat.cast_nonneg A) ha) hu.1]

end
end TriangleSN15.Move
end SN15MoveAxis


section SN15MovePrefix
namespace TriangleSN15.Move
open Finset MeasureTheory Real TriangleSN15.Prime TriangleSN15.Far TriangleSN15.Moment
noncomputable section

def key (y : ℝ) : ℤ := (⌈y⌉₊ : ℤ)
def price (P : ℤ → ℝ) (y : ℝ) := |P (key y)| + |P (-key y)|
def cost (P : ℤ → ℝ) (J : Finset ℝ) := ∑ y ∈ J, (znM y:ℝ) * price P y

theorem cost_nonneg (P : ℤ → ℝ) (J : Finset ℝ) : 0 ≤ cost P J := by
  unfold cost price
  exact sum_nonneg fun y _ => by positivity

/-- Exactly the pointwise conclusion supplied by RealEstimate. -/
def Centre (A n : ℕ) (S : Finset ℤ) (z h : ℝ) (P : ℤ → ℝ) :=
  ∀ k ∈ S, ∀ s : ℝ, |s-k| ≤ 2 → ∀ x y, z ≤ x → x ≤ y → y ≤ z+h →
    ‖closedError A n s x y‖ ≤ P k

structure Fits (A n : ℕ) (a b z h : ℝ) : Prop where
  low : (A:ℝ) < a
  high : b ≤ (A:ℝ)+n
  left : z ≤ log a
  right : log b ≤ z+h

variable {A n : ℕ} {I : Finset ℕ} {S : Finset ℤ} {P : ℤ → ℝ} {a b z h δ : ℝ}

theorem tone_cut (hc : Centre A n S z h P) (hf : Fits A n a b z h)
    (hI : covers I a b) {y : ℝ} (hy : 0 ≤ y) (hk : key y ∈ S ∧ -key y ∈ S)
    (hd : 0 < δ) (hd' : δ ≤ 2) (c : ℝ) (σ : Bool) :
    PrefixBound I a b (tone (signedSnap δ c σ y)) (price P y) := by
  intro u hu
  rw [← closed_axis hf.low hf.high hI hu]
  have ha := (Nat.cast_nonneg A).trans_lt hf.low
  have hx := log_le_log ha hu.1
  have hu' := (log_le_log (ha.trans_le hu.1) hu.2).trans hf.right
  have hs : |snap δ c y-y| ≤ 1 := (snapped_distance y c δ hd).trans (by linarith)
  have hk' : |snap δ c y - (key y:ℝ)| ≤ 2 := by
    unfold key
    push_cast
    rw [abs_le] at hs ⊢
    constructor <;> linarith [Nat.ceil_lt_add_one hy,Nat.le_ceil y]
  cases σ
  · exact (hc _ hk.1 _ hk' _ _ hf.left hx hu').trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · have hh : |-snap δ c y - ((-key y:ℤ):ℝ)| ≤ 2 := by
      rw [Int.cast_neg,neg_sub_neg,abs_sub_comm]
      exact hk'
    exact (hc _ hk.2 _ hh _ _ hf.left hx hu').trans
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem wave_cut (J : Finset ℝ) (I : Finset ℕ) (s : ℝ → ℝ) (u : ℝ) :
    cut I (mainWave J s) u = ∑ y ∈ J, Moment.multiplicity y * cut I (tone (s y)) u := by
  unfold cut
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := J)]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : (m:ℝ) ≤ u
  · simp only [hm,↓reduceIte,atom,wave_sum,Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  · simp [hm]

theorem wave_prefix (hc : Centre A n S z h P) (hf : Fits A n a b z h)
    (hI : covers I a b) {J : Finset ℝ}
    (hy : ∀ y ∈ J, 0 ≤ y ∧ key y ∈ S ∧ -key y ∈ S)
    (hd : 0 < δ) (hd' : δ ≤ 2) (c : ℝ) (σ : Bool) :
    PrefixBound I a b (mainWave J (signedSnap δ c σ)) (cost P J) := by
  intro u hu
  have ha := (Nat.cast_nonneg A).trans_lt hf.low
  rw [wave_cut, wave_inner ha hu.1, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun y hj => ?_
  rw [← mul_sub,norm_mul,show ‖Moment.multiplicity y‖ = (znM y:ℝ) by simp [Moment.multiplicity]]
  exact mul_le_mul_of_nonneg_left
    (tone_cut hc hf hI (hy y hj).1 (hy y hj).2 hd hd' c σ u hu) (Nat.cast_nonneg _)

theorem wave_cont (J : Finset ℝ) (s : ℝ → ℝ) (ha : 0 < a) :
    ContinuousOn (mainWave J s) (Set.Icc a b) := by
  simp_rw [show mainWave J s = fun x => ∑ y ∈ J, Moment.multiplicity y * tone (s y) x
    from funext (wave_sum J s)]
  exact continuousOn_finsetSum J fun y _ => continuousOn_const.mul (tone_cont _ ha)

end
end TriangleSN15.Move
end SN15MovePrefix


section SN15MoveBins
namespace TriangleSN15.Move
open Real Finset TriangleSN15.Far TriangleSN15.Moment
noncomputable section

variable {Γ : Finset ℝ} {T : ℕ → ℝ} {N W : ℕ}

/-- The multiplicity in one ceiling bin. Clipping by both ends of the
    complete zero table is necessary for its two boundary bins. -/
theorem unit_mass (Z : ZeroCount) (rh : RiemannHypothesis)
    (h : admissible N W T Γ) (h0 : 10 ≤ T 0) (hb : T W ≤ N) (k : ℤ) :
    mass (Γ.filter fun y => key y = k) ≤ 3*log N + 12 := by
  let J := Γ.filter fun y => key y = k
  have hg : ∀ y : ℝ, y ∈ Γ ↔ T 0 < y ∧ y ≤ T W ∧ 0 < znM y := by
    rw [h.2.1]
    exact h.2.2.2.1
  by_cases hj : J.Nonempty
  · let a := max (T 0) ((k:ℝ)-1)
    let b := min (T W) (k:ℝ)
    have hbounds (y) (hy : y ∈ J) : a < y ∧ y ≤ b := by
      obtain ⟨hy',hk⟩ := mem_filter.mp hy
      obtain ⟨h1,h2,_⟩ := (hg y).mp hy'
      have he : (k:ℝ) = (⌈y⌉₊:ℝ) := by rw [← hk]; simp [key]
      exact ⟨max_lt h1 (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y)]),
        le_min h2 (by linarith [Nat.le_ceil y])⟩
    obtain ⟨y,hy⟩ := hj
    have hab := (hbounds y hy).1.le.trans (hbounds y hy).2
    have h1 : T 0 ≤ a := le_max_left _ _
    have h2 : b ≤ T W := min_le_left _ _
    have ha : 0 < a := by linarith
    have hw : b-a ≤ 1 := by
      linarith [show b ≤ (k:ℝ) from min_le_right _ _,show (k:ℝ)-1 ≤ a from le_max_right _ _]
    have hd := znDisc Z rh (by linarith : 3 ≤ a) hab Γ (fun u hu hv =>
      (hg u).trans ⟨fun hh => hh.2.2,fun hh => ⟨h1.trans_lt hu,hv.trans h2,hh⟩⟩)
    have hla := log_le_log ha hab
    have hlb := log_le_log (ha.trans_le hab) (h2.trans hb)
    have hlog : 0 ≤ log a := log_nonneg (by linarith)
    have hd' : znD a ≤ log a := by
      have hpi : 1 ≤ 2*π := by linarith [pi_gt_three]
      unfold znD
      rw [log_div ha.ne' (by positivity)]
      exact (div_le_div_of_nonneg_right (sub_le_self _ (log_nonneg hpi)) (by positivity)).trans
        (div_le_self hlog hpi)
    have hh := mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr hab)
    have ht := (abs_le.mp (tangent ha hab (le_refl b))).2
    have hs : (b-a)^2/a ≤ 1 := by rw [div_le_iff₀ ha]; nlinarith
    have hsub : J ⊆ znJ Γ a b := fun u hu =>
      mem_filter.mpr ⟨(mem_filter.mp hu).1,hbounds u hu⟩
    refine (mass_mono hsub).trans ?_
    change znCnt Γ a b ≤ _
    linarith [(abs_le.mp hd).2,mul_le_mul_of_nonneg_right hw hlog,log_natCast_nonneg N]
  · change mass J ≤ _
    rw [not_nonempty_iff_eq_empty.mp hj,mass,sum_empty]
    linarith [log_natCast_nonneg N]

theorem disjoint_blocks (h : admissible N W T Γ) :
    (↑(range W) : Set ℕ).PairwiseDisjoint (block Γ T) := by
  intro i hi j hj hne
  rw [mem_coe,mem_range] at hi hj
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hy
  obtain ⟨_,hc,hd⟩ := mem_filter.mp hy'
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact hc.not_ge (hb.trans (step_mono h hij hj.le))
  exact ha.not_ge (hd.trans (step_mono h hji hi.le))

theorem blocks_le (h : admissible N W T Γ) (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ i ∈ range W, ∑ y ∈ block Γ T i, f y) ≤ ∑ y ∈ Γ, f y := by
  rw [← sum_biUnion (disjoint_blocks h)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y)
  intro y hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
  exact (mem_filter.mp hi).1

end
end TriangleSN15.Move
end SN15MoveBins


section SN15MoveScale
namespace TriangleSN15.Move
open Real Filter TriangleSN15.Moment TriangleSN15.Far
noncomputable section

def Ready (N : ℕ) : Prop :=
  Large N ∧ 2 ≤ log N ∧
  let η := (N:ℝ)^(-1/10:ℝ)
  let A := (N:ℝ)^(1/4:ℝ)
  1 ≤ (N:ℝ)/2 * η ∧ η * log N^4 ≤ 1 ∧ η^3 * A * log N^10 ≤ 1

set_option maxHeartbeats 650000 in
theorem eventually_ready : ∀ᶠ N : ℕ in atTop, Ready N := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have small (m : ℕ) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(-r) * log N^m ≤ 1 := by
    have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) hr).bound (by norm_num : (0:ℝ)<1)
    filter_upwards [eventually_ge_atTop 1, hn.eventually h] with N hN he
    have hp : (0:ℝ) < N := by positivity
    rw [Real.rpow_neg hp.le,inv_mul_le_iff₀ (by positivity : 0 < (N:ℝ)^r), mul_one]
    rw [Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,one_mul,
      abs_of_nonneg (Real.rpow_nonneg hp.le _)] at he
    exact (le_abs_self _).trans he
  filter_upwards [eventually_large, hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 2),
    hn.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).eventually_ge_atTop 2),
    small 4 (by norm_num : (0:ℝ)<1/10),small 10 (by norm_num : (0:ℝ)<1/20)]
    with N hn0 hl hx h4 h10
  have hN := hn0.1
  have hp : (0:ℝ) < N := by positivity
  refine ⟨hn0,hl,?_,?_,?_⟩
  · have he : (N:ℝ)*(N:ℝ)^(-1/10:ℝ) = (N:ℝ)^(9/10:ℝ) := by
      rw [show (9/10:ℝ) = 1+ -1/10 by norm_num,Real.rpow_add hp,Real.rpow_one]
    linarith
  · rw [neg_div]
    exact h4
  · rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      show (-1/10:ℝ)*(↑(3:ℕ)) + 1/4 = -(1/20) by norm_num]
    exact h10

theorem count_scale {a b N : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (hl : 2 ≤ log N) (hw : b-a ≤ log N^2 * √a) :
    |znD a| ≤ log N ∧ 0 ≤ countCost a b ∧ countCost a b ≤ 15*log N^4 := by
  have ha0 : 0 < a := by linarith
  have hπ : 1 ≤ 2*π := by linarith [pi_gt_three]
  have h1 := log_le_log ha0 hab
  have h2 := log_le_log (ha0.trans_le hab) hb
  have h3 := log_nonneg (by linarith : 1 ≤ a)
  have h4 := log_nonneg (by linarith : 1 ≤ b)
  have hd : |znD a| ≤ log N := by
    have h0 := log_nonneg (show 1 ≤ a/(2*π) by
      rw [le_div_iff₀ (by positivity : 0 < 2*π)]; linarith [pi_le_four])
    rw [znD,abs_of_nonneg (div_nonneg h0 (by positivity))]
    refine (div_le_self h0 hπ).trans ?_
    rw [log_div ha0.ne' (by positivity)]
    linarith [log_nonneg hπ]
  have he : (b-a)^2/a ≤ log N^4 := by
    rw [div_le_iff₀ ha0]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hab) hw 2
    rw [mul_pow,Real.sq_sqrt ha0.le] at hs
    linarith
  refine ⟨hd,?_,?_⟩
  · unfold countCost
    positivity
  · have ht : log N ≤ log N^4 := le_self_pow₀ (by linarith) (by decide)
    unfold countCost
    linarith

set_option maxHeartbeats 600000 in
theorem moment_scale {a b N η A : ℝ} (hN : 100 ≤ N)
    (hl : 2 ≤ log N) (ha : 10 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (hw : b-a ≤ log N^2 * √a) (hA : √a ≤ A)
    (he : 0 < η) (he' : η ≤ 1/3)
    (h4 : η * log N^4 ≤ 1) (h10 : η^3*A*log N^10 ≤ 1) :
    momentBound (b-a+2) (znD a) (countCost a b) (2*η) ≤ 50000 * log N^2 := by
  obtain ⟨hd,hp,hc⟩ := count_scale ha hab hb hl hw
  have hl0 : 0 < log N := by linarith
  have hN0 : 0 < N := by linarith
  have hs := one_le_sqrt.mpr (by linarith : 1 ≤ a)
  have hA0 : 0 < A := by linarith
  have hD : 0 ≤ b-a+2 := by linarith
  have ht : b-a+2 ≤ 3*A*log N^2 := by
    have hh := mul_le_mul_of_nonneg_left hA (sq_nonneg (log N))
    have hu := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ A)
      (by nlinarith : 1 ≤ log N^2)
    linarith
  have hlog : log (1+2*η*(b-a+2)) ≤ 2*log N := by
    have h := log_le_log (by positivity : 0 < 1+2*η*(b-a+2))
      (by nlinarith only [hN,ha,hb,mul_le_mul_of_nonneg_right he' hD,
        sq_nonneg (N-1)] : 1+2*η*(b-a+2) ≤ N^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hsmall : 0 ≤ log (1+2*η*(b-a+2)) :=
    log_nonneg (le_add_of_nonneg_right (by positivity))
  have hmain : 6*|znD a| * log (1+2*η*(b-a+2)) ≤ 6*log N*(2*log N) := by gcongr
  have he1 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(2*η))
  have he2 : (2*η)^3 * (2*π*(countCost a b ^ 2 * (b-a+2))) ≤
      (2*η)^3 * (2*4*((15*log N^4)^2*(3*A*log N^2))) := by
    have := pi_le_four
    gcongr
  unfold momentBound
  linarith only [hmain,he1,he2,h4,h10,show 4 ≤ log N^2 by nlinarith]

end
end TriangleSN15.Move
end SN15MoveScale


section SN15MoveSize
namespace TriangleSN15.Move
open Real TriangleSN15.Moment
noncomputable section

def firstLimit (N : ℕ) := 500000 * √N * log N^4

theorem firstLimit_pos (N : ℕ) : 0 ≤ firstLimit N := by unfold firstLimit; positivity

theorem band_size (N : ℕ) (X η : ℝ) : ((band N X η).card:ℝ) ≤ N := by
  have hc := Finset.card_le_card (Finset.filter_subset (s := Finset.Icc 1 N)
    (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η)))
  rw [Nat.card_Icc] at hc
  unfold band
  exact_mod_cast hc.trans (by omega : N+1-1 ≤ N)

theorem div_sqrt {N p : ℝ} (hN : 0 < N) (hp : N/4 ≤ p) :
    N / √p ≤ 2 * √N := by
  have hpos : 0 < p := by linarith
  have hs : √N ≤ 2 * √p := by
    nlinarith [sq_sqrt hN.le,sq_sqrt hpos.le,sqrt_nonneg p,sqrt_nonneg N]
  rw [div_le_iff₀ (sqrt_pos_of_pos hpos)]
  nlinarith [mul_le_mul_of_nonneg_left hs (sqrt_nonneg N),sq_sqrt hN.le]

theorem sampling_cost {M b p N : ℝ} (hN : 100 ≤ N) (hl : 2 ≤ log N) (hb : 0 ≤ b)
    (hb' : b ≤ √N) (hm : M ≤ √N*(2*log N^3)) (hp : N/4 ≤ p) :
    (b+1) * M / p ≤ 16*log N^3 := by
  have h0 : 0 < N := by linarith
  have h1 := one_le_sqrt.mpr (by linarith : 1 ≤ N)
  have h2 : 0 < log N := by linarith
  rw [div_le_iff₀ (by linarith : 0 < p)]
  calc
    _ ≤ (b+1)*(√N*(2*log N^3)) := mul_le_mul_of_nonneg_left hm (by linarith)
    _ ≤ (2*√N)*(√N*(2*log N^3)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 16*log N^3 * (N/4) := by
      linear_combination 4*log N^3 * Real.sq_sqrt h0.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

set_option maxHeartbeats 550000 in
theorem moment_limits {N : ℕ} {p q b M H : ℝ}
    (hN : 100 ≤ N) (hl : 2 ≤ log N)
    (hp : (N:ℝ)/4 ≤ p) (hq : 1 ≤ q) (hq' : q ≤ 2*N)
    (hb : 0 ≤ b) (hb' : b ≤ √N) (hm : M ≤ √N*(2*log N^3))
    (hh : H ≤ 50000*log N^2) (K : ℕ) (hk : (K:ℝ) ≤ N) :
    q * H / √p ≤ firstLimit N ∧
    log q * (q * H + K * ((b+1)*M/p)) / √p ≤ firstLimit N := by
  have hN' : (100:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hl0 : 0 ≤ log N := by linarith
  have ht := sampling_cost hN' hl hb hb' hm hp
  have hlog : log q ≤ 2*log N := by
    have h := log_le_log (by linarith : 0 < q) (by nlinarith : q ≤ (N:ℝ)^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have h1 : q*H ≤ 100000*N*log N^2 := by
    have h := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ q)
    exact h.trans ((mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ 50000*log N^2)).trans_eq
      (by ring))
  have h2 : K*((b+1)*M/p) ≤ (N:ℝ)*(16*log N^3) :=
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg K)).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))
  have h3 : (N:ℝ)*log N^2 ≤ N*log N^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) hn.le
  have h4 : (N:ℝ)*log N^3 ≤ N*log N^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) hn.le
  have he : 250000*log N^4*N / √p ≤ firstLimit N := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (div_sqrt hn hp) (by positivity)).trans_eq
      (by unfold firstLimit; ring)
  constructor
  · exact (div_le_div_of_nonneg_right
      (by linarith [show 0 ≤ (N:ℝ)*log N^4 by positivity] : q*H ≤ 250000*log N^4*N)
      (sqrt_nonneg p)).trans he
  · refine (div_le_div_of_nonneg_right ?_ (sqrt_nonneg p)).trans he
    have h5 : q*H + K*((b+1)*M/p) ≤ 100016*N*log N^3 := by linarith
    exact ((mul_le_mul_of_nonneg_left h5 (log_nonneg hq)).trans
      (mul_le_mul_of_nonneg_right hlog (by positivity))).trans
      (by linarith [show 0 ≤ (N:ℝ)*log N^4 by positivity])

end
end TriangleSN15.Move
end SN15MoveSize


section SN15MoveData
namespace TriangleSN15.Move
open Finset Real MeasureTheory TriangleSN15.Far TriangleSN15.Moment
open ArithmeticFunction (vonMangoldt)
noncomputable section

def width (N : ℕ) := (N:ℝ)^(-1/10:ℝ)
def left (N : ℕ) := (N:ℝ)/2 * (1-width N)
def right (N : ℕ) := (N:ℝ)/2 * (1+width N)
def indices (N : ℕ) := band N ((N:ℝ)/2) (width N)
def spacing (N : ℕ) := 2*π / log ((N:ℝ)/2)
def root (N : ℕ) := (N:ℝ)^(1/4:ℝ)
def signal (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (i : ℕ) (c : ℝ) (σ : Bool) :=
  mainWave (block Γ T i) (signedSnap (spacing N) c σ)

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

theorem root_sq (N : ℕ) : root N ^ 2 = √N := by
  rw [root,← Real.rpow_mul_natCast (Nat.cast_nonneg N),Real.sqrt_eq_rpow]
  norm_num

theorem small_end (hn : 100 ≤ N) : √N ≤ (N:ℝ) := by
  have hh : (100:ℝ) ≤ N := by exact_mod_cast hn
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]

theorem endpoints (hn : Large N) :
    (N:ℝ)/4 ≤ left N ∧ 0 < left N ∧ left N ≤ right N ∧
    right N ≤ N ∧ left N + right N = N ∧ 0 < spacing N ∧ spacing N ≤ 2 := by
  obtain ⟨hN,_,_,_,hl,_,he,_⟩ := hn
  have h0 : 0 < (N:ℝ) := by positivity
  have hh : 0 < width N := by unfold width; positivity
  change width N ≤ 1/3 at he
  have hl0 := pi_pos.trans_le hl
  unfold left right spacing
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith,by ring,by positivity,
    (div_le_iff₀ hl0).mpr (by linarith)⟩

theorem window_data (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Large N) (h : admissible N W T Γ) :
    10 ≤ T 0 ∧ T W ≤ √N ∧ ∀ i < W,
      mass (block Γ T i) ≤ √(T i) * (2*log N^3) := by
  obtain ⟨hN,ha,hla,hcap,_⟩ := hn
  rw [← h.2.1] at ha hla hcap
  exact ⟨ha,window_mass Z rh h hN ha hla hcap⟩

theorem complete_window (h : admissible N W T Γ) {i : ℕ} (hi : i < W) :
    complete Γ (T i) (T (i+1)) := by
  have hg : ∀ y : ℝ, y ∈ Γ ↔ T 0 < y ∧ y ≤ T W ∧ 0 < znM y := by
    rw [h.2.1]
    exact h.2.2.2.1
  intro y hy hy'
  rw [hg]
  exact ⟨fun u => u.2.2,fun u => ⟨(step_mono h (Nat.zero_le i) hi.le).trans_lt hy,
    hy'.trans (step_mono h hi le_rfl),u⟩⟩

theorem height (h : admissible N W T Γ) (hb : T W ≤ √N) {i : ℕ} (hi : i ≤ W) :
    √(T i) ≤ root N :=
  sqrt_le_iff.mpr ⟨by unfold root; positivity,
    (step_mono h hi le_rfl).trans (hb.trans_eq (root_sq N).symm)⟩

theorem signed_norm (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (i : ℕ) (c : ℝ) (σ : Bool) (x : ℝ) :
    ‖signal N T Γ i c σ x‖ =
      ‖mainWave (block Γ T i) (snap (spacing N) c) x‖ := by
  cases σ
  · rfl
  · exact reverse_norm _ _ _

end
end TriangleSN15.Move
end SN15MoveData


section SN15MoveMoment
namespace TriangleSN15.Move
open Finset Real MeasureTheory TriangleSN15.Far TriangleSN15.Moment
open ArithmeticFunction (vonMangoldt)
noncomputable section

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

set_option maxHeartbeats 800000 in
theorem uniform_moment (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (h : admissible N W T Γ) {i : ℕ} (hi : i < W)
    (c : ℝ) (σ : Bool) :
    (∫ x in Set.Ioc (left N) (right N), ‖signal N T Γ i c σ x‖) ≤ firstLimit N ∧
    (∑ m ∈ indices N, vonMangoldt m * ‖signal N T Γ i c σ m‖) ≤ firstLimit N := by
  obtain ⟨h0,hB,hM⟩ := window_data Z rh hn.1 h
  obtain ⟨hp,hp0,hpq,hq,_,_,_⟩ := endpoints hn.1
  obtain ⟨hlarge,hl,hxe,h4,h10⟩ := hn
  obtain ⟨hN,_,_,_,hL,_,he,_⟩ := hlarge
  have hn' : (100:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have he0 : 0 < width N := by unfold width; positivity
  change width N ≤ 1/3 at he
  have hl0 : 0 ≤ log N := by linarith
  have ha := h0.trans (step_mono h (Nat.zero_le i) hi.le)
  have hab := (Far.step h hi).1.le
  have hb := (step_mono h (show i+1 ≤ W from hi) le_rfl).trans hB
  have hb' := hb.trans (small_end hN)
  have hw : T (i+1) - T i ≤ log N^2*√(T i) := by
    linarith [(Far.step h hi).2.trans_le (min_le_right _ _)]
  have hcost := moment_scale hn' hl ha hab hb' hw (height h hB hi.le) he0 he h4 h10
  have hm := (hM i hi).trans (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (hab.trans hb')) (by positivity))
  have hlim := moment_limits hN hl hp (by linarith : 1 ≤ right N+1)
    (by linarith : right N+1 ≤ 2*N) (by linarith : 0 ≤ T (i+1)) hb hm hcost
    _ (band_size N ((N:ℝ)/2) (width N))
  have hmom := window_moment Z rh (by linarith : 3 ≤ T i) hab (complete_window h hi)
    (by positivity : 0 < (N:ℝ)/2) hL he0 (by linarith) hxe N c
  simp_rw [signed_norm]
  exact ⟨hmom.1.trans hlim.1, hmom.2.trans hlim.2⟩

/-- Every window except the last contributes at least 1/3 to the increase
    in the square root of the height. -/
theorem window_number (hn : Large N) (h : admissible N W T Γ) (hB : T W ≤ √N) :
    (W:ℝ) ≤ 4 * root N := by
  obtain ⟨_,ha,_,_,_,hl,_⟩ := hn
  have ha' : 10 ≤ T 0 := h.2.1.symm ▸ ha
  have hh (j : ℕ) (hj : j < W) : (j:ℝ) ≤ 3 * √(T j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ha'.trans (step_mono h (Nat.zero_le j) (by omega))
      have hs := Real.one_le_sqrt.mpr (by linarith : 1 ≤ T j)
      have hgap := step_gap h hl (Nat.le_succ j) hj
      push_cast at hgap
      rw [add_sub_cancel_left, one_mul] at hgap
      have h2 : √(T j) + 1/3 ≤ √(T (j+1)) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ T j)]
      push_cast
      linarith [ih (by omega)]
  have hw := h.1
  have hlast := hh (W-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ W),Nat.cast_one] at hlast
  have hr := height h hB (Nat.sub_le W 1)
  change 10 ≤ root N at ha
  linarith

end
end TriangleSN15.Move
end SN15MoveMoment


section SN15MoveCost
namespace TriangleSN15.Move
open Real Finset TriangleSN15.Far TriangleSN15.Moment
noncomputable section

variable {Γ : Finset ℝ} {T : ℕ → ℝ} {N W : ℕ} {S : Finset ℤ} {P : ℤ → ℝ}

theorem side_cost {B H : ℝ} (hB : 0 ≤ B)
    (hbin : ∀ k, mass (Γ.filter fun y => key y = k) ≤ B)
    (hP : (∑ k ∈ S, P k^2) ≤ H) (f : ℤ → ℤ) (hf : Function.Injective f)
    (hs : ∀ y ∈ Γ, f (key y) ∈ S) :
    (∑ y ∈ Γ, (znM y:ℝ)*P (f (key y))^2) ≤ B*H := by
  have hb (k : ℤ) : mass (Γ.filter fun y => f (key y) = k) ≤ B := by
    by_cases hm : ∃ j, f j = k
    · obtain ⟨j,rfl⟩ := hm
      simpa only [hf.eq_iff] using hbin j
    · have he : (Γ.filter fun y => f (key y) = k) = ∅ := by
        ext y
        simp [show f (key y) ≠ k from fun h => hm ⟨key y,h⟩]
      rwa [he,mass,sum_empty]
  rw [← sum_fiberwise_of_maps_to (g := fun y => f (key y)) hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left hP hB)
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb k) (sq_nonneg (P k)))
  rw [mass,Finset.sum_mul]
  exact (sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]).le

theorem cost_sq (P : ℤ → ℝ) (J : Finset ℝ) :
    cost P J ^ 2 ≤ mass J * (∑ y ∈ J, (znM y:ℝ)*(price P y)^2) := by
  unfold cost mass
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun y _ => Nat.cast_nonneg _)
    (fun y _ => by positivity)
  intro y _
  exact le_of_eq (by ring)

/-- Both signs share a single table P and a single choice of centre. -/
theorem joint_cost {R B H : ℝ} (h : admissible N W T Γ)
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hm : ∀ i < W, mass (block Γ T i) ≤ R)
    (hbin : ∀ k, mass (Γ.filter fun y => key y = k) ≤ B)
    (hP : (∑ k ∈ S, P k^2) ≤ H)
    (hs : ∀ y ∈ Γ, key y ∈ S ∧ -key y ∈ S) :
    (∑ i ∈ range W, cost P (block Γ T i)^2) ≤ 4*R*B*H := by
  let F := fun y => (znM y:ℝ) * price P y ^ 2
  have hf (y) : 0 ≤ F y := by unfold F; positivity
  have hp := side_cost hB hbin hP id Function.injective_id (fun y hy => (hs y hy).1)
  have hn := side_cost hB hbin hP (fun k => -k) neg_injective (fun y hy => (hs y hy).2)
  have htot : (∑ y ∈ Γ, F y) ≤ 4*B*H := by
    calc
      _ ≤ ∑ y ∈ Γ, (2*((znM y:ℝ)*P (key y)^2) + 2*((znM y:ℝ)*P (-key y)^2)) := by
        refine sum_le_sum fun y _ => ?_
        have he : (price P y)^2 ≤ 2 * P (key y)^2 + 2 * P (-key y)^2 := by
          unfold price
          nlinarith [sq_nonneg (|P (key y)| - |P (-key y)|),sq_abs (P (key y)),sq_abs (P (-key y))]
        exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (znM y) : (0:ℝ) ≤ znM y)).trans_eq
          (by ring)
      _ ≤ _ := by
        rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        simp only [id_eq] at hp
        linarith
  calc
    _ ≤ ∑ i ∈ range W, R * (∑ y ∈ block Γ T i, F y) := by
      refine sum_le_sum fun i hi => (cost_sq P _).trans ?_
      exact mul_le_mul_of_nonneg_right (hm i (mem_range.mp hi)) (sum_nonneg fun y _ => hf y)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left ((blocks_le h F hf).trans htot) hR).trans_eq (by ring)

end
end TriangleSN15.Move
end SN15MoveCost


section SN15MoveGrid
namespace TriangleSN15.Move
open Finset MeasureTheory Real TriangleSN15.Moment TriangleSN15.Far
noncomputable section

def Frequencies (N : ℕ) (S : Finset ℤ) :=
  ∀ k : ℤ, |(k:ℝ)| ≤ √N + 1 → k ∈ S

variable {N W A n : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}
    {P : ℤ → ℝ} {S : Finset ℤ} {z h H : ℝ}

theorem indices_cover (hn : Large N) : covers (indices N) (left N) (right N) := by
  obtain ⟨_,hp,_,hq,_⟩ := endpoints hn
  intro k
  refine ⟨fun hk => (mem_filter.mp hk).2,fun hk => mem_filter.mpr ⟨?_,hk⟩⟩
  have hk0 : 0 < k := by exact_mod_cast hp.trans_le hk.1
  have hkN : k ≤ N := by exact_mod_cast hk.2.trans hq
  exact mem_Icc.mpr ⟨hk0,hkN⟩

theorem bins_covered (hw : admissible N W T Γ) (h0 : 10 ≤ T 0)
    (hb : T W ≤ √N) (hs : Frequencies N S) (y : ℝ) (hy : y ∈ Γ) :
    0 ≤ y ∧ key y ∈ S ∧ -key y ∈ S := by
  have hz : T 0 < y ∧ y ≤ T W ∧ 0 < znM y := by
    rw [hw.2.1]
    exact (hw.2.2.2.1 y).mp hy
  have hy0 : 0 ≤ y := by linarith [hz.1]
  have hk : |(key y:ℝ)| ≤ √N + 1 := by
    unfold key
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [Nat.ceil_lt_add_one hy0,hz.2.1]
  exact ⟨hy0,hs _ hk,hs _ (by rw [Int.cast_neg,abs_neg]; exact hk)⟩

theorem prefix_signal (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Large N) (hw : admissible N W T Γ) (hs : Frequencies N S)
    (hc : Centre A n S z h P) (hf : Fits A n (left N) (right N) z h)
    (i : ℕ) (c : ℝ) (σ : Bool) :
    PrefixBound (indices N) (left N) (right N) (signal N T Γ i c σ) (cost P (block Γ T i)) := by
  obtain ⟨h0,hb,_⟩ := window_data Z rh hn hw
  obtain ⟨_,_,_,_,_,hd,hd'⟩ := endpoints hn
  exact wave_prefix hc hf (indices_cover hn)
    (fun y hy => bins_covered hw h0 hb hs y (mem_filter.mp hy).1) hd hd' c σ

theorem cost_total (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (hw : admissible N W T Γ) (hs : Frequencies N S)
    (hP : (∑ k ∈ S, P k^2) ≤ H) :
    (∑ i ∈ range W, cost P (block Γ T i)^2) ≤ 72*root N*log N^4*H := by
  obtain ⟨h0,hb,hm⟩ := window_data Z rh hn.1 hw
  have hl := hn.2.1
  have hl0 : 0 ≤ log N := by linarith
  have hR : 0 ≤ root N := by unfold root; positivity
  have hm' (i) (hi : i < W) : mass (block Γ T i) ≤ root N * (2*log N^3) :=
    (hm i hi).trans (mul_le_mul_of_nonneg_right (height hw hb hi.le) (by positivity))
  have hb' (k) : mass (Γ.filter fun y => key y = k) ≤ 9*log N :=
    (unit_mass Z rh hw h0 (hb.trans (small_end hn.1.1)) k).trans (by linarith)
  exact (joint_cost hw (by positivity) (by positivity) hm' hb' hP
    (fun y hy => (bins_covered hw h0 hb hs y hy).2)).trans_eq (by ring)

end
end TriangleSN15.Move
end SN15MoveGrid


section SN15MoveEnergy
namespace TriangleSN15.Move
open Finset Real TriangleSN15.Moment TriangleSN15.Far
noncomputable section

def difference (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (c d : ℕ → ℕ → ℝ)
    (σ τ : ℕ → ℕ → Bool) (i j : ℕ) :=
  let f := signal N T Γ i (c i j) (σ i j)
  let g := signal N T Γ j (d i j) (τ i j)
  discrete N (indices N) f g - triangle (left N) (right N) f g

def totalCost (N : ℕ) (H : ℝ) :=
  288000000000000 * (N:ℝ) * √N * log N^12 * H

variable {N W A n : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}
    {P : ℤ → ℝ} {S : Finset ℤ} {z h H : ℝ}

theorem pair_error (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (hw : admissible N W T Γ) (hs : Frequencies N S)
    (hc : Centre A n S z h P) (hf : Fits A n (left N) (right N) z h)
    (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool)
    {i j : ℕ} (hi : i < W) (hj : j < W) :
    ‖difference N T Γ c d σ τ i j‖ ≤
      firstLimit N * (cost P (block Γ T i) + cost P (block Γ T j)) := by
  obtain ⟨_,ha,hab,_,he,_⟩ := endpoints hn.1
  have he' := replace_both hab he (fun m hm => (indices_cover hn.1 m).mp hm)
    (wave_cont _ _ ha) (wave_cont _ _ ha)
    (prefix_signal Z rh hn.1 hw hs hc hf i (c i j) (σ i j))
    (prefix_signal Z rh hn.1 hw hs hc hf j (d i j) (τ i j))
  refine he'.trans ?_
  have hi' := (uniform_moment Z rh hn hw hi (c i j) (σ i j)).1
  have hj' := (uniform_moment Z rh hn hw hj (d i j) (τ i j)).2
  rw [mul_add (firstLimit N),mul_comm (firstLimit N) (cost P (block Γ T i))]
  exact add_le_add (mul_le_mul_of_nonneg_left hj' (cost_nonneg _ _))
    (mul_le_mul_of_nonneg_right hi' (cost_nonneg _ _))

theorem square_energy {E : ℕ → ℝ} {C : ℕ → ℕ → ℂ} {M : ℝ}
    (he : ∀ j < W, ∀ i < j, ‖C i j‖ ≤ M * (E i + E j)) :
    (∑ j ∈ range W, ∑ i ∈ range j, ‖C i j‖^2) ≤
      4*M^2*W * (∑ i ∈ range W, E i ^ 2) := by
  apply energy_le
  refine ⟨2*M^2,0,fun i => E i ^ 2,fun _ => 0,fun _ _ => false,
    by positivity,le_rfl,fun i => sq_nonneg _,fun _ => le_rfl,?_,?_⟩
  · intro j hj i hi
    refine (pow_le_pow_left₀ (norm_nonneg _) (he j hj i hi) 2).trans ?_
    simp only [Bool.false_eq_true,↓reduceIte,zero_mul,add_zero]
    linarith [mul_nonneg (sq_nonneg M) (sq_nonneg (E i - E j))]
  · simp [budget]
    exact le_of_eq (by ring)

theorem replacement_energy (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (hw : admissible N W T Γ) (hs : Frequencies N S)
    (hc : Centre A n S z h P) (hf : Fits A n (left N) (right N) z h)
    (hP : (∑ k ∈ S, P k^2) ≤ H)
    (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool) :
    (∑ j ∈ range W, ∑ i ∈ range j, ‖difference N T Γ c d σ τ i j‖^2) ≤ totalCost N H := by
  have he := square_energy (E := fun i => cost P (block Γ T i))
    (C := difference N T Γ c d σ τ) (W := W) (M := firstLimit N)
    (fun j hj i hi => pair_error Z rh hn hw hs hc hf c d σ τ (hi.trans hj) hj)
  have hw' := window_number hn.1 hw (window_data Z rh hn.1 hw).2.1
  have ht := cost_total Z rh hn hw hs hP
  have hpos : 0 ≤ root N := by unfold root; positivity
  have hs0 : 0 ≤ ∑ i ∈ range W, cost P (block Γ T i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw' (by positivity)) ht hs0
    (by positivity))).trans ?_
  apply le_of_eq
  unfold firstLimit totalCost
  rw [show 4*(500000*√N*log N^4)^2*(4*root N)*(72*root N*log N^4*H) =
    288000000000000 * (√N)^2 * root N^2 * log N^12 * H by ring,
    Real.sq_sqrt (Nat.cast_nonneg _),root_sq]

end
end TriangleSN15.Move
end SN15MoveEnergy


section SN15MoveChosen
namespace TriangleSN15.Move
open Finset Filter MeasureTheory Real TriangleSN15.Prime TriangleSN15.Moment
noncomputable section

def centreBudget (K D h : ℝ) (A n R : ℕ) (S : Finset ℤ) (Z : Set ℝ) :=
  2 * (1+2*h)^2 * centreCost K D h A n R S Z + 2 * S.card * (tailBound A n)^2

def Grid (A n R : ℕ) (S : Finset ℤ) (Z : Set ℝ) (D h : ℝ) :=
  0 < A ∧ A+n ≤ 16*A ∧ volume Z ≠ 0 ∧ volume Z ≠ ⊤ ∧ 0 < h ∧ 64 ≤ D ∧
  (∀ k ∈ S, 4*(2*|(k:ℝ)| + ((A:ℝ)+n+2)^3 + 4) ≤ D) ∧
  1 ≤ D * Dyadic.step h R ∧ Dyadic.step h R ≤ 1/((A:ℝ)+n) ∧
  (∀ z ∈ Z, mesh A 0 ≤ z ∧ z+h ≤ mesh A n)

/-- The centre and the prices are chosen before N, the zeros, the two
    signs and the two shifts. The price bound holds at the same centre. -/
theorem choose_replacement (F : Frontier) (ZC : ZeroCount) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ (A n R : ℕ) (S : Finset ℤ) (Z : Set ℝ) (D h : ℝ),
      Grid A n R S Z D h →
      let H := centreBudget K D h A n R S Z
      ∃ z ∈ Z, ∃ P : ℤ → ℝ, (∑ k ∈ S, P k^2) ≤ H ∧ Centre A n S z h P ∧
      ∀ N ≥ N₀, Fits A n (left N) (right N) z h → Frequencies N S →
      ∀ W T Γ, admissible N W T Γ →
        (∑ i ∈ range W, cost P (Far.block Γ T i)^2) ≤ 72*root N*log N^4*H ∧
        ∀ (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool),
        (∑ j ∈ range W, ∑ i ∈ range j, ‖difference N T Γ c d σ τ i j‖^2) ≤ totalCost N H := by
  obtain ⟨K,hK,hr⟩ := real_of_frontier F
  obtain ⟨N₀,hn⟩ := eventually_atTop.mp eventually_ready
  refine ⟨K,hK,N₀,?_⟩
  intro A n R S Z D h hg H
  obtain ⟨hA,hn',hz,hz',hh,hd,hsize,hlo,hhi,hmesh⟩ := hg
  obtain ⟨z,hm,P,hP,hc,_⟩ := hr A n R S Z D h hA hn' hz hz' hh hd hsize hlo hhi hmesh
  refine ⟨z,hm,P,hP,hc,?_⟩
  intro N hN hf hs W T Γ hw
  exact ⟨cost_total ZC rh (hn N hN) hw hs hP,
    replacement_energy ZC rh (hn N hN) hw hs hc hf hP⟩

/-- The exact normalization of the replacement error, conditional only on
    the numerical bound for the chosen grid's cost. -/
theorem normalize {N : ℕ} {H K : ℝ}
    (h : H ≤ K * width N * √N * log N^6) :
    totalCost N H ≤ (288000000000000 * K * rate N) * scale N := by
  have hlog := log_natCast_nonneg N
  unfold totalCost
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have hw : width N = ((N:ℝ)^(1/10:ℝ))⁻¹ := by
    rw [width,neg_div,Real.rpow_neg (Nat.cast_nonneg _)]
  have hr : log N^(12:ℝ) = log N^(12:ℕ) := by
    simp
  unfold rate scale
  rw [hw,hr]
  apply le_of_eq
  rw [show 288000000000000*(N:ℝ)*√N*log N^12 *
      (K*((N:ℝ)^(1/10:ℝ))⁻¹*√N*log N^6) =
      288000000000000*K*N*(√N)^2*log N^18*((N:ℝ)^(1/10:ℝ))⁻¹ by ring,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  ring

end
end TriangleSN15.Move
end SN15MoveChosen


section SN15NearSteps
namespace TriangleSN15.Near
open Finset Real TriangleSN15.Far TriangleSN15.Move
noncomputable section

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

/-- The step ending at W is allowed to be short. All other steps retain
    the logarithmic factor in the recurrence. -/
theorem full_step (h : admissible N W T Γ) {i : ℕ} (hi : i+1 < W) :
    T (i+1) - T i = log N^2 * √(T i) := by
  have hlt : T (i+1) < T W := (step h hi).1.trans_le
    ((step h hi).2.trans_le (min_le_left _ _))
  have he := (step h (show i < W by omega)).2
  have hu : T i + log N^2 * √(T i) < T W := by
    by_contra! hn
    rw [min_eq_left hn] at he
    exact hlt.ne he
  rw [he,min_eq_right hu.le,add_sub_cancel_left]

theorem start_bounds (hn : Large N) (h : admissible N W T Γ) {i : ℕ} (hi : i < W) :
    10 ≤ T i ∧ T (i+1) ≤ 2*T i ∧ log N^2 ≤ √(T i) := by
  obtain ⟨_,ha,_,_,_,_,he,hscale⟩ := hn
  rw [← h.2.1] at ha hscale
  have hm := step_mono h (Nat.zero_le i) hi.le
  have ht := ha.trans hm
  have hw : 0 ≤ (N:ℝ)^(-1/10:ℝ) := by positivity
  have hu := step_short h (by linarith) hw hscale hi
  exact ⟨ht, by nlinarith, by linarith [sqrt_le_sqrt hm,
    mul_le_mul_of_nonneg_right he (sqrt_nonneg (T 0)),sqrt_nonneg (T 0)]⟩

theorem root_step (hn : Large N) (h : admissible N W T Γ) {i : ℕ} (hi : i+1 < W) :
    log N^2 ≤ 3*(√(T (i+1))-√(T i)) := by
  obtain ⟨ht,hu,_⟩ := start_bounds hn h (show i < W by omega)
  have hp : 0 < T i := by linarith
  have hq := hp.trans (step h (i := i) (by omega)).1
  have he : √(T (i+1)) ≤ 2*√(T i) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt hp.le]⟩
  have hm := sqrt_le_sqrt (step h (i := i) (by omega)).1.le
  apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hp)
  rw [← full_step h hi]
  nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le,
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hm)]

theorem root_gap (hn : Large N) (h : admissible N W T Γ)
    {i j : ℕ} (hij : i ≤ j) (hj : j < W) :
    ((j:ℝ)-i)*log N^2 ≤ 3*(√(T j)-√(T i)) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    push_cast
    linarith [root_step hn h hj,ih (by omega)]

end
end TriangleSN15.Near
end SN15NearSteps


section SN15NearCount
namespace TriangleSN15.Near
open Finset Real TriangleSN15.Far TriangleSN15.Move
noncomputable section

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

def neighbours (N : ℕ) (T : ℕ → ℝ) (j : ℕ) :=
  (range j).filter (fun i => T j - T i ≤ 100*width N*T j)

/-- Only earlier windows count. In particular a singleton row has distance
    at least one from j, so no rounding term is required. -/
theorem neighbour_count (hn : Large N) (h : admissible N W T Γ) {j : ℕ} (hj : j < W) :
    ((neighbours N T j).card:ℝ) * log N^2 ≤ 300*width N*√(T j) := by
  have he : 0 ≤ width N := by unfold width; positivity
  by_cases hne : (neighbours N T j).Nonempty
  · let k := (neighbours N T j).min' hne
    have hk : k ∈ neighbours N T j := min'_mem _ hne
    obtain ⟨hk',hd⟩ := mem_filter.mp hk
    have hkj := mem_range.mp hk'
    have hc : (neighbours N T j).card ≤ j-k := by
      rw [← Nat.card_Ico]
      apply card_le_card
      intro i hi
      exact mem_Ico.mpr ⟨min'_le _ i hi,mem_range.mp (mem_filter.mp hi).1⟩
    have hc' : ((neighbours N T j).card:ℝ) ≤ (j:ℝ)-k := by
      rw [← Nat.cast_sub hkj.le]
      exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans
      ((root_gap hn h hkj.le hj).trans ?_)
    have hp : 0 < T j := by linarith [(start_bounds hn h hj).1]
    have hk0 : 0 ≤ T k := by linarith [(start_bounds hn h (hkj.trans hj)).1]
    have hm := sqrt_le_sqrt (step_mono h hkj.le hj.le)
    apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hp)
    have hh : (√(T j)-√(T k))*√(T j) ≤ T j-T k := by
      nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hk0,
        mul_le_mul_of_nonneg_left hm (sqrt_nonneg (T k))]
    rw [mul_assoc (300*width N),Real.mul_self_sqrt hp.le]
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero,zero_mul]
    positivity

end
end TriangleSN15.Near
end SN15NearCount


section SN15NearInverse
namespace TriangleSN15.Near
open Finset Real TriangleSN15.Far TriangleSN15.Move
noncomputable section

theorem log_step {x y L : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 2*x) (he : y-x = L^2 * √x) :
    L^2 * (1/√x) ≤ 2*log y - 2*log x := by
  have hp := hx.trans_le hxy
  have hs := sqrt_pos_of_pos hx
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at hl
  have hc : L^2 * (1/√x) = (y-x)/x := by
    rw [he]
    field_simp
    simp [Real.sq_sqrt hx.le]
  rw [hc]
  have hu : (y-x)/x ≤ 2*((y-x)/y) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hx hp]
    linarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hxy)]
  rw [sub_div y x y,div_self hp.ne'] at hu
  linarith

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

/-- The very last step may have been clipped. Its start contributes at
    most one to the sum scaled by log² N. -/
theorem inverse_root_sum (hn : Ready N) (h : admissible N W T Γ) (hb : T W ≤ √N) :
    log N^2 * (∑ i ∈ range W, 1/√(T i)) ≤ 3*log N := by
  let F (i : ℕ) := if i < W then 2*log (T i) else 2*log N+1
  have hs (i) (hi : i ∈ range W) : log N^2 * (1/√(T i)) ≤ F (i+1) - F i := by
    have hi' := mem_range.mp hi
    obtain ⟨ht,hu,hl⟩ := start_bounds hn.1 h hi'
    have hp : 0 < T i := by linarith
    unfold F
    rw [ite_eq_left hi']
    by_cases hj : i+1 < W
    · rw [ite_eq_left hj]
      exact log_step hp (step h hi').1.le hu (full_step h hj)
    · rw [ite_eq_right hj,mul_one_div]
      have ht' := (step_mono h hi'.le le_rfl).trans (hb.trans (small_end hn.1.1))
      linarith [Real.log_le_log hp ht', (div_le_one (sqrt_pos_of_pos hp)).mpr hl]
  rw [Finset.mul_sum]
  refine (sum_le_sum hs).trans ?_
  rw [sum_range_sub F]
  have h0 := (start_bounds hn.1 h h.1).1
  simp only [F,lt_self_iff_false,↓reduceIte,h.1]
  linarith [hn.2.1, Real.log_nonneg (show 1 ≤ T 0 by linarith)]

end
end TriangleSN15.Near
end SN15NearInverse


section SN15NearPrefix
namespace TriangleSN15.Near
open Finset MeasureTheory Real TriangleSN15.Far TriangleSN15.Move TriangleSN15.Moment
noncomputable section

theorem prefix_bound {a b u q : ℝ} {J : Finset ℝ} {t : ℝ → ℝ}
    (ha : 0 < a) (hu : u ∈ Set.Icc a b) (hq : 0 < q)
    (ht : ∀ z ∈ J, q/2 ≤ |t z|) :
    ‖∫ y in a..u, mainWave J t y‖ ≤ mass J * (4*√b/q) := by
  rw [wave_inner ha hu.1, mass, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun z hz => ?_
  rw [norm_mul, show ‖Moment.multiplicity z‖ = (znM z:ℝ) by simp [Moment.multiplicity]]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hl := ht z hz
  rw [tone_integral ha hu.1 ((half_pos hq).trans_le hl),norm_div]
  have hh : ‖prim (t z) u - prim (t z) a‖ ≤ 2 * √b := by
    have h := norm_sub_le (prim (t z) u) (prim (t z) a)
    rw [prim_norm,prim_norm] at h
    linarith [sqrt_le_sqrt hu.2,sqrt_le_sqrt hu.1]
  exact (div_le_div₀ (by positivity) hh (half_pos hq)
    (hl.trans (alpha_lower _))).trans_eq (by ring)

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

theorem signal_prefix (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Large N) (h : admissible N W T Γ) {j : ℕ} (hj : j < W)
    (d : ℝ) (τ : Bool) (u : ℝ) (hu : u ∈ Set.Icc (left N) (right N)) :
    ‖∫ y in left N..u, signal N T Γ j d τ y‖ ≤ 8*√N*log N^3/√(T j) := by
  obtain ⟨h0,_,hm⟩ := window_data Z rh hn h
  obtain ⟨_,ha,_,hb,_,hd,hd'⟩ := endpoints hn
  have ht := h0.trans (step_mono h (Nat.zero_le j) hj.le)
  have hp : 0 < T j := by linarith
  have hf (z) (hz : z ∈ block Γ T j) : T j/2 ≤ |signedSnap (spacing N) d τ z| := by
    obtain ⟨_,hz1,_⟩ := mem_filter.mp hz
    linarith [(signed_range hd hd' (by linarith : 0 ≤ z) d τ).1]
  have hl := log_natCast_nonneg N
  refine (prefix_bound ha hu hp hf).trans ?_
  have hb' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb) (by norm_num : (0:ℝ) ≤ 4)) hp.le
  refine (mul_le_mul (hm j hj) hb' (by positivity) (by positivity)).trans ?_
  apply le_of_eq
  have hs := sqrt_pos_of_pos hp
  field_simp
  simp only [Real.sq_sqrt hp.le]
  ring

end
end TriangleSN15.Near
end SN15NearPrefix


section SN15NearPair
namespace TriangleSN15.Near
open Finset MeasureTheory Real TriangleSN15.Far TriangleSN15.Move TriangleSN15.Moment
noncomputable section

theorem triangle_bound {a b E : ℝ} {f g : ℝ → ℂ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hg : ∀ u ∈ Set.Icc a b, ‖∫ y in a..u, g y‖ ≤ E) :
    ‖triangle a b f g‖ ≤ (∫ x in Set.Ioc a b, ‖f x‖) * E := by
  rw [triangle,intervalIntegral.integral_of_le hab,← integral_mul_const]
  have hi : IntegrableOn (fun x => ‖f x‖ * E) (Set.Ioc a b) :=
    (hf.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_const E
  apply norm_integral_le_of_norm_le hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg _ (reflect_mem ⟨hx.1.le,hx.2⟩)) (norm_nonneg _)

def continuousTerm (N : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ) (c d : ℕ → ℕ → ℝ)
    (σ τ : ℕ → ℕ → Bool) (i j : ℕ) :=
  triangle (left N) (right N) (signal N T Γ i (c i j) (σ i j))
    (signal N T Γ j (d i j) (τ i j))

/-- This one-sided bound holds even without a near-pair hypothesis. -/
theorem pair_bound (Z : ZeroCount) (rh : RiemannHypothesis)
    {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}
    (hn : Ready N) (h : admissible N W T Γ) {i j : ℕ} (hi : i < W) (hj : j < W)
    (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool) :
    ‖continuousTerm N T Γ c d σ τ i j‖ ≤ 4000000 * (N:ℝ) * log N^7 / √(T j) := by
  obtain ⟨_,ha,hab,_⟩ := endpoints hn.1
  have hl := log_natCast_nonneg N
  have hb := (uniform_moment Z rh hn h hi (c i j) (σ i j)).1
  have hf : ContinuousOn (signal N T Γ i (c i j) (σ i j)) (Set.Icc (left N) (right N)) :=
    wave_cont _ _ ha
  refine (triangle_bound hab hf (signal_prefix Z rh hn.1 h hj (d i j) (τ i j))).trans
    ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_)
  unfold firstLimit
  rw [← mul_div_assoc,show 500000 * √N * log N^4 * (8 * √N * log N^3) =
    4000000 * (√N)^2 * log N^7 by ring, Real.sq_sqrt (Nat.cast_nonneg _)]

end
end TriangleSN15.Near
end SN15NearPair


section SN15NearEnergy
namespace TriangleSN15.Near
open Finset Real TriangleSN15.Far TriangleSN15.Move TriangleSN15.Moment
noncomputable section

theorem row_cost {A L η q m : ℝ} (hq : 0 < q) (hc : m*L^2 ≤ 300*η*√q) :
    m * (4000000*A*L^7/√q)^2 ≤
      ((4000000*A*L^5)^2*(300*η)) * (L^2*(1/√q)) := by
  have hs := sqrt_pos_of_pos hq
  calc
    _ = ((4000000*A*L^5)^2*L^2/(√q)^2) * (m*L^2) := by ring
    _ ≤ ((4000000*A*L^5)^2*L^2/(√q)^2) * (300*η*√q) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by field_simp

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

theorem near_row (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (h : admissible N W T Γ) {j : ℕ} (hj : j < W)
    (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool) :
    (∑ i ∈ neighbours N T j, ‖continuousTerm N T Γ c d σ τ i j‖^2) ≤
      ((4000000*(N:ℝ)*log N^5)^2*(300*width N)) * (log N^2*(1/√(T j))) := by
  have hp : 0 < T j := by linarith [(start_bounds hn.1 h hj).1]
  refine le_trans ?_ (row_cost (A := (N:ℝ)) hp (neighbour_count hn.1 h hj))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  have hij := mem_range.mp (mem_filter.mp hi).1
  exact pow_le_pow_left₀ (norm_nonneg _) (pair_bound Z rh hn h (hij.trans hj) hj c d σ τ) 2

theorem near_total (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (h : admissible N W T Γ)
    (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool) :
    (∑ j ∈ range W, ∑ i ∈ neighbours N T j, ‖continuousTerm N T Γ c d σ τ i j‖^2) ≤
      14400000000000000 * (N:ℝ)^2 * width N * log N^11 := by
  have he : 0 ≤ width N := by unfold width; positivity
  have hs := inverse_root_sum hn h (window_data Z rh hn.1 h).2.1
  refine (sum_le_sum (fun j hj => near_row Z rh hn h (mem_range.mp hj) c d σ τ)).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

end
end TriangleSN15.Near
end SN15NearEnergy


section SN15NearJoin
namespace TriangleSN15.Near
open Finset Filter Real TriangleSN15.Far TriangleSN15.Move TriangleSN15.Moment
noncomputable section

variable {N W : ℕ} {T : ℕ → ℝ} {Γ : Finset ℝ}

/-- The equality case belongs to the near region. This is an exact split
    of the squared norms and costs no factor of two. -/
theorem split_energy (N W : ℕ) (T : ℕ → ℝ) (Γ : Finset ℝ)
    (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool) :
    (∑ j ∈ range W, ∑ i ∈ range j, ‖continuousTerm N T Γ c d σ τ i j‖^2) =
    (∑ j ∈ range W, ∑ i ∈ neighbours N T j, ‖continuousTerm N T Γ c d σ τ i j‖^2) +
    (∑ j ∈ range W, ∑ i ∈ range j, ‖farTerm N T Γ c d σ τ i j‖^2) := by
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [neighbours,sum_filter,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hf : farTerm N T Γ c d σ τ i j =
      if 100*width N*T j < T j - T i then continuousTerm N T Γ c d σ τ i j else 0 := rfl
  rw [hf]
  by_cases hp : T j - T i ≤ 100*width N*T j
  · rw [ite_eq_left hp,ite_eq_right (not_lt.mpr hp),norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  · rw [ite_eq_right hp,ite_eq_left (lt_of_not_ge hp),zero_add]

theorem far_scale (hn : Ready N) :
    2949120 * (N:ℝ)^2 * log N^12 / (N:ℝ)^(1/8:ℝ) ≤
    2949120 * (N:ℝ)^2 * width N * log N^11 := by
  have hl := hn.2.1
  obtain ⟨hN,_,_,_,_,_,_,hs⟩ := hn.1
  have hp : 0 < (N:ℝ) := by positivity
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,show (1/4:ℝ)*(1/2) = 1/8 by norm_num] at hs
  have hu : log N ≤ width N * (N:ℝ)^(1/8:ℝ) := by unfold width; nlinarith
  apply (div_le_iff₀ (by positivity : 0 < (N:ℝ)^(1/8:ℝ))).mpr
  have hl0 : 0 < log N := by linarith
  linarith only [mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 2949120 * (N:ℝ)^2 * log N^11)]

theorem continuous_total (Z : ZeroCount) (rh : RiemannHypothesis)
    (hn : Ready N) (h : admissible N W T Γ)
    (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool) :
    (∑ j ∈ range W, ∑ i ∈ range j, ‖continuousTerm N T Γ c d σ τ i j‖^2) ≤
      14400000002949120 * (N:ℝ)^2 * width N * log N^11 := by
  rw [split_energy]
  exact (add_le_add (near_total Z rh hn h c d σ τ)
    ((far_total Z rh hn.1 h c d σ τ).trans (far_scale hn))).trans_eq (by ring)

theorem eventually_continuous (Z : ZeroCount) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ W T Γ, admissible N W T Γ →
    ∀ (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool),
    (∑ j ∈ range W, ∑ i ∈ range j, ‖continuousTerm N T Γ c d σ τ i j‖^2) ≤
      14400000002949120 * (N:ℝ)^2 * width N * log N^11 :=
  eventually_ready.mono (fun _ hn _ _ _ h => continuous_total Z rh hn h)

end
end TriangleSN15.Near
end SN15NearJoin


section SN15GridRound
namespace TriangleSN15.Build
open Finset Real TriangleSN15.Move TriangleSN15.Far TriangleSN15.Prime
noncomputable section

def centres (A : ℕ) := Set.Icc (log (2*(A:ℝ))) (log (4*(A:ℝ)))
def span (A : ℕ) := 10*width A
def ceilingD (A : ℕ) := (100*(A:ℝ))^4
def freq (A : ℕ) := Finset.Icc (-(⌈5*√A⌉₊:ℤ)) (⌈5*√A⌉₊:ℤ)

variable {A N : ℕ}

theorem widths (ha : 0 < A) (hn : A ≤ N) (hm : (N:ℝ) ≤ 16*A) :
    width N ≤ width A ∧ width A ≤ 16*width N := by
  have hp : (0:ℝ) < A := by positivity
  have hp' : (0:ℝ) < N := by exact_mod_cast (ha.trans_le hn)
  have hl : (A:ℝ) ≤ N := by exact_mod_cast hn
  have he (n : ℕ) (h : (0:ℝ) < n) : (n:ℝ)*width n = (n:ℝ)^(9/10:ℝ) := by
    unfold width
    rw [show (9/10:ℝ) = 1+ -1/10 by norm_num,Real.rpow_add h,Real.rpow_one]
  have h := Real.rpow_le_rpow hp.le hl (by norm_num : (0:ℝ) ≤ 9/10)
  rw [← he _ hp,← he _ hp'] at h
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hp hl (by norm_num)
  · apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ width N by unfold width; positivity)]

set_option maxHeartbeats 600000 in
theorem rounded (ha : Ready A) (hs : width A ≤ 1/100)
    {z : ℝ} (hz : z ∈ centres A) :
    ∃ N : ℕ, A ≤ N ∧ (N:ℝ) ≤ 16*A ∧ Even N ∧ Fits A (15*A) (left N) (right N) z (span A) := by
  have ha' := ha.1.1
  have ha0 : 0 < (A:ℝ) := by positivity
  have he : 0 < width A := by unfold width; positivity
  have he' : 1 ≤ (A:ℝ)/2*width A := ha.2.2.1
  have hl := Real.exp_le_exp.mpr hz.1
  have hu := Real.exp_le_exp.mpr hz.2
  rw [Real.exp_log (by positivity : 0 < 2*(A:ℝ))] at hl
  rw [Real.exp_log (by positivity : 0 < 4*(A:ℝ))] at hu
  have hz0 := exp_pos z
  have h1 : 1 ≤ exp z * width A := by nlinarith
  let X := ⌈exp z * (1+2*width A)⌉₊
  let N := X+X
  have hx : (N:ℝ)/2 = X := by unfold N; push_cast; ring
  have hx1 : exp z * (1+2*width A) ≤ (N:ℝ)/2 := hx.symm ▸ Nat.le_ceil _
  have hx2 : (N:ℝ)/2 ≤ exp z * (1+3*width A) := by
    rw [hx]
    have hh : (X:ℝ) < exp z * (1+2*width A)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hX : (N:ℝ)/2 ≤ 2*exp z := by nlinarith
  have hn : A ≤ N := by
    exact_mod_cast (show (A:ℝ) ≤ N by nlinarith)
  have hm : (N:ℝ) ≤ 16*A := by linarith
  have hnw := (widths (by omega) hn hm).1
  have h0 : 0 ≤ (N:ℝ)/2 := by positivity
  have hw : (N:ℝ)/2*width N ≤ 2*exp z*width A :=
    mul_le_mul hX hnw (by unfold width; positivity) (by positivity)
  have hlo : exp z ≤ left N := by unfold left; linarith
  have hhi : right N ≤ exp z*(1+5*width A) := by unfold right; linarith
  have hb : 0 < right N := by
    have hp : (0:ℝ) < N := by positivity
    unfold right width
    positivity
  refine ⟨N,hn,hm,⟨X,rfl⟩,by linarith,?_,?_,?_⟩
  · push_cast
    nlinarith
  · exact (le_log_iff_exp_le (hz0.trans_le hlo)).mpr hlo
  · have hh := Real.log_le_log hb hhi
    rw [Real.log_mul hz0.ne' (by positivity),Real.log_exp] at hh
    unfold span
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+5*width A by positivity)]

end
end TriangleSN15.Build
end SN15GridRound


section SN15GridParams
namespace TriangleSN15.Build
open Finset Real MeasureTheory TriangleSN15.Move TriangleSN15.Far TriangleSN15.Prime
noncomputable section

variable {A N m : ℕ}

theorem freq_cover (ha : 100 ≤ A) (hn : (N:ℝ) ≤ 16*A) : Frequencies N (freq A) := by
  have ha' : (100:ℝ) ≤ A := by exact_mod_cast ha
  have hs : 1 ≤ √A := Real.one_le_sqrt.mpr (by linarith)
  have hq : √N ≤ 4*√A := Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [Real.sq_sqrt (Nat.cast_nonneg A)]⟩
  intro k hk
  have hh : |(k:ℝ)| ≤ (⌈5*√A⌉₊:ℝ) := by linarith [Nat.le_ceil (5*√A)]
  rw [freq,mem_Icc]
  exact_mod_cast abs_le.mp hh

theorem freq_card (ha : 100 ≤ A) : ((freq A).card:ℝ) ≤ 13*√A := by
  have ha' : (100:ℝ) ≤ A := by exact_mod_cast ha
  have hs : 1 ≤ √A := Real.one_le_sqrt.mpr (by linarith)
  have hc : (freq A).card = 2*⌈5*√A⌉₊+1 := by
    rw [freq,Int.card_Icc]
    omega
  rw [hc]
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 5*√A by positivity)]

theorem band_limit (ha : 100 ≤ A) (k : ℤ) (hk : k ∈ freq A) :
    4*(2*|(k:ℝ)| + ((A:ℝ)+(↑(15*A:ℕ):ℝ)+2)^3 + 4) ≤ ceilingD A := by
  have h : (100:ℝ) ≤ A := by exact_mod_cast ha
  have hl : |(k:ℝ)| ≤ (⌈5*√A⌉₊:ℝ) := by
    apply abs_le.mpr
    exact_mod_cast mem_Icc.mp hk
  have hk' : |(k:ℝ)| ≤ 6*A := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 5*√A by positivity),small_end ha]
  unfold ceilingD
  push_cast
  have h3 := pow_le_pow_left₀ (by positivity)
    (show (A:ℝ)+15*A+2 ≤ 17*A by linarith) 3
  have h4 := pow_le_pow_right₀ (by linarith : 1 ≤ (A:ℝ)) (by decide : 3 ≤ 4)
  have h5 := pow_le_pow_right₀ (by linarith : 1 ≤ (A:ℝ)) (by decide : 1 ≤ 4)
  linarith

theorem centre_length (ha : 100 ≤ A) :
    1/2 ≤ log (4*(A:ℝ))-log (2*(A:ℝ)) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  rw [show 4*(A:ℝ) = 2*(2*(A:ℝ)) by ring, Real.log_mul (by norm_num) (by positivity)]
  linarith

theorem grid_step (ha : Ready A) (hs : width A ≤ 1/100) (hm : A = 2^m) :
    1 ≤ ceilingD A * Dyadic.step (span A) (2*m) ∧
    Dyadic.step (span A) (2*m) ≤ 1/((A:ℝ)+(↑(15*A:ℕ):ℝ)) := by
  have ha' : (100:ℝ) ≤ A := by exact_mod_cast ha.1.1
  have hp : (0:ℝ) < A := by linarith
  have he : 1 ≤ (A:ℝ)/2*width A := ha.2.2.1
  have hd : (2:ℝ)^(2*m) = (A:ℝ)^2 := by rw [hm,mul_comm,pow_mul]; push_cast; rfl
  unfold Dyadic.step span ceilingD
  rw [hd]
  push_cast
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (A:ℝ)^3)
    linarith [pow_le_pow_right₀ (by linarith : 1 ≤ (A:ℝ)) (by decide : 2 ≤ 3),
      pow_pos hp 3]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem grid (ha : Ready A) (hs : width A ≤ 1/100) (hm : A = 2^m) :
    Grid A (15*A) (2*m) (freq A) (centres A) (ceilingD A) (span A) := by
  have hn := ha.1.1
  have hp : (0:ℝ) < A := by positivity
  have hl := centre_length hn
  have hL : log (2*(A:ℝ)) < log (4*(A:ℝ)) := by linarith
  have hvol : volume (centres A) ≠ 0 := by
    rw [centres,Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hL)).ne'
  obtain ⟨hd,hstep⟩ := grid_step ha hs hm
  refine ⟨by omega,by omega,hvol,measure_Icc_lt_top.ne,by unfold span width; positivity,
    ?_,band_limit hn,hd,hstep,?_⟩
  · have hah : (100:ℝ) ≤ A := by exact_mod_cast hn
    exact le_trans (by norm_num : (64:ℝ) ≤ 10^4)
      (pow_le_pow_left₀ (by norm_num) (by linarith : (10:ℝ) ≤ 100*A) 4)
  intro z hz
  have h1 := Real.log_le_log hp (show (A:ℝ) ≤ 2*A by linarith)
  have h3 : log (4*(A:ℝ)) + 1/2 ≤ log (8*(A:ℝ)) := by
    rw [show 8*(A:ℝ) = 2*(4*(A:ℝ)) by ring,Real.log_mul (x:=2) (y:=4*A) (by norm_num) (by positivity)]
    rw [show 4*(A:ℝ) = 2*(2*(A:ℝ)) by ring,Real.log_mul (by norm_num) (by positivity)] at hl
    linarith
  have h4 := Real.log_le_log (show (0:ℝ) < 8*A by positivity)
    (show 8*(A:ℝ) ≤ (A:ℝ)+(↑(15*A:ℕ):ℝ) by push_cast; linarith)
  unfold mesh span
  rw [Nat.cast_zero,add_zero]
  exact ⟨h1.trans hz.1,by linarith [hz.2]⟩

end
end TriangleSN15.Build
end SN15GridParams


section SN15GridCost
namespace TriangleSN15.Build
open Finset Real MeasureTheory TriangleSN15.Move TriangleSN15.Prime TriangleSN15.Dyadic
noncomputable section

variable {A m N : ℕ}

theorem tail_sq (ha : Ready A) (hn : A ≤ N) (hm : (N:ℝ) ≤ 16*A) :
    tailBound A (15*A)^2 ≤ 256 * width N * log N^6 := by
  have h := ha.1.1
  have hp : (0:ℝ) < A := by positivity
  have hA : (100:ℝ) ≤ A := by exact_mod_cast h
  have hl := Real.log_le_log hp (show (A:ℝ) ≤ N by exact_mod_cast hn)
  have hl0 := ha.2.1
  have ht : log ((A:ℝ)+↑(15*A:ℕ)) + 1 ≤ 4*log N := by
    rw [show ((A:ℝ)+↑(15*A:ℕ)) = 2^4*(A:ℝ) by push_cast; ring,
      Real.log_mul (by positivity) hp.ne',Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht0 : 0 ≤ log ((A:ℝ)+↑(15*A:ℕ)) + 1 := by
    exact add_nonneg (log_nonneg (by push_cast; linarith)) zero_le_one
  have he : (A:ℝ)⁻¹ ≤ width A := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have he' := he.trans (widths (by omega) hn hm).2
  have hpow := pow_le_pow_right₀ (show 1 ≤ log N by linarith) (by decide : 2 ≤ 6)
  unfold tailBound mesh
  rw [Nat.cast_zero,add_zero,wt_log hp,mul_pow,inv_pow,Real.sq_sqrt hp.le]
  have hh : (4*log N)^2 ≤ 16*log N^6 := by linarith
  exact (mul_le_mul ((pow_le_pow_left₀ ht0 ht 2).trans hh) he' (by positivity)
    (by positivity)).trans_eq (by ring)

theorem depth_bounds (ha : Ready A) (hn : A ≤ N) (hm : A = 2^m) :
    (↑(2*m:ℕ):ℝ)+1 ≤ 5*log N ∧ 0 ≤ log (ceilingD A)+8 ∧
    log (ceilingD A)+8 ≤ 12*log N := by
  have h := ha.1.1
  have hp : (0:ℝ) < A := by positivity
  have hl := Real.log_le_log hp (show (A:ℝ) ≤ N by exact_mod_cast hn)
  have hl0 := ha.2.1
  have hA := Real.log_le_log (by norm_num : (0:ℝ)<100)
    (show (100:ℝ) ≤ A by exact_mod_cast h)
  have he : log A = (m:ℝ)*log 2 := by rw [hm]; push_cast; rw [Real.log_pow]
  unfold ceilingD
  rw [Real.log_pow,Real.log_mul (by norm_num) hp.ne']
  push_cast
  have h2 := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg m)
  exact ⟨by linarith,by linarith [log_nonneg (by norm_num : (1:ℝ)≤100)],by linarith⟩

def multiplier (K : ℝ) :=
  2*3^2*(8*13)*(5^2*((2*(80*K+1))^2*12^4*|decayMass|)*160*2+256)+2*13*256

set_option maxHeartbeats 900000 in
theorem grid_budget (K : ℝ) (ha : Ready A) (hs : width A ≤ 1/100)
    (hn : A ≤ N) (hb : (N:ℝ) ≤ 16*A) (hm : A = 2^m) :
    centreBudget K (ceilingD A) (span A) A (15*A) (2*m) (freq A) (centres A) ≤
    multiplier K * width N * √N * log N^6 := by
  have h := ha.1.1
  obtain ⟨hr,hd,hd'⟩ := depth_bounds ha hn hm
  have hv : 1/2 ≤ volume.real (centres A) := by
    rw [centres,Real.volume_real_Icc]
    exact (centre_length h).trans (le_max_left _ _)
  have hv0 : 0 < volume.real (centres A) := by linarith
  have hv' : (volume.real (centres A))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hv0]; linarith
  have hc := (freq_card h).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (show (A:ℝ) ≤ N by exact_mod_cast hn)) (by norm_num : (0:ℝ) ≤ 13))
  have he : 0 ≤ span A := by unfold span width; positivity
  have he' : span A ≤ 160*width N := by
    unfold span
    linarith [(widths (by omega) hn hb).2]
  have hh : 1+2*span A ≤ 3 := by unfold span; linarith
  have hd0 : 0 ≤ decayMass := integral_nonneg fun x => by unfold decay; positivity
  have hw : 0 ≤ width N := by unfold width; positivity
  have hl : 0 ≤ log N := log_natCast_nonneg N
  have ht := tail_sq ha hn hb
  unfold centreBudget centreCost
  dsimp only
  calc
    _ ≤ 2*3^2*(8*(13*√N)*((5*log N)^2 *
        ((2*(80*K+1))^2*(12*log N)^4*|decayMass|) * (160*width N) * 2 +
        256*width N*log N^6)) + 2*(13*√N)*(256*width N*log N^6) := by
          have hd1 := le_abs_self decayMass
          gcongr
    _ = _ := by unfold multiplier; ring

end
end TriangleSN15.Build
end SN15GridCost


section SN15GridFinal
namespace TriangleSN15.Build
open Finset Filter Real TriangleSN15.Move TriangleSN15.Prime TriangleSN15.Moment
noncomputable section

def Replaced (N : ℕ) (K : ℝ) : Prop :=
  ∀ W T Γ, admissible N W T Γ →
    ∀ (c d : ℕ → ℕ → ℝ) (σ τ : ℕ → ℕ → Bool),
    (∑ j ∈ range W, ∑ i ∈ range j, ‖difference N T Γ c d σ τ i j‖^2) ≤
      (K * rate N) * scale N

/-- Pick the scale before the centre, then round the centre to an even N.
    This N works simultaneously for all admissible tables. -/
theorem unbounded (F : Frontier) (ZC : ZeroCount) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ cut : ℕ, ∃ N : ℕ, cut ≤ N ∧ Even N ∧ Replaced N K := by
  obtain ⟨K,hk,N₀,h⟩ := choose_replacement F ZC rh
  have he : ∀ᶠ A : ℕ in atTop, width A ≤ 1/100 := by
    have lim := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))] with A ha
    rw [width,neg_div]
    exact le_of_lt ha
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_ready.and he)
  refine ⟨288000000000000 * multiplier K,by unfold multiplier; positivity,?_⟩
  intro cut
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max M (max cut N₀)) (by decide : 1 < (2:ℕ))
  let A := 2^m
  change max M (max cut N₀) < A at hm
  obtain ⟨ha,hs⟩ := hM A (by omega)
  obtain ⟨z,hz,P,hP,hc,hu⟩ := h _ _ _ _ _ _ _ (grid ha hs (show A = 2^m from rfl))
  obtain ⟨N,hn,hb,hEven,hf⟩ := rounded ha hs hz
  refine ⟨N,by omega,hEven,?_⟩
  intro W T Γ hw c d σ τ
  have he' := (hu N (by omega) hf (freq_cover ha.1.1 hb) W T Γ hw).2 c d σ τ
  exact he'.trans (Move.normalize (grid_budget K ha hs hn hb (show A = 2^m from rfl)))

end
end TriangleSN15.Build
end SN15GridFinal


section SN15TableSelect
namespace TriangleSN15.Table
open Finset Real TriangleSN15.Move TriangleSN15.Far TriangleSN15.Moment
noncomputable section

def cutAt (G : Finset ℝ) (b : ℝ) := G.filter (· ≤ b)
def count (G : Finset ℝ) := ∑ y ∈ G, znM y

/-- Take all zeros up to the last height that fits in the capacity. -/
theorem select {a b : ℝ} {cap : ℕ} {G : Finset ℝ}
    (hg : ∀ y, y ∈ G ↔ a < y ∧ y ≤ b ∧ 0 < znM y)
    (hover : cap < count G) (hsmall : ∀ y ∈ G, znM y ≤ cap) :
    ∃ B : ℝ, a < B ∧ ∃ Γ : Finset ℝ,
      (∀ y, y ∈ Γ ↔ a < y ∧ y ≤ B ∧ 0 < znM y) ∧ B ∈ Γ ∧
      count Γ ≤ cap ∧ ∀ y : ℝ, B < y → 0 < znM y →
        (∀ z : ℝ, B < z → z < y → znM z = 0) → cap < count Γ + znM y := by
  have hne : G.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,count,sum_empty] at hover
    omega
  let u := G.min' hne
  have hu : u ∈ G := min'_mem _ hne
  have he : cutAt G u = {u} := by
    ext y
    rw [cutAt,mem_filter,mem_singleton]
    exact ⟨fun hy => le_antisymm hy.2 (min'_le _ _ hy.1),by rintro rfl; exact ⟨hu,le_rfl⟩⟩
  let H := G.filter (fun y => count (cutAt G y) ≤ cap)
  have hH : H.Nonempty := by
    refine ⟨u,mem_filter.mpr ⟨hu,?_⟩⟩
    rw [he,count,sum_singleton]
    exact hsmall u hu
  let B := H.max' hH
  have hB : B ∈ H := max'_mem _ hH
  obtain ⟨hb,hc⟩ := mem_filter.mp hB
  obtain ⟨hab,hbb,_⟩ := (hg B).mp hb
  refine ⟨B,hab,cutAt G B,?_,mem_filter.mpr ⟨hb,le_rfl⟩,hc,?_⟩
  · intro y
    rw [cutAt,mem_filter,hg]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.trans hbb,h.2.2⟩,h.2.1⟩⟩
  intro y hy hy' hnext
  have hyb : y ≤ b := by
    by_contra! hlt
    have eq : cutAt G B = G := by
      apply filter_eq_self.mpr
      intro z hz
      obtain ⟨_,hzb,hz'⟩ := (hg z).mp hz
      exact le_of_not_gt fun h => hz'.ne' (hnext _ h (hzb.trans_lt hlt))
    rw [eq] at hc
    omega
  have hym := (hg y).mpr ⟨hab.trans hy,hyb,hy'⟩
  have eq : cutAt G y = insert y (cutAt G B) := by
    ext z
    rw [cutAt,mem_filter,mem_insert,cutAt,mem_filter]
    constructor
    · rintro ⟨hz,hzy⟩
      rcases hzy.eq_or_lt with rfl|hlt
      · exact Or.inl rfl
      exact Or.inr ⟨hz,le_of_not_gt fun h => ((hg z).mp hz).2.2.ne' (hnext z h hlt)⟩
    · rintro (rfl|⟨hz,hz'⟩)
      · exact ⟨hym,le_rfl⟩
      exact ⟨hz,hz'.trans hy.le⟩
  have hn : y ∉ cutAt G B := fun h => hy.not_ge (mem_filter.mp h).2
  by_contra! hle
  apply hy.not_ge
  apply le_max' H y
  refine mem_filter.mpr ⟨hym,?_⟩
  rw [eq,count,sum_insert hn,add_comm]
  exact hle

end
end TriangleSN15.Table
end SN15TableSelect

