import Mathlib

import Conjectures.TriangleLogSaving.Bi02.Defs
import Conjectures.TriangleLogSaving.Bi02.Growth
import Conjectures.TriangleLogSaving.Bi02.Series
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesPerron

/- BN07. A Schwarz integral estimate after a half-plane to disk change of
coordinates controls the integral of the logarithmic derivative on every
unit segment. At distance d from the edge this costs only one inverse power
of d. The two short sides can afford the pointwise estimate. We then use
the half-integer Perron formula with height (2N)^8.
The BI02 ingredients reused below are credited at the relevant lemmas. -/

namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

/-- Schwarz's formula, in the form needed to integrate the derivative over a
short line segment. The data on the circle involve only the real part. -/
theorem schwarz {L : ℂ → ℂ} {r : ℝ} {w : ℂ} (hr : 0 < r)
    (hL : AnalyticOnNhd ℂ L (closedBall 0 r)) (hw : w ∈ ball 0 r) :
    ‖deriv L w‖ ≤ Real.circleAverage
      (fun z => 2 * ‖z‖ / ‖z-w‖^2 * |(L z).re|) 0 r := by
  let u := fun z => (L z).re
  let f := fun v => Real.circleAverage
    (fun z => herglotzRieszKernel 0 v z • (u z : ℂ)) 0 r
  have hu : ContinuousOn u (sphere 0 r) :=
    Complex.continuous_re.comp_continuousOn (hL.continuousOn.mono sphere_subset_closedBall)
  have hi : CircleIntegrable u 0 r := hu.circleIntegrable hr.le
  have hii : CircleIntegrable (fun z => (u z : ℂ)) 0 r :=
    (Complex.continuous_ofReal.comp_continuousOn hu).circleIntegrable hr.le
  have hne : ∀ v ∈ ball (0 : ℂ) r, v ∉ sphere 0 |r| := by
    intro v hv
    rw [abs_of_pos hr, mem_sphere]
    exact (mem_ball.mp hv).ne
  have hd : ∀ v ∈ ball (0 : ℂ) r, HasDerivAt f
      (Real.circleAverage (fun z => (2*z/(z-v)^2) • (u z : ℂ)) 0 r) v :=
    fun v hv => hasDerivAt_circleAverage_herglotzRieszKernel_smul hii (hne v hv)
  have ha : AnalyticOnNhd ℂ f (ball 0 r) :=
    DifferentiableOn.analyticOnNhd
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt) isOpen_ball
  have hhr : HarmonicOnNhd u (closedBall 0 r) :=
    fun z hz => (hL z hz).harmonicAt_re
  have hzero : ∀ v ∈ ball (0 : ℂ) r, (f v - L v).re = 0 := by
    intro v hv
    rw [Complex.sub_re, sub_eq_zero]
    exact (re_circleAverage_herglotzRieszKernel_smul hi (hne v hv)).trans
      (hhr.circleAverage_re_herglotzRieszKernel_smul hv)
  obtain ⟨c,hc⟩ := (ha.sub (hL.mono ball_subset_closedBall)).eq_const_of_re_eq_const
    hzero isOpen_ball ((convex_ball _ _).isConnected ⟨_,hw⟩)
  have he : L =ᶠ[𝓝 w] fun z => f z - c := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    have : f z - L z = c := hc z hz
    rw [← this, sub_sub_cancel]
  rw [he.deriv_eq, ((hd w hw).sub_const c).deriv]
  refine Real.norm_circleAverage_le_circleAverage_norm.trans (le_of_eq ?_)
  congr 1
  funext z
  simp [norm_pow, u]

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

/- The logarithm construction and the lower bound from Jensen's formula are
adapted from zzgtzsgm, Bi02/Growth, commit 407c43093, itself adapted from
carl-joseph-lee, P052V2, commit ce5f3c7ce. Apache License 2.0. -/
theorem logarithm {H : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : ∀ z ∈ ball c r, AnalyticAt ℂ H z ∧ H z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ AnalyticOnNhd ℂ L (ball c r) ∧
      ∀ z ∈ ball c r, deriv L z = deriv H z / H z ∧ H z = H c * Complex.exp (L z) := by
  have hd : DifferentiableOn ℂ (fun z => deriv H z / H z) (ball c r) :=
    fun z hz => (((hh z hz).1.deriv.div (hh z hz).1 (hh z hz).2).differentiableAt).differentiableWithinAt
  obtain ⟨L,hl,hl'⟩ := hd.isExactOn_ball.with_val_at c 0
  let f := fun z => H z / Complex.exp (L z)
  have hf : ∀ z ∈ ball c r, HasDerivAt f 0 z := by
    intro z hz
    have h := (hh z hz).1.differentiableAt.hasDerivAt.div (hl' z hz).cexp (Complex.exp_ne_zero _)
    convert h using 1
    have h0 := (hh z hz).2
    field_simp
    ring
  have hL : DifferentiableOn ℂ L (ball c r) :=
    fun z hz => (hl' z hz).differentiableAt.differentiableWithinAt
  refine ⟨L,hl,hL.analyticOnNhd isOpen_ball,fun z hz => ⟨(hl' z hz).deriv,?_⟩⟩
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (f:=f) (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hf w hw).deriv) hz (mem_ball_self hr)
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp (by simpa [f,hl] using he)

open MeromorphicOn InnerProductSpace

private theorem jensen_lower {c : ℂ} {R : ℝ} {Z : ℂ → ℂ}
    (hR : 0 < R) (hZ : AnalyticOnNhd ℂ Z (closedBall c |R|)) (hc : 1 ≤ ‖Z c‖) :
    0 ≤ Real.circleAverage (fun z => Real.log ‖Z z‖) c R := by
  have hz : Z c ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [hZ.circleAverage_log_norm hz]
  refine add_nonneg (finsum_nonneg fun u => ?_) (Real.log_nonneg hc)
  by_cases hu : u ∈ closedBall c |R|
  · by_cases he : u = c
    · subst u
      simp [AnalyticOnNhd.divisor_apply,hZ,(hZ c hu).analyticOrderAt_eq_zero.mpr hz]
    have hp : 0 < ‖c-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    have hd : ‖c-u‖ ≤ R := by rwa [mem_closedBall,abs_of_pos hR,dist_eq_norm'] at hu
    exact mul_nonneg (mod_cast hZ.divisor_nonneg ..)
      (Real.log_nonneg (by rw [← div_eq_mul_inv,le_div_iff₀ hp,one_mul]; exact hd))
  · simp [hu]


theorem mean_re {F Z H L : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 |r|))
    (hZ : AnalyticOnNhd ℂ Z (closedBall 0 |r|))
    (hL : AnalyticOnNhd ℂ L (closedBall 0 |r|))
    (hf : 1 ≤ ‖F 0‖) (hz : 1 ≤ ‖Z 0‖)
    (hb : ∀ z ∈ closedBall (0 : ℂ) |r|, ‖F z‖ ≤ M ∧ ‖Z z‖ ≤ M ∧
        F z = H z * Z z ∧ H z = H 0 * Complex.exp (L z)) :
    Real.circleAverage (fun z => |(L z).re|) 0 r ≤ 4 * Real.log M := by
  have h0 : (0 : ℂ) ∈ closedBall 0 |r| := mem_closedBall_self (abs_nonneg _)
  have hf0 : F 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz0 : Z 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hh : H 0 ≠ 0 := left_ne_zero_of_mul ((hb 0 h0).2.2.1 ▸ hf0)
  let U := fun z => |(L z).re|
  let V := fun z => Real.log ‖F z‖
  let W := fun z => Real.log ‖Z z‖
  let A := U + V + W
  let B := fun z => if Z z = 0 then 0 else A z
  have hiU : CircleIntegrable U 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    have ha := hL.continuousOn.mono sphere_subset_closedBall
    rw [abs_of_pos hr] at ha
    exact (Complex.continuous_re.comp_continuousOn ha).abs
  have hiV : CircleIntegrable V 0 r :=
    (hF.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hiW : CircleIntegrable W 0 r :=
    (hZ.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have he : A =ᶠ[codiscreteWithin (sphere 0 |r|)] B := by
    have hgood := hZ.preimage_zero_mem_codiscreteWithin hz0 h0
      ((convex_closedBall _ _).isConnected ⟨_,h0⟩)
    filter_upwards [codiscreteWithin_mono sphere_subset_closedBall hgood] with z h
    change Z z ≠ 0 at h
    simp [B,h]
  have hn : Real.circleAverage A 0 r ≤ 4 * Real.log M := by
    rw [Real.circleAverage_congr_codiscreteWithin he hr.ne']
    apply Real.circleAverage_mono_on_of_le_circle
      (((hiU.add hiV).add hiW).congr_codiscreteWithin he)
    intro z h
    by_cases hn : Z z = 0
    · simp only [B,hn,ite_true]
      have hnn := Real.log_nonneg hM
      linarith
    obtain ⟨h1,h2,h3,h4⟩ := hb z (sphere_subset_closedBall h)
    have hfz : F z ≠ 0 := by rw [h3,h4]; exact mul_ne_zero (mul_ne_zero hh (Complex.exp_ne_zero _)) hn
    have h5 := Real.log_le_log (norm_pos_iff.mpr hfz) h1
    have h6 := Real.log_le_log (norm_pos_iff.mpr hn) h2
    have h7 := Real.log_le_log (norm_pos_iff.mpr hf0) (hb 0 h0).1
    have h8 := Real.log_le_log (norm_pos_iff.mpr hz0) (hb 0 h0).2.1
    have h9 := Real.log_nonneg hf
    have h10 := Real.log_nonneg hz
    have h11 : Real.log ‖F 0‖ = Real.log ‖H 0‖ + Real.log ‖Z 0‖ := by
      rw [(hb 0 h0).2.2.1,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hh) (norm_ne_zero_iff.mpr hz0)]
    have h12 : Real.log ‖F z‖ = Real.log ‖H 0‖ + (L z).re + Real.log ‖Z z‖ := by
      rw [h3,h4,norm_mul,norm_mul,Complex.norm_exp,Real.log_mul
        (mul_ne_zero (norm_ne_zero_iff.mpr hh) (Real.exp_pos _).ne')
        (norm_ne_zero_iff.mpr hn), Real.log_mul (norm_ne_zero_iff.mpr hh) (Real.exp_pos _).ne',
        Real.log_exp]
    simp only [B,hn,ite_false,A,Pi.add_apply,U,V,W]
    rcases le_total 0 (L z).re with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  change Real.circleAverage (U + V + W) 0 r ≤ _ at hn
  rw [Real.circleAverage_add (hiU.add hiV) hiW, Real.circleAverage_add hiU hiV] at hn
  exact le_trans ((le_add_of_nonneg_right (jensen_lower hr hF hf)).trans
    (le_add_of_nonneg_right (jensen_lower hr hZ hz))) hn

end
end BNSeven

open VariationBI

namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI

def rad (b d : ℝ) := 1 - d / (8*b)
def back (b : ℝ) (u : ℂ) := (u-b)/(u+b)
def den (b : ℝ) (u z : ℂ) := z*(u+b)-(u-b)
def pole (b y : ℝ) (z : ℂ) :=
  if 1/4 ≤ ‖1-z‖ then y + ((b : ℂ)*(1+z)/(1-z)).im else y

variable {b d x t y : ℝ}

theorem rad_mem (hb : 8 ≤ b) (hd : 0 < d) (hd1 : d ≤ 1) :
    0 < rad b d ∧ rad b d < 1 := by
  have hb0 : 0 < 8*b := by linarith
  unfold rad
  constructor
  · rw [sub_pos, div_lt_iff₀ hb0]; linarith
  · exact sub_lt_self _ (div_pos hd hb0)

theorem norm_upper (hb : 8 ≤ b) (hx : 0 < x) (hx4 : x ≤ 4) (ht : |t-y| ≤ 1) :
    ‖vert x (t-y)+(b:ℂ)‖ ≤ 2*b ∧ ‖vert x (t-y)-(b:ℂ)‖ ≤ 2*b := by
  have hb0 : 0 ≤ b := by linarith
  have hu : ‖vert x (t-y)‖ ≤ 5 := by
    unfold vert
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
    linarith
  have hbn : ‖(b:ℂ)‖ = b := by simp [abs_of_nonneg hb0]
  exact ⟨(norm_add_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩

theorem back_inside (hb : 8 ≤ b) (hd : 0 < d)
    (hx : d ≤ x) (hx4 : x ≤ 4) (ht : |t-y| ≤ 1) :
    let u := vert x (t-y)
    u+(b:ℂ) ≠ 0 ∧ back b u ∈ ball 0 (rad b d) ∧
    ∀ z ∈ sphere (0 : ℂ) (rad b d), d/2 ≤ ‖den b u z‖ := by
  intro u
  have hb0 : 0 < b := by linarith
  have hn : u+(b:ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp [u] at he
    linarith
  have hnp := norm_pos_iff.mpr hn
  have hi : ‖u+(b:ℂ)‖^2 - ‖u-(b:ℂ)‖^2 = 4*b*x := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,u,vert_re,vert_im]
    ring
  obtain ⟨hp,hm⟩ := norm_upper hb (hd.trans_le hx) hx4 ht
  change ‖u+(b:ℂ)‖ ≤ 2*b at hp
  change ‖u-(b:ℂ)‖ ≤ 2*b at hm
  have hgap : d ≤ ‖u+(b:ℂ)‖ - ‖u-(b:ℂ)‖ := by
    apply le_of_mul_le_mul_right _ (show 0 < ‖u+(b:ℂ)‖+‖u-(b:ℂ)‖ by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hp hm) hd.le]
  have hg : d/2 ≤ rad b d * ‖u+(b:ℂ)‖ - ‖u-(b:ℂ)‖ := by
    have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ d / (8*b) by positivity)
    rw [show d / (8*b) * (2*b) = d/4 by field_simp; ring] at hmul
    unfold rad
    linarith
  refine ⟨hn, ?_, ?_⟩
  · rw [mem_ball,dist_zero_right,back,norm_div,div_lt_iff₀ hnp]
    linarith
  · intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    refine le_trans ?_ (norm_sub_norm_le (z*(u+(b:ℂ))) (u-(b:ℂ)))
    rwa [norm_mul,hz]

theorem den_bound (hb : 8 ≤ b) (hd : 0 < d) (hx : d ≤ x) (hx4 : x ≤ 4)
    (ht : |t-y| ≤ 1) (z : ℂ) (hz : z ∈ sphere 0 (rad b d)) :
    d^2 + (t-pole b y z)^2 ≤ 20 * ‖den b (vert x (t-y)) z‖^2 := by
  let u := vert x (t-y)
  have he : den b u z = (b:ℂ)*(1+z) - (1-z)*u := by unfold den; ring
  have h1 : d/2 ≤ ‖den b u z‖ := (back_inside hb hd hx hx4 ht).2.2 z hz
  suffices h2 : |t - pole b y z| ≤ 4 * ‖den b u z‖ by
    change d^2 + (t-pole b y z)^2 ≤ 20 * ‖den b u z‖^2
    nlinarith [sq_le_sq.mpr (h2.trans (le_abs_self _))]
  unfold pole
  split_ifs with hs
  · have hn : 1-z ≠ 0 := norm_pos_iff.mp (by linarith)
    let v := (b:ℂ)*(1+z)/(1-z)
    have hv : den b u z = (1-z)*(v-u) := by
      rw [he,mul_sub,mul_div_cancel₀ _ hn]
    have ht' : |t - (y + v.im)| ≤ ‖v-u‖ := by
      have h := Complex.abs_im_le_norm (v-u)
      rw [Complex.sub_im, show u.im = t-y by simp [u], abs_sub_comm] at h
      rwa [show t - (y + v.im) = t-y-v.im by ring]
    rw [hv,norm_mul]
    exact ht'.trans (by nlinarith [norm_nonneg (v-u)])
  · have h1z : ‖1-z‖ < 1/4 := lt_of_not_ge hs
    have hu : ‖u+(b:ℂ)‖ ≤ 2*b := (norm_upper hb (hd.trans_le hx) hx4 ht).1
    have ht' : den b u z = 2*(b:ℂ)-(1-z)*(u+b) := by unfold den; ring
    have hn := norm_sub_norm_le (2*(b:ℂ)) ((1-z)*(u+b))
    rw [← ht',norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < b by linarith),norm_mul] at hn
    have hp := mul_le_mul h1z.le hu (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
    linarith

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

theorem cauchy_int {d : ℝ} (hd : 0 < d) (q l r : ℝ) :
    (∫ t in l..r, 1 / (d^2+(t-q)^2)) ≤ 4/d := by
  have hd' : ∀ t : ℝ, 0 < d^2+(t-q)^2 := fun t => by positivity
  have hc : Continuous (fun t : ℝ => 1 / (d^2+(t-q)^2)) :=
    by
      apply Continuous.div continuous_const
      · exact (continuous_const (y := d^2)).add ((continuous_id'.sub (continuous_const (y := q))).pow 2)
      · exact fun t => (hd' t).ne'
  let g := fun t => Real.arctan ((t-q)/d) / d
  have h : ∀ t : ℝ, HasDerivAt g (1/(d^2+(t-q)^2)) t := by
    intro t
    have hm := (Real.hasDerivAt_arctan ((t-q)/d)).comp t
      (((hasDerivAt_id' t).sub_const q).div_const d)
    convert hm.div_const d using 1
    · rfl
    · have h0 := hd' t
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable l r)]
  unfold g
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith [Real.arctan_lt_pi_div_two ((r-q)/d), Real.neg_pi_div_two_lt_arctan ((l-q)/d), Real.pi_lt_four]

theorem transfer {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {f : ℝ → ℂ → ℝ} {u : ℝ → ℝ} {v : ℂ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ sphere 0 r))
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (sphere 0 r))
    (h1 : ∀ t ∈ Icc a b, u t ≤ Real.circleAverage (f t) 0 r)
    (h2 : ∀ z ∈ sphere (0:ℂ) r, (∫ t in a..b, f t z) ≤ v z) :
    (∫ t in a..b, u t) ≤ Real.circleAverage v 0 r := by
  let R := 2 * Real.pi
  have hR : 0 < R := by unfold R; positivity
  let g := fun (t s : ℝ) => f t (circleMap 0 r s)
  have hc : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc 0 R) := by
    exact hf.comp (f := fun p : ℝ × ℝ => (p.1,circleMap 0 r p.2))
      (continuous_fst.prodMk ((continuous_circleMap _ _).comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,circleMap_mem_sphere _ hr.le _⟩)
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 R))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hiu : IntegrableOn u (Ioc a b) :=
    (hu.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hiv : IntegrableOn (fun s => v (circleMap 0 r s)) (Ioc 0 R) := by
    have ht : Continuous (fun s => v (circleMap 0 r s)) :=
      hv.comp_continuous (continuous_circleMap _ _) (fun s => circleMap_mem_sphere _ hr.le _)
    exact (ht.integrableOn_Icc (a := 0) (b := R)).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hab]
  have he : (∫ t in Ioc a b, u t) ≤
      ∫ t in Ioc a b, R⁻¹ * ∫ s in Ioc 0 R, g t s := by
    apply setIntegral_mono_on hiu (hi.integral_prod_left.const_mul R⁻¹) measurableSet_Ioc
    intro t ht
    have h := h1 t (Ioc_subset_Icc_self ht)
    rw [Real.circleAverage_def,intervalIntegral.integral_of_le hR.le,smul_eq_mul] at h
    exact h
  rw [integral_const_mul,integral_integral_swap hi] at he
  rw [Real.circleAverage_def,intervalIntegral.integral_of_le hR.le,smul_eq_mul]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le))
  apply setIntegral_mono_on hi.integral_prod_right hiv measurableSet_Ioc
  intro s _
  have h := h2 (circleMap 0 r s) (circleMap_mem_sphere _ hr.le _)
  rw [intervalIntegral.integral_of_le hab] at h
  exact h

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI

def mob (b a y : ℝ) (z : ℂ) := vert a y + (b:ℂ)*(1+z)/(1-z)
def ker (b x y t : ℝ) (z : ℂ) := 4*b / ‖den b (vert x (t-y)) z‖^2

variable {a b d y x t : ℝ}

theorem mob_at (hb : 8 ≤ b) (a y : ℝ) {z : ℂ} (hz : z ∈ ball 0 1) :
    a < (mob b a y z).re ∧ AnalyticAt ℂ (mob b a y) z := by
  rw [mem_ball,dist_zero_right] at hz
  have hz' : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  constructor
  · rw [mob,Complex.add_re,vert_re,lt_add_iff_pos_right,Complex.div_re,← add_div]
    apply div_pos _ (Complex.normSq_pos.mpr hz')
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.one_re,
      Complex.add_im,Complex.one_im,Complex.sub_re,Complex.sub_im,Complex.mul_im]
    have hs := Complex.sq_norm_sub_sq_re z
    have hnn := norm_nonneg z
    have ht : 0 < 1 - z.re^2 - z.im^2 := by nlinarith
    convert mul_pos (show 0 < b by linarith) ht using 1
    ring
  · have hi : AnalyticAt ℂ (fun z : ℂ => z) z := analyticAt_id
    have hm : AnalyticAt ℂ (fun z : ℂ => (b:ℂ)*(1+z)) z :=
      (analyticAt_const (v := (b:ℂ))).mul ((analyticAt_const (v := (1:ℂ))).add hi)
    have hn : AnalyticAt ℂ (fun z : ℂ => 1-z) z := (analyticAt_const (v := (1:ℂ))).sub hi
    exact (analyticAt_const (v := vert a y)).add (hm.div hn hz')

theorem inv_at (hb : 8 ≤ b) (a y : ℝ) {u : ℂ} (hn : u+(b:ℂ) ≠ 0) :
    mob b a y (back b u) = vert a y + u ∧
    HasDerivAt (mob b a y) ((u+b)^2/(2*b)) (back b u) := by
  have hb0 : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz : 1-back b u = 2*b/(u+b) := by unfold back; field_simp; ring
  have hz' : 1-back b u ≠ 0 := by rw [hz]; exact div_ne_zero (mul_ne_zero two_ne_zero hb0) hn
  constructor
  · rw [mob,hz,back]
    congr 1
    field_simp
    ring
  · have h := (((hasDerivAt_id' (back b u)).const_add (1:ℂ)).const_mul (b:ℂ)).div
      ((hasDerivAt_id' (back b u)).const_sub (1:ℂ)) hz'
    convert h.const_add (vert a y) using 1
    · rfl
    rw [hz]
    unfold back
    field_simp
    ring

theorem mob_size (hb : 8 ≤ b) (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (ha2 : a ≤ 2) {T : ℝ} (hT : 1 ≤ T) (hdT : 1/d ≤ T)
    (hy : |y| ≤ T) {z : ℂ} (hz : z ∈ closedBall 0 (rad b d)) :
    1 + ‖mob b a y z‖ ≤ (4 + 16*b^2) * T := by
  have hb0 : 0 < b := by linarith
  rw [mem_closedBall,dist_zero_right] at hz
  have hden : d/(8*b) ≤ ‖1-z‖ := by
    have hp := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at hp
    unfold rad at hz
    linarith
  have hden0 : 0 < ‖1-z‖ := (show 0 < d/(8*b) by positivity).trans_le hden
  have h1 : ‖vert a y‖ ≤ 2+T := by
    unfold vert
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    linarith
  have h2 : ‖1+z‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith [(rad_mem hb hd hd1).2]
  have h3 : ‖(b:ℂ)*(1+z)/(1-z)‖ ≤ 16*b^2*T := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb0]
    calc
      _ ≤ b * 2 / (d/(8*b)) := by gcongr
      _ = 16*b^2*(1/d) := by field_simp; ring
      _ ≤ _ := by gcongr
  unfold mob
  linarith [norm_add_le (vert a y) ((b:ℂ)*(1+z)/(1-z))]

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI

variable {b d x t y : ℝ}

theorem ker_cont (hb : 8 ≤ b) (hd : 0 < d)
    (hx : d ≤ x) (hx4 : x ≤ 4) (ht : |t-y| ≤ 1)
    {z : ℂ} (hz : z ∈ sphere 0 (rad b d)) :
    ContinuousAt (fun p : ℝ × ℂ => ker b x y p.1 p.2) (t,z) := by
  have hn : 0 < ‖den b (vert x (t-y)) z‖ :=
    (half_pos hd).trans_le ((back_inside hb hd hx hx4 ht).2.2 z hz)
  unfold ker
  have hc : Continuous (fun p : ℝ × ℂ => den b (vert x (p.1-y)) p.2) := by
    unfold den vert
    fun_prop
  exact continuousAt_const.div (hc.continuousAt.norm.pow 2) (pow_pos hn 2).ne'

theorem ker_bound (hb : 8 ≤ b) (hd : 0 < d)
    (hx : d ≤ x) (hx4 : x ≤ 4) (ht : |t-y| ≤ 1)
    {z : ℂ} (hz : z ∈ sphere 0 (rad b d)) :
    ker b x y t z ≤ 16*b/d^2 := by
  have hb0 : 0 < b := by linarith
  have h := (back_inside hb hd hx hx4 ht).2.2 z hz
  unfold ker
  calc
    _ ≤ 4*b/(d/2)^2 := by gcongr
    _ = _ := by ring

theorem ker_mass (hb : 8 ≤ b) (hd : 0 < d)
    (hx : d ≤ x) (hx4 : x ≤ 4)
    {l r : ℝ} (hlr : l ≤ r) (ht : ∀ t ∈ Icc l r, |t-y| ≤ 1)
    {z : ℂ} (hz : z ∈ sphere 0 (rad b d)) :
    (∫ t in l..r, ker b x y t z) ≤ 320*b/d := by
  have hb0 : 0 < b := by linarith
  let q := pole b y z
  let g := fun t : ℝ => 1 / (d^2+(t-q)^2)
  have hg : Continuous g := by
    unfold g
    apply Continuous.div continuous_const
    · exact (continuous_const (y := d^2)).add ((continuous_id'.sub (continuous_const (y := q))).pow 2)
    · exact fun t => (show 0 < d^2+(t-q)^2 by positivity).ne'
  have hk : ContinuousOn (fun t => ker b x y t z) (Icc l r) := by
    intro t h
    exact ((ker_cont hb hd hx hx4 (ht t h) hz).comp (f := fun t => (t,z))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hm : (∫ t in l..r, ker b x y t z) ≤ ∫ t in l..r, 80*b*g t := by
    refine intervalIntegral.integral_mono_on hlr (hk.intervalIntegrable_of_Icc hlr)
      ((continuous_const.mul hg).intervalIntegrable _ _) ?_
    intro t h
    have ht' := ht t h
    have hn : 0 < ‖den b (vert x (t-y)) z‖ :=
      (half_pos hd).trans_le ((back_inside hb hd hx hx4 ht').2.2 z hz)
    have hh : d^2+(t-q)^2 ≤ 20 * ‖den b (vert x (t-y)) z‖^2 :=
      den_bound hb hd hx hx4 ht' z hz
    unfold ker g
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hh hb0.le]
  rw [intervalIntegral.integral_const_mul] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left (cauchy_int hd q l r)
    (by positivity : (0:ℝ) ≤ 80*b)).trans (le_of_eq (by ring)))

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI

variable {b d a x y t M : ℝ}

theorem scaled_schwarz {L : ℂ → ℂ} (hb : 8 ≤ b) (hd : 0 < d) (hd1 : d ≤ 1)
    (hx : d ≤ x) (hx4 : x ≤ 4) (ht : |t-y| ≤ 1)
    (hL : AnalyticOnNhd ℂ L (ball 0 1)) :
    let u := vert x (t-y)
    2*b / ‖u+(b:ℂ)‖^2 * ‖deriv L (back b u)‖ ≤
      Real.circleAverage (fun z => ker b x y t z * (rad b d * |(L z).re|)) 0 (rad b d) := by
  intro u
  have hb' : 0 < b := by linarith
  obtain ⟨h1,h2⟩ := rad_mem hb hd hd1
  obtain ⟨hn,hw,hg⟩ := back_inside hb hd hx hx4 ht
  change u + (b:ℂ) ≠ 0 at hn
  have hc := schwarz h1 (hL.mono (closedBall_subset_ball h2)) hw
  refine (mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*b / ‖u+(b:ℂ)‖^2 by positivity)).trans ?_
  rw [← smul_eq_mul,← Real.circleAverage_smul]
  refine le_of_eq (Real.circleAverage_congr_sphere ?_)
  intro z hz
  rw [abs_of_pos h1] at hz
  have hpos : 0 < ‖den b u z‖ := (half_pos hd).trans_le (hg z hz)
  have hu : 0 < ‖u+(b:ℂ)‖ := norm_pos_iff.mpr hn
  have he : z - back b u = den b u z / (u+b) := by
    unfold back den; field_simp
  rw [mem_sphere,dist_zero_right] at hz
  change 2*b / ‖u+(b:ℂ)‖^2 * (2*‖z‖ / ‖z-back b u‖^2 * |(L z).re|) =
    4*b / ‖den b u z‖^2 * (rad b d * |(L z).re|)
  rw [he,norm_div,hz]
  field_simp
  ring

def ld (H : ℂ → ℂ) (s : ℂ) := -(deriv H s / H s)

theorem witness {F Z H : ℂ → ℂ} (hb : 8 ≤ b) (hd : 0 < d) (hd1 : d ≤ 1)
    (hM : 1 ≤ M) (hF : 1 ≤ ‖F (vert (a+b) y)‖) (hZ : 1 ≤ ‖Z (vert (a+b) y)‖)
    (ha : ∀ s : ℂ, a < s.re → AnalyticAt ℂ F s ∧ AnalyticAt ℂ Z s ∧ AnalyticAt ℂ H s ∧
      H s ≠ 0 ∧ F s = H s * Z s)
    (hbound : ∀ z ∈ closedBall (0:ℂ) (rad b d),
      ‖F (mob b a y z)‖ ≤ M ∧ ‖Z (mob b a y z)‖ ≤ M) :
    ∃ G : ℂ → ℝ, ContinuousOn G (sphere 0 (rad b d)) ∧ (∀ z, 0 ≤ G z) ∧
      Real.circleAverage G 0 (rad b d) ≤ 4 * Real.log M ∧
      ∀ x t, d ≤ x → x ≤ 4 → |t-y| ≤ 1 →
      ‖ld H (vert (a+x) t)‖ ≤ Real.circleAverage (fun z => ker b x y t z * G z) 0 (rad b d) := by
  let m := mob b a y
  let r := rad b d
  obtain ⟨hr,hr1⟩ := rad_mem hb hd hd1
  have hm : ∀ z ∈ ball (0:ℂ) 1,
      AnalyticAt ℂ (F ∘ m) z ∧ AnalyticAt ℂ (Z ∘ m) z ∧ AnalyticAt ℂ (H ∘ m) z ∧
        (H ∘ m) z ≠ 0 ∧ (F ∘ m) z = (H ∘ m) z * (Z ∘ m) z := by
    intro z hz
    obtain ⟨hm1,hm2⟩ := mob_at hb a y hz
    obtain ⟨h1,h2,h3,h4,h5⟩ := ha _ hm1
    exact ⟨h1.comp hm2, h2.comp hm2, h3.comp hm2, h4, h5⟩
  obtain ⟨L,_,hL,hder⟩ := logarithm (H := H ∘ m) (c := 0) zero_lt_one
    (fun z hz => ⟨(hm z hz).2.2.1,(hm z hz).2.2.2.1⟩)
  have hs : closedBall (0:ℂ) |r| ⊆ ball 0 1 := by
    rw [abs_of_pos hr]; exact closedBall_subset_ball hr1
  have h0 : m 0 = vert (a+b) y := by simp [m,mob,vert]; ring
  have hmean := mean_re (F := F ∘ m) (Z := Z ∘ m) (H := H ∘ m) (L := L) hr hM
    (fun z hz => (hm z (hs hz)).1) (fun z hz => (hm z (hs hz)).2.1)
    (hL.mono hs) (by simpa only [Function.comp_apply,h0]) (by simpa only [Function.comp_apply,h0])
    (fun z hz => by
      obtain ⟨hA,hB⟩ := hbound z (by rwa [abs_of_pos hr] at hz)
      exact ⟨hA,hB,(hm z (hs hz)).2.2.2.2,(hder z (hs hz)).2⟩)
  refine ⟨fun z => r * |(L z).re|, ?_, fun z => mul_nonneg hr.le (abs_nonneg _), ?_, ?_⟩
  · exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (hL.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr1)))).abs
  · change Real.circleAverage (r • fun z => |(L z).re|) 0 r ≤ _
    rw [Real.circleAverage_smul,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hmean hr.le).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) (Real.log_nonneg hM)) hr1.le)
  · intro x t hx hx4 ht
    let u := vert x (t-y)
    let w := back b u
    obtain ⟨hn,hw,_⟩ := back_inside hb hd hx hx4 ht
    have hw1 : w ∈ ball 0 1 := ball_subset_ball hr1.le hw
    have hu : 0 < ‖u+(b:ℂ)‖ := norm_pos_iff.mpr hn
    obtain ⟨he,hmm⟩ := inv_at hb a y hn
    have hw2 : m w = vert (a+x) t := by
      change mob b a y (back b (vert x (t-y))) = _
      rw [he]; unfold vert; push_cast; ring
    have hf := (ha (m w) (mob_at hb a y hw1).1).2.2.1.differentiableAt
    have hchain := (hf.hasDerivAt.comp w hmm).deriv
    refine le_trans (le_of_eq ?_) (scaled_schwarz hb hd hd1 hx hx4 ht hL)
    have hb' : 0 < b := by linarith
    have hx' : deriv (H ∘ m) w = deriv H (m w) * ((u+(b:ℂ))^2/(2*b)) := hchain
    change ‖ld H (vert (a+x) t)‖ = 2*b / ‖u+(b:ℂ)‖^2 * ‖deriv L w‖
    rw [← hw2,ld,norm_neg,(hder w hw1).1,hx',Function.comp_apply]
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb']
    have hh : 0 < ‖H (m w)‖ := norm_pos_iff.mpr (hm w hw1).2.2.2.1
    field_simp

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI

def box (a d T K : ℝ) (D : ℂ → ℂ) :=
  (∀ s : ℂ, a < s.re → DifferentiableAt ℂ D s) ∧
  (∀ x y : ℝ, a+d ≤ x → x ≤ 4 → |y| ≤ T → ‖D (vert x y)‖ ≤ K/d^2) ∧
  (∀ l r : ℝ, l ≤ r → r ≤ l+1 → |l| ≤ T →
    (∫ t in l..r, ‖D (vert (a+d) t)‖) ≤ K/d)

/-- The horizontal sides use a pointwise estimate. On a unit interval of
the vertical side, integration of the Schwarz kernel saves one factor of d. -/
theorem strip {F Z H : ℂ → ℂ} {a b d M T : ℝ} (hb : 8 ≤ b)
    (hd : 0 < d) (hd1 : d ≤ 1) (ha0 : 0 ≤ a) (_ha2 : a ≤ 2)
    (hM : 1 ≤ M) (hF : ∀ s : ℂ, a+b ≤ s.re → 1 ≤ ‖F s‖ ∧ 1 ≤ ‖Z s‖)
    (ha : ∀ s : ℂ, a < s.re → AnalyticAt ℂ F s ∧ AnalyticAt ℂ Z s ∧ AnalyticAt ℂ H s ∧
      H s ≠ 0 ∧ F s = H s * Z s)
    (hbound : ∀ y, |y| ≤ T → ∀ z ∈ closedBall (0:ℂ) (rad b d),
      ‖F (mob b a y z)‖ ≤ M ∧ ‖Z (mob b a y z)‖ ≤ M) :
    box a d T (1280*b*Real.log M) (ld H) := by
  have hb0 : 0 < b := by linarith
  have hlog := Real.log_nonneg hM
  have hr := (rad_mem hb hd hd1).1
  have hh : ∀ s : ℂ, a < s.re → DifferentiableAt ℂ (ld H) s := by
    intro s hs
    have hf := (ha s hs).2.2
    exact (hf.1.deriv.div hf.1 hf.2.1).neg.differentiableAt
  have hw := fun y hy => witness hb hd hd1 hM
    (hF (vert (a+b) y) (by simp)).1 (hF (vert (a+b) y) (by simp)).2 ha (hbound y hy)
  refine ⟨hh,?_,?_⟩
  · intro x y hx hx4 hy
    obtain ⟨G,hG,hpos,hmean,hg⟩ := hw y hy
    have h1 : d ≤ x-a := by linarith
    have h2 : x-a ≤ 4 := by linarith
    have h3 : |y-y| ≤ 1 := by simp
    have h4 := hg (x-a) y h1 h2 h3
    rw [show a + (x-a) = x by ring] at h4
    have hc : ContinuousOn (fun z => ker b (x-a) y y z) (sphere 0 (rad b d)) := by
      intro z hz
      exact ((ker_cont hb hd h1 h2 h3 hz).comp (f := fun z => (y,z))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    refine h4.trans (le_trans (b :=
      Real.circleAverage ((16*b/d^2) • G) 0 (rad b d)) ?_ ?_)
    · apply Real.circleAverage_mono ((hc.mul hG).circleIntegrable hr.le)
        (hG.circleIntegrable hr.le).const_smul
      rw [abs_of_pos hr]
      exact fun z hz => mul_le_mul_of_nonneg_right (ker_bound hb hd h1 h2 h3 hz) (hpos z)
    · rw [Real.circleAverage_smul, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 16*b/d^2)).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hb0.le hlog]) (sq_nonneg _)
  · intro l r hlr hrl hl
    obtain ⟨G,hG,hpos,hmean,hg⟩ := hw l hl
    have h1 : d ≤ 4 := by linarith
    have ht : ∀ t ∈ Icc l r, |t-l| ≤ 1 := by
      rintro t ⟨h2,h3⟩
      rw [abs_le]; constructor <;> linarith
    have hu : Continuous (fun t => ‖ld H (vert (a+d) t)‖) := by
      refine Continuous.norm (continuous_iff_continuousAt.mpr ?_)
      intro t
      exact (hh (vert (a+d) t) (by simp [hd])).continuousAt.comp
        (f := fun t => vert (a+d) t) (by unfold vert; fun_prop)
    let f := fun (t : ℝ) (z : ℂ) => ker b d l t z * G z
    have hf : ContinuousOn (Function.uncurry f) (Icc l r ×ˢ sphere 0 (rad b d)) := by
      rintro ⟨t,z⟩ ⟨h2,h3⟩
      exact (ker_cont hb hd le_rfl h1 (ht t h2) h3).continuousWithinAt.mul
        ((hG z h3).comp continuousWithinAt_snd (fun _ h => h.2))
    have hmass : ∀ z ∈ sphere (0:ℂ) (rad b d),
        (∫ t in l..r, f t z) ≤ ((320*b/d) • G) z := by
      intro z hz
      unfold f
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right (ker_mass hb hd le_rfl h1 hlr ht hz) (hpos z)
    have hs := transfer hlr hr hf hu.continuousOn (hG.const_smul (320*b/d))
      (fun t h => hg d t le_rfl h1 (ht t h)) hmass
    rw [Real.circleAverage_smul,smul_eq_mul] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_left hmean
      (by positivity : 0 ≤ 320*b/d)).trans (le_of_eq (by ring)))

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI Asymptotics

/-- Data independent of the height and of the distance from the open edge. -/
def inputs (θ b K : ℝ) (F Z H : ℂ → ℂ) :=
  (∀ s : ℂ, b ≤ s.re → 1 ≤ ‖F s‖ ∧ 1 ≤ ‖Z s‖) ∧
  (∀ s : ℂ, θ < s.re → AnalyticAt ℂ F s ∧ AnalyticAt ℂ Z s ∧ AnalyticAt ℂ H s ∧
      H s ≠ 0 ∧ F s = H s * Z s) ∧
  ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ s : ℂ, θ+d ≤ s.re →
    ‖F s‖ ≤ K / d * (1+‖s‖)^2 ∧ ‖Z s‖ ≤ K / d * (1+‖s‖)^2

namespace Init
/- Dirichlet series and integral identities adapted from zzgtzsgm,
Bi02/Growth, commit 407c43093, based on carl-joseph-lee, P052V2,
commit ce5f3c7ce, Apache License 2.0. We retain the explicit dependence
on the distance to the abscissa in the error integral. -/

private def partialCount (f : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
private def errorKernel (A : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  ((A x - x : ℝ) : ℂ) * (x : ℂ)^(-s-1)
private def regular (A : ℝ → ℝ) (s : ℂ) : ℂ :=
  s + s * (s-1) * (∫ x in Ici (1:ℝ), errorKernel A s x)
private def major (θ C : ℝ) (A : ℝ → ℝ) := ∀ x : ℝ, 1 ≤ x → |A x-x| ≤ C*x^θ
private def field (θ : ℝ) := {s : ℂ | θ < s.re}

private theorem sumO {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
  refine isBigO_iff.mpr ⟨C+1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p := (abs_le.mp (h n hn')).2
  simp only [partialCount, Nat.floor_natCast] at p
  have hle := Real.rpow_le_rpow_of_exponent_le hn' hθ
  rw [Real.rpow_one] at hle
  rw [Real.rpow_one,Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hf i),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

private theorem ls_bound {f : ℕ → ℝ} (h1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s) :
    ∀ᶠ r : ℝ in atTop, ∀ s : ℂ, s.re = r →
      1 ≤ ‖(s-1) * LSeries (fun n => (f n : ℂ)) s‖ := by
  let w := fun n => (f n : ℂ)
  have ha := LSeries.tendsto_atTop (f := w)
    (lt_of_le_of_lt (hs 2 (by norm_num)).abscissaOfAbsConv_le (by simp))
  have hl := (Complex.continuous_re.tendsto _).comp ha
  have hlt : (w 1).re < 3/2 := by simp [w,h1]; norm_num
  filter_upwards [hl.eventually (gt_mem_nhds hlt), eventually_ge_atTop (3:ℝ)] with r hr h3
  intro s sr
  have he : ∀ z : ℂ, z.re = r → 1 + (∑' n : ℕ, LSeries.term w z (n+2)) = LSeries w z := by
    intro z hz
    have hs' : Summable (LSeries.term w z) := hs _ (by linarith)
    simpa [Finset.sum_range_succ, LSeries, LSeries.term, w, h1] using
      hs'.sum_add_tsum_nat_add 2
  have hsr : Summable (fun n : ℕ => LSeries.term w (r:ℂ) (n+2)) :=
    (summable_nat_add_iff 2).mpr (hs _ (by simpa using show 1 < r by linarith))
  have hss : Summable (fun n : ℕ => LSeries.term w s (n+2)) :=
    (summable_nat_add_iff 2).mpr (hs _ (by linarith))
  have hn (n : ℕ) : ‖LSeries.term w s (n+2)‖ = (LSeries.term w (r:ℂ) (n+2)).re := by
    rw [LSeries.norm_term_eq, sr]
    have hn : n + 2 ≠ 0 := by omega
    simp only [LSeries.term, hn, ↓reduceIte, w, Complex.norm_real, Real.norm_of_nonneg (hf _)]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_div,
      Complex.ofReal_re]
  change (LSeries w (r:ℂ)).re < 3/2 at hr
  rw [← he _ rfl, Complex.add_re, Complex.one_re, Complex.re_tsum hsr, ← funext hn] at hr
  have hu := norm_tsum_le_tsum_norm hss.norm
  have hw : 1/2 ≤ ‖LSeries w s‖ := by
    rw [← he _ sr]
    linarith [norm_sub_le (1 + (∑' n : ℕ, LSeries.term w s (n+2))) (∑' n : ℕ, LSeries.term w s (n+2)),
      show ‖1 + (∑' n : ℕ, LSeries.term w s (n+2)) - (∑' n : ℕ, LSeries.term w s (n+2))‖ = 1 by simp]
  have hu' : 2 ≤ ‖s - 1‖ := by
    have ht := Complex.re_le_norm (s-1)
    simp only [Complex.sub_re,Complex.one_re] at ht
    linarith
  rw [norm_mul]
  exact le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2)) (mul_le_mul hu' hw (by norm_num) (norm_nonneg _))

private theorem measurable_acc (f : ℕ → ℝ) : Measurable (partialCount f) :=
  (measurable_of_countable (f := fun n => ∑ k ∈ Finset.Icc 1 n, f k)).comp
    (measurable_id'.nat_floor : Measurable fun x : ℝ => ⌊x⌋₊)

private theorem err_bound {A : ℝ → ℝ} {C θ δ : ℝ}
    (hC : 0 < C) (h : major θ C A) (_hd : θ < δ) (s : ℂ) (hs : δ ≤ s.re) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioi 1), ‖errorKernel A s x‖ ≤ C*x^(θ + (-δ-1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx : 1 < x := hx
  have hx0 : 0 < x := by linarith
  rw [errorKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, Real.rpow_add hx0, ← mul_assoc]
  exact mul_le_mul (h x hx.le)
    (Real.rpow_le_rpow_of_exponent_le hx.le (by simp; linarith)) (by positivity) (by positivity)

private theorem reg_L {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) (s : ℂ) (hs : 1 < s.re) :
    regular (partialCount f) s = (s-1) * LSeries (fun n => (f n : ℂ)) s := by
  have hI : IntegrableOn (errorKernel (partialCount f) s) (Ioi 1) := by
    have hi : IntegrableOn (fun x : ℝ => C*x^(θ + (-s.re-1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
    exact hi.mono' (by
      have hm := measurable_acc f
      unfold errorKernel
      fun_prop) (err_bound hC h (by linarith : θ < s.re) s le_rfl)
  have hz : (-s).re < -1 := by simp; linarith
  have hi : IntegrableOn (fun t : ℝ => (t:ℂ)^(-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hz (by norm_num)
  have he : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (1:ℝ)),
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (f k : ℂ)) * (x:ℂ)^(-(s+1)) =
      errorKernel (partialCount f) s x + (x:ℂ)^(-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 1 < x := hx
    have h0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
    have ht : (x:ℂ)^(-s) = (x:ℂ)^(-s-1)*(x:ℂ) := by
      simpa [Complex.cpow_one] using Complex.cpow_add (-s-1) 1 h0
    rw [ht, errorKernel, partialCount, Complex.ofReal_sub, Complex.ofReal_sum, neg_add, ← sub_eq_add_neg]
    ring
  rw [regular, integral_Ici_eq_integral_Ioi, LSeries_eq_mul_integral_of_nonneg f
    (by norm_num : (0:ℝ) ≤ 1) hs (sumO hC hθ h hf) hf, integral_congr_ae he,
    integral_add hI hi, integral_Ioi_cpow_of_lt hz (by norm_num)]
  have hz' : -s + 1 ≠ 0 := by
    intro hz'
    have := congrArg Complex.re hz'
    simp at this
    linarith
  rw [Complex.ofReal_one, Complex.one_cpow]
  field_simp
  ring

private theorem large_line {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) (h1 : f 1 = 1) :
    ∀ᶠ r : ℝ in atTop, ∀ s : ℂ, s.re = r → 1 ≤ ‖regular (partialCount f) s‖ := by
  have hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s := by
    intro s ss
    apply LSeriesSummable_of_sum_norm_bigO (r := 1) _ zero_le_one ss
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hf _)] using sumO hC hθ h hf
  filter_upwards [ls_bound h1 hf hs, eventually_gt_atTop 1] with r hr hr'
  intro s sr
  rw [reg_L hC hθ h hf _ (by linarith)]
  exact hr _ sr

private theorem fieldOpen (θ : ℝ) : IsOpen (field θ) :=
  isOpen_lt continuous_const Complex.continuous_re
private theorem fieldConv (θ : ℝ) : Convex ℝ (field θ) :=
  convex_halfSpace_gt (Complex.reCLM.isLinear) θ

private theorem onesMajor : major 0 1 (partialCount fun _ => 1) := by
  intro x hx
  have ha : (partialCount (fun _ => 1) x) = (⌊x⌋₊ : ℝ) := by simp [partialCount]
  rw [ha,Real.rpow_zero,one_mul]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x],
    by linarith [Nat.floor_le (show 0 ≤ x by linarith)]⟩

private theorem regDiff {θ : ℝ} (hθ : 0 < θ) :
    AnalyticOnNhd ℂ (regular (partialCount fun _ => 1)) (field θ) := by
  let A := partialCount (fun _ => 1)
  let g : ℝ → ℂ := (Ioi (1:ℝ)).indicator (fun x => ((A x - x : ℝ) : ℂ))
  have gm : Measurable g := by
    have hA : Measurable A := measurable_acc _
    unfold g
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  have gb (x : ℝ) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ Ioi (1:ℝ)
    · rw [show g x = _ from indicator_of_mem hx _, Complex.norm_real, Real.norm_eq_abs]
      simpa [A] using onesMajor x (le_of_lt hx)
    · simp [g,hx]
  have gi : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1:ℝ)).mono gm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using gb x)
  have eq : regular A = fun s => s + s*(s-1)*mellin g (-s) := by
    ext1 s
    rw [regular, integral_Ici_eq_integral_Ioi,mellin]
    have he : (fun x : ℝ => (x:ℂ)^(-s-1) • g x) =
        (Ioi (1:ℝ)).indicator (errorKernel A s) := by
      ext1 x
      by_cases h : x ∈ Ioi (1:ℝ) <;> simp [g,errorKernel,h,mul_comm]
    rw [he,setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  rw [show regular (partialCount fun _ => 1) = _ from eq]
  apply DifferentiableOn.analyticOnNhd _ (fieldOpen _)
  intro z hz
  change θ < z.re at hz
  have d : DifferentiableAt ℂ (mellin g) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=(-z).re-1)
      (gi.locallyIntegrableOn _) ?_ (by simp; linarith) ?_ (by linarith)
    · exact IsBigO.of_bound 1 (Eventually.of_forall fun x => by simpa using gb x)
    · apply IsBigO.of_bound 1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx
      have h : x ∉ Ioi (1:ℝ) := not_lt.mpr (le_of_lt (show x < 1 from hx))
      simp [g,h]
  have hi : DifferentiableAt ℂ (fun t : ℂ => t) z := differentiableAt_id
  exact (hi.add ((hi.mul (hi.sub_const 1)).mul (d.comp z hi.neg))).differentiableWithinAt

private theorem identify {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hZ : AnalyticOnNhd ℂ zreg (field θ)) :
    EqOn (regular (partialCount fun _ => 1)) zreg (field θ) := by
  apply (regDiff hθ).eqOn_of_preconnected_of_eventuallyEq hZ (fieldConv θ).isPreconnected
    (show (2:ℂ) ∈ field θ by change θ < (2:ℂ).re; norm_num; linarith)
  filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds
    (show (1:ℝ) < (2:ℂ).re by norm_num))] with s hs
  change 1 < s.re at hs
  rw [reg_L zero_lt_one zero_le_one onesMajor (fun _ => zero_le_one) s hs]
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  simpa [zreg,hne,show (fun _ : ℕ => (1:ℂ)) = (1 : ℕ → ℂ) from rfl] using
    congrArg (fun a => (s-1)*a) (LSeries_one_eq_riemannZeta hs)


private theorem precise {A : ℝ → ℝ} {C θ d : ℝ}
    (hC : 0 < C) (h : major θ C A) (hd : 0 < d) (hd1 : d ≤ 1)
    (s : ℂ) (hs : θ+d ≤ s.re) :
    ‖regular A s‖ ≤ (1+C)/d * (1+‖s‖)^2 := by
  have hlt : θ + (-(θ+d)-1) < -1 := by linarith
  have hB : IntegrableOn (fun x : ℝ => C*x^(θ + (-(θ+d)-1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hlt (by norm_num)).const_mul _
  have hle : ‖∫ x in Ioi (1:ℝ), errorKernel A s x‖ ≤ C/d := by
    refine (norm_integral_le_of_norm_le hB (err_bound hC h (by linarith : θ < θ+d) s hs)).trans ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt zero_lt_one,
      Real.one_rpow, show θ + (-(θ+d)-1)+1 = -d by ring]
    exact le_of_eq (by field_simp)
  rw [regular, integral_Ici_eq_integral_Ioi]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,add_div,add_mul]
  have h1 : ‖s-1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s 1
  have h2 : ‖s‖ * ‖s-1‖ ≤ (1+‖s‖)^2 := by
    rw [sq]; gcongr; linarith
  apply add_le_add
  · exact le_trans (show ‖s‖ ≤ (1+‖s‖)^2 by nlinarith [norm_nonneg s])
      (le_mul_of_one_le_left (sq_nonneg _) (by rwa [le_div_iff₀ hd,one_mul]))
  · rw [mul_comm (C/d)]
    exact mul_le_mul h2 hle (norm_nonneg _) (sq_nonneg _)

theorem get_inputs (P : ℕ → Bool) (θ C : ℝ) (hθ : 0 < θ) (ht : θ < 1/4)
    (hC : 0 < C) (hA : ∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ)
    (hF : ∀ s : ℂ, θ < s.re →
      MeasureTheory.IntegrableOn (remInt P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (reg P) s ∧ AnalyticAt ℂ zreg s ∧
      analyticOrderAt (reg P) s = analyticOrderAt zreg s) :
    ∃ (H : ℂ → ℂ) (b K : ℝ), 8 ≤ b ∧ 1 ≤ K ∧ inputs θ b K (reg P) zreg H ∧
      LSeriesSummable (fun n => (delta P n : ℂ)) 4 ∧ ∀ s : ℂ, s.re = 4 →
        -(deriv H s / H s) = LSeries (fun n => (delta P n : ℂ)) s := by
  have ht' : θ < 1 := by linarith
  obtain ⟨H,_,_,hh,_⟩ := growthBI P θ C ((θ+1/4)/2) hθ ht hC hA hF (by linarith) (by linarith)
  let f := fun n => (counts P n : ℝ)
  have hf : ∀ n, 0 ≤ f n := fun _ => Nat.cast_nonneg _
  have h1 : f 1 = 1 := by simp [f, counts]
  have h : major θ C (partialCount f) := hA
  have hZ : AnalyticOnNhd ℂ zreg (field θ) := fun s hs => (hF s hs).2.2.1
  have hi := identify hθ ht' hZ
  have hl : ∀ᶠ r : ℝ in atTop, 8 ≤ r ∧ ∀ s : ℂ, s.re = r →
      1 ≤ ‖reg P s‖ ∧ 1 ≤ ‖zreg s‖ := by
    filter_upwards [large_line hC ht'.le h hf h1,
      large_line zero_lt_one zero_le_one onesMajor (fun _ => zero_le_one) rfl,
      eventually_ge_atTop (8:ℝ)] with r ha hb hr
    refine ⟨hr, fun s hs => ?_⟩
    rw [← hi (show s ∈ field θ from (show θ < s.re by linarith))]
    exact ⟨ha s hs,hb s hs⟩
  obtain ⟨b,hb⟩ := eventually_atTop.1 hl
  refine ⟨H,b,2+C,(hb b le_rfl).1,by linarith,?_,seriesBI P θ C hθ ht hC hA H hh⟩
  refine ⟨fun s hs => (hb s.re hs).2 _ rfl,fun s hs =>
    ⟨(hF _ hs).2.1,(hF _ hs).2.2.1,hh _ hs⟩,?_⟩
  intro d hd hd1 s hs
  rw [← hi (show s ∈ field θ from (show θ < s.re by linarith))]
  have hzero : major θ 1 (partialCount fun _ => 1) := by
    intro x hx
    exact (onesMajor x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx hθ.le) zero_le_one)
  exact ⟨(precise hC h hd hd1 s hs).trans (by gcongr; linarith),
    (precise zero_lt_one hzero hd hd1 s hs).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hd.le) (sq_nonneg _))⟩

end Init

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI

theorem log_ge {X : ℝ} (hX : 4 ≤ X) : 1 ≤ Real.log X := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 4) hX
  linarith [Real.log_four_eq, Real.log_two_gt_d9]

theorem choose_box {F Z H : ℂ → ℂ} {θ b K : ℝ} (hθ : 0 < θ) (ht : θ < 1/4)
    (hb : 8 ≤ b) (hK : 1 ≤ K) (h : inputs θ b K F Z H) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      box (θ + 1 / Real.log X) (1 / Real.log X) (X^8) (C * Real.log X) (ld H) := by
  let J := K * (4+16*b^2)^2
  have hb0 : 0 < b := by linarith
  have hJ : 1 ≤ J := by
    unfold J
    exact one_le_mul_of_one_le_of_one_le hK
      (one_le_pow₀ (by nlinarith [sq_nonneg b]))
  have hj := Real.log_nonneg hJ
  refine ⟨1280*b*(Real.log J+24),by positivity,?_⟩
  intro X hX
  let d := 1 / Real.log X
  let T := X^8
  let M := J*T^3
  have h1 : 1 ≤ X := by linarith
  have hT : 1 ≤ T := one_le_pow₀ h1
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hT)
  have hl := log_ge hX
  have hl0 : 0 < Real.log X := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := by unfold d; rw [one_div]; exact inv_le_one_of_one_le₀ hl
  have hdt : 1/d ≤ T := by
    simp only [d,one_div,inv_inv]
    exact (Real.log_le_self (by linarith : 0 ≤ X)).trans (le_self_pow₀ h1 (by decide : 8 ≠ 0))
  have ha0 : 0 ≤ θ+d := by positivity
  have ha2 : θ+d ≤ 2 := by linarith
  have hmt : 1280*b*Real.log M ≤ 1280*b*(Real.log J+24)*Real.log X := by
    unfold M T
    rw [Real.log_mul (by linarith : J ≠ 0) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    rw [mul_assoc (1280*b) (Real.log J+24)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hs : box (θ+d) d T (1280*b*Real.log M) (ld H) := by
    refine strip hb hd hd1 ha0 ha2 hM
      (fun s hs => h.1 s (by linarith)) (fun s hs => h.2.1 s (by linarith)) ?_
    intro y hy z hz
    have hr := (rad_mem hb hd hd1).2
    have hm := (mob_at hb (θ+d) y (closedBall_subset_ball hr hz)).1
    have hu := mob_size hb hd hd1 ha0 ha2 hT hdt hy hz
    have hm' : K/d * (1+‖mob b (θ+d) y z‖)^2 ≤ M := by
      have hk : 0 < K := by linarith
      calc
        _ ≤ K * (1/d) * ((4+16*b^2)*T)^2 := by rw [mul_one_div]; gcongr
        _ ≤ K * T * ((4+16*b^2)*T)^2 := by gcongr
        _ = M := by unfold M J; ring
    obtain ⟨hf,hz⟩ := h.2.2 d hd hd1 _ hm.le
    exact ⟨hf.trans hm',hz.trans hm'⟩
  exact ⟨hs.1,fun x y hx hx4 hy => (hs.2.1 x y hx hx4 hy).trans
    (div_le_div_of_nonneg_right hmt (sq_nonneg _)), fun l r h1 h2 h3 =>
    (hs.2.2 l r h1 h2 h3).trans (div_le_div_of_nonneg_right hmt hd.le)⟩

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI

def intg (D : ℂ → ℂ) (x : ℝ) (s : ℂ) := D s * (x:ℂ)^s / s

variable {D : ℂ → ℂ} {a d T K x θ : ℝ}

theorem pos_re {s : ℂ} (h : 0 < s.re) : s ≠ 0 := by
  intro he; simp [he] at h

theorem diff_intg (hf : box a d T K D) (ha : 0 < a) (hx : 0 < x)
    (s : ℂ) (hs : a < s.re) : DifferentiableAt ℂ (intg D x) s := by
  have h0 := Complex.ofReal_ne_zero.mpr hx.ne'
  exact ((hf.1 s hs).mul (differentiableAt_id.const_cpow (Or.inl h0))).div
    differentiableAt_id (pos_re (ha.trans hs))

theorem vcont (hf : box a d T K D) (ha : 0 < a) (hx : 0 < x)
    {u : ℝ} (hu : a < u) : Continuous (fun t => intg D x (vert u t)) := by
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  exact (diff_intg hf ha hx _ (by simpa using hu : a < (vert u t).re)).continuousAt.comp
    (f := fun t => vert u t) (by unfold vert; fun_prop)

theorem block_bound (hf : box a d T K D) (hd : 0 < d)
    (hθ : 0 < θ) (ht : θ ≤ 1) (ha : θ ≤ a) (hx : 0 < x)
    {l r : ℝ} (hlr : l ≤ r) (hr : r ≤ l + 1) (hl : |l| ≤ T)
    {k : ℕ} (hk : ∀ t ∈ Icc l r, (k:ℝ) ≤ |t|) :
    ‖∫ t in l..r, intg D x (vert (a+d) t)‖ ≤
    (2*x^(a+d)/θ * (K/d)) * ((k:ℝ)+1)⁻¹ := by
  let p := 2*x^(a+d)/θ * ((k:ℝ)+1)⁻¹
  have hp : 0 ≤ p := by unfold p; positivity
  have ha0 : 0 < a := hθ.trans_le ha
  have hu : a < a+d := by linarith
  have hv := vcont hf ha0 hx hu
  have hc : Continuous (fun t => ‖D (vert (a+d) t)‖) := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr (fun t => ?_))
    exact (hf.1 _ (by simpa using hu : a < (vert (a+d) t).re)).continuousAt.comp
      (f := fun t => vert (a+d) t) (by unfold vert; fun_prop)
  refine (intervalIntegral.norm_integral_le_integral_norm hlr).trans ?_
  have hi : (∫ t in l..r, ‖intg D x (vert (a+d) t)‖) ≤
      ∫ t in l..r, p * ‖D (vert (a+d) t)‖ := by
    refine intervalIntegral.integral_mono_on hlr (hv.norm.intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _) ?_
    intro t h
    let s := vert (a+d) t
    have hs1 : θ ≤ ‖s‖ := by
      have hq := Complex.re_le_norm s
      rw [show s.re = a+d by simp [s]] at hq
      linarith
    have hs2 : (k:ℝ) ≤ ‖s‖ := (hk t h).trans (by simpa [s] using Complex.abs_im_le_norm s)
    have hs0 := hθ.trans_le hs1
    have hh : θ * ((k:ℝ)+1) ≤ 2*‖s‖ := by nlinarith
    rw [intg,norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,vert_re]
    change ‖D s‖ * x^(a+d) / ‖s‖ ≤ p * ‖D s‖
    rw [mul_comm p, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold p
    rw [← div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x^(a+d))]
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (hf.2.2 l r hlr hr hl) hp).trans
    (le_of_eq (by unfold p; ring)))

theorem vert_sum (hf : box a d T K D) (hd : 0 < d)
    (hθ : 0 < θ) (ht : θ ≤ 1) (ha : θ ≤ a) (hx : 0 < x)
    (n : ℕ) (hn : (n:ℝ) ≤ T) :
    ‖∫ t in -(n:ℝ)..(n:ℝ), intg D x (vert (a+d) t)‖ ≤
      2 * (2*x^(a+d)/θ * (K/d)) * (harmonic n : ℝ) := by
  let g := fun t => intg D x (vert (a+d) t)
  have hg : Continuous g := vcont hf (hθ.trans_le ha) hx (by linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have hn0 : 0 ≤ (n:ℝ) := by positivity
    have h1 := block_bound hf hd hθ ht ha hx
      (show -((n:ℝ)+1) ≤ -(n:ℝ) by linarith) (by linarith)
      (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hn)
      (k := n) (by intro t h; linarith [h.2,neg_le_abs t])
    have h2 := block_bound hf hd hθ ht ha hx
      (show (n:ℝ) ≤ n+1 by linarith) le_rfl
      (by rw [abs_of_nonneg hn0]; linarith)
      (k := n) (by intro t h; exact h.1.trans (le_abs_self _))
    have h3 := ih (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ (n:ℝ))
      (hg.intervalIntegrable _ _), ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ (-(n:ℝ))) (hg.intervalIntegrable _ _)]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 h3)) h2 |>.trans ?_)
    rw [harmonic_succ]
    push_cast
    exact le_of_eq (by ring)

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI AnalyticNumberTheory.DirichletSeries

theorem rect {D : ℂ → ℂ} {a d K x θ : ℝ} {n : ℕ} (hf : box a d n K D) (hd : 0 < d)
    (hθ : 0 < θ) (ht : θ ≤ 1) (ha : θ ≤ a) (hs : a+d ≤ 4) (hK : 0 < K)
    (hx : 1 ≤ x) (hn : x^4 ≤ (n:ℝ)) :
    ‖∫ t in -(n:ℝ)..(n:ℝ), intg D x (vert 4 t)‖ ≤
      8 * K/d^2 + 2 * (2*x^(a+d)/θ * (K/d)) * (1 + Real.log (n:ℝ)) := by
  let f := intg D x
  let J := fun t => ∫ u in (a+d)..4, f (vert u t)
  let V := fun u => ∫ t in -(n:ℝ)..(n:ℝ), f (vert u t)
  have ha0 := hθ.trans_le ha
  have hx0 : 0 < x := by linarith
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hrec : DifferentiableOn ℂ f
      (uIcc (vert (a+d) (-n)).re (vert 4 n).re ×ℂ uIcc (vert (a+d) (-n)).im (vert 4 n).im) := by
    intro s h
    rw [Complex.mem_reProdIm,vert_re,vert_re,uIcc_of_le hs] at h
    exact (diff_intg hf ha0 hx0 s (by linarith [h.1.1])).differentiableWithinAt
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (vert (a+d) (-n)) (vert 4 n) hrec
  simp only [vert_re,vert_im,smul_eq_mul] at he
  change J (-n) - J n + Complex.I * V 4 - Complex.I * V (a+d) = 0 at he
  have heq : Complex.I * (V 4 - V (a+d)) = J n - J (-n) := by linear_combination he
  have hside (t : ℝ) (ht' : |t| = (n:ℝ)) : ‖J t‖ ≤ K/d^2*4 := by
    have hb (u : ℝ) (hu : u ∈ uIoc (a+d) 4) : ‖f (vert u t)‖ ≤ K/d^2 := by
      rw [uIoc_of_le hs] at hu
      have h1 := hf.2.1 u t hu.1.le hu.2 ht'.le
      have h2 : ‖(x:ℂ)^(vert u t)‖ ≤ ‖vert u t‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0,vert_re]
        refine (Real.rpow_le_rpow_of_exponent_le hx hu.2).trans ?_
        have hi := Complex.abs_im_le_norm (vert u t)
        rw [vert_im,ht'] at hi
        simpa using hn.trans hi
      have h3 : 0 < ‖vert u t‖ := lt_of_lt_of_le
        (by simpa using (by linarith [hu.1] : 0 < u) : 0 < (vert u t).re) (Complex.re_le_norm _)
      unfold f intg
      rw [norm_div,norm_mul,div_le_iff₀ h3]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) (by positivity))
  have hv : ‖V 4 - V (a+d)‖ ≤ 8*K/d^2 := by
    rw [← one_mul ‖_‖,← Complex.norm_I,← norm_mul,heq]
    refine (norm_sub_le _ _).trans ?_
    have hnn := abs_of_pos hn0
    have h1 := hside n hnn
    have h2 := hside (-n) (by rw [abs_neg,hnn])
    rw [show 8*K/d^2 = K/d^2*4 + K/d^2*4 by ring]
    exact add_le_add h1 h2
  have hp := vert_sum hf hd hθ ht ha hx0 n le_rfl
  change ‖V 4‖ ≤ _
  exact (norm_le_norm_sub_add (V 4) (V (a+d))).trans (add_le_add hv (hp.trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity))))

theorem perron_box {D : ℂ → ℂ} {a d K x θ : ℝ} {n : ℕ} (hf : box a d n K D) (hd : 0 < d)
    (hθ : 0 < θ) (ht : θ ≤ 1) (ha : θ ≤ a) (hs : a+d ≤ 4) (hK : 0 < K)
    (hx : 1 ≤ x) (hn : x^4 ≤ (n:ℝ)) {c : ℕ → ℂ}
    (hD : ∀ s : ℂ, s.re = 4 → D s = LSeries c s) :
    ‖dirichletContourIntegral c x 4 n‖ ≤
      8 * K/d^2 + 2 * (2*x^(a+d)/θ * (K/d)) * (1 + Real.log (n:ℝ)) := by
  have h0 : 0 < Real.pi := Real.pi_pos
  have hle : ‖(1/(2*Real.pi):ℂ)‖ ≤ 1 := by
    rw [norm_div,norm_one,norm_mul,Complex.norm_two,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos h0,div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  unfold dirichletContourIntegral
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hle).trans ?_
  have he : (fun t => LSeries c (vert 4 t) * (x:ℂ)^(vert 4 t) / vert 4 t) =
      fun t => intg D x (vert 4 t) := by
    funext t
    rw [intg, hD _ (vert_re _ _)]
  have hb := rect hf hd hθ ht ha hs hK hx hn
  rw [← he] at hb
  exact hb

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open AnalyticNumberTheory.DirichletSeries

theorem perron_error (c : ℕ → ℂ) (hc : LSeriesSummable c 4) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ N : ℕ, 2 ≤ N →
      let X := 2*(N:ℝ)
      let x := (N:ℝ)+1/2
      ‖dirichletContourIntegral c x 4 (X^8) - ∑ k ∈ Finset.Icc 1 N, c k‖ ≤ E := by
  let S := ∑' k, ‖LSeries.term c 4 k‖
  have hs : 0 ≤ S := tsum_nonneg (fun _ => norm_nonneg _)
  have hpi := Real.pi_pos
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨(1/(Real.pi*Real.log 2))*S + (1024/Real.pi)*S, by positivity, ?_⟩
  intro N hN X x
  have hN' : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have h1 : 1 ≤ X := by unfold X; linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hxX : x ≤ X := by unfold x X; linarith
  have hX : 0 < X := by linarith
  have hsum : (∑ k ∈ Finset.Icc 1 (2*N+1), ‖c k‖) ≤ (2*X)^4 * S := by
    let J := Finset.Icc 1 (2*N+1)
    calc
      _ ≤ ∑ k ∈ J, (2*X)^4 * ‖LSeries.term c 4 k‖ := by
        refine Finset.sum_le_sum ?_
        intro k hk
        obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
        have hk0 : k ≠ 0 := by omega
        have hk3 : 0 < (k:ℝ) := by exact_mod_cast hk1
        have hk4 : (k:ℝ) ≤ 2*X := by
          have h : (k:ℝ) ≤ 2*(N:ℝ)+1 := by exact_mod_cast hk2
          unfold X; linarith
        rw [LSeries.norm_term_eq,ite_eq_right hk0,show (4:ℂ).re = 4 by norm_num,
          show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm ‖c k‖]
        gcongr
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hc.norm.sum_le_tsum J (fun _ _ => norm_nonneg _))
          (by positivity)
  have hp := perron_truncated_half_integer (N := N) (c := 4) (T := X^8)
    (by norm_num) (by positivity) (by simpa using hc : LSeriesSummable c ((4:ℝ):ℂ))
  dsimp only at hp
  norm_num at hp
  have h4 : x^4 ≤ X^8 :=
    (pow_le_pow_left₀ hx hxX 4).trans (pow_le_pow_right₀ h1 (by decide : 4 ≤ 8))
  have h5 : x*X^4 ≤ X^8 := by
    calc
      _ ≤ X*X^4 := by gcongr
      _ = X^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide : 5 ≤ 8)
  have hb : x^4/(Real.pi*X^8*Real.log 2) ≤ 1/(Real.pi*Real.log 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ Real.pi*Real.log 2 by positivity)]
  have hb' : 16*(4*x)/(Real.pi*X^8) * ((2*X)^4*S) ≤ 1024/Real.pi*S := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hpi]
    linarith [mul_le_mul_of_nonneg_right h5 hpi.le]
  refine hp.trans (add_le_add (mul_le_mul_of_nonneg_right hb hs) ?_)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 16*(4*x)/(Real.pi*X^8))).trans hb'

end
end BNSeven


namespace BNSeven
noncomputable section
open Filter Topology Set Metric MeasureTheory InnerProductSpace
open scoped Classical

open VariationBI AnalyticNumberTheory.DirichletSeries

theorem sharp (c : ℕ → ℂ) {F Z H : ℂ → ℂ} {θ b K : ℝ} (hθ : 0 < θ) (ht : θ < 1/4)
    (hb : 8 ≤ b) (hK : 1 ≤ K) (h : inputs θ b K F Z H)
    (hc : LSeriesSummable c 4) (hD : ∀ s : ℂ, s.re = 4 → ld H s = LSeries c s) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      ‖∑ n ∈ Finset.Icc 1 N, c n‖ ≤ B * (N:ℝ)^θ * (Real.log (2*(N:ℝ)))^3 := by
  obtain ⟨C,hC,hbox⟩ := choose_box hθ ht hb hK h
  obtain ⟨E,hE,herr⟩ := perron_error c hc
  refine ⟨(E + 8*C + 36 * Real.exp 2 / θ * C) * 2^θ,by positivity,?_⟩
  intro N hN
  let X := 2*(N:ℝ)
  let x := (N:ℝ)+1/2
  let n := (2*N)^8
  let L := Real.log X
  let d := 1/L
  have hN' : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hX : 4 ≤ X := by unfold X; linarith
  have hx : 1 ≤ x := by unfold x; linarith
  have h1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 1 ≤ L := log_ge hX
  have hL0 : 0 < L := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := by unfold d; rw [div_le_iff₀ hL0,one_mul]; exact hL
  have hn : (n:ℝ) = X^8 := by unfold n X; push_cast; rfl
  have hxn : x^4 ≤ (n:ℝ) := by
    rw [hn]
    have hxs : x ≤ X := by unfold x X; linarith
    exact (pow_le_pow_left₀ (by linarith) hxs 4).trans (pow_le_pow_right₀ h1 (by decide : 4 ≤ 8))
  have hpow : x^(θ+d+d) ≤ X^θ * Real.exp 2 := by
    refine (Real.rpow_le_rpow (by linarith : 0 ≤ x)
      (by unfold x X; linarith : x ≤ X) (show 0 ≤ θ+d+d by positivity)).trans ?_
    rw [add_assoc,Real.rpow_add hX0,Real.rpow_def_of_pos hX0 (d+d)]
    have hd' : Real.log X * (d+d) = 2 := by
      change L*(1/L+1/L) = 2
      field_simp
      ring
    rw [hd']
  have hlo : 1+Real.log (n:ℝ) ≤ 9*L := by
    rw [hn,Real.log_pow]
    push_cast
    change 1+8*L ≤ _
    linarith
  have hf : box (θ+d) d n (C*L) (ld H) := by rw [hn]; exact hbox X hX
  have hr := perron_box hf hd hθ (by linarith) (by linarith : θ ≤ θ+d)
    (by linarith) (by positivity) hx hxn hD
  have hX1 : 1 ≤ X^θ := Real.one_le_rpow h1 hθ.le
  have he : ‖dirichletContourIntegral c x 4 n - ∑ k ∈ Finset.Icc 1 N, c k‖ ≤ E := by
    rw [hn]; exact herr N hN
  have ha : 8*(C*L)/d^2 ≤ (8*C)*X^θ*L^3 := by
    rw [show 8*(C*L)/d^2 = (8*C)*L^3 by unfold d; field_simp]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hX1) (by positivity)
  have hv : 2*(2*x^(θ+d+d)/θ*(C*L/d))*(1+Real.log (n:ℝ)) ≤
      (36*Real.exp 2 / θ*C)*X^θ*L^3 := by
    have hn0 : 1 ≤ (n:ℝ) := by rw [hn]; exact one_le_pow₀ h1
    have hlog := Real.log_nonneg hn0
    calc
      _ ≤ 2*(2*(X^θ*Real.exp 2)/θ*(C*L/d))*(9*L) := by gcongr
      _ = _ := by unfold d; field_simp; ring
  have he' : E ≤ E*X^θ*L^3 := (le_mul_of_one_le_right hE hX1).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  refine (norm_le_norm_sub_add _ (dirichletContourIntegral c x 4 n)).trans ?_
  rw [norm_sub_rev]
  refine (add_le_add he hr).trans ((add_le_add he' (add_le_add ha hv)).trans ?_)
  have hex : X^θ = 2^θ * (N:ℝ)^θ := Real.mul_rpow (by norm_num) (by positivity)
  rw [hex]
  change _ ≤ _ * (N:ℝ)^θ * L^3
  exact le_of_eq (by ring)

theorem conclusion (P : ℕ → Bool) (θ C : ℝ) (hθ : 0 < θ) (ht : θ < 1/4)
    (hC : 0 < C) (hA : ∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ)
    (hF : ∀ s : ℂ, θ < s.re →
      MeasureTheory.IntegrableOn (remInt P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (reg P) s ∧ AnalyticAt ℂ zreg s ∧
      analyticOrderAt (reg P) s = analyticOrderAt zreg s) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, delta P n| ≤ B * (N:ℝ)^θ * (Real.log (2*(N:ℝ)))^3 := by
  obtain ⟨H,b,K,hb,hK,h,hc,hD⟩ := Init.get_inputs P θ C hθ ht hC hA hF
  obtain ⟨B,hB,hB'⟩ := sharp (fun n => (delta P n : ℂ)) hθ ht hb hK h hc hD
  refine ⟨B,hB,fun N hN => ?_⟩
  simpa only [← Complex.ofReal_sum, Complex.norm_real,Real.norm_eq_abs] using hB' N hN

end
end BNSeven


theorem Conjectures.TriangleLogSaving.Bn07 : (open scoped Classical in
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let L := fun (P : ℕ → Bool) (n : ℕ) =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let delta := fun P n => L P n - (ArithmeticFunction.vonMangoldt n : ℝ)
let regular := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s
let eqOrd := fun P (s : ℂ) => analyticOrderAt (F P) s = analyticOrderAt Z s
let same := fun P (θ : ℝ) => ∀ s : ℂ, θ < s.re → eqOrd P s
∀ (P : ℕ → Bool) (θ C : ℝ), θ < 1/4 → regular P θ C → same P θ →
  ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
    |∑ n ∈ Finset.Icc 1 N, delta P n| ≤ B * (N:ℝ)^θ * (Real.log (2*(N:ℝ)))^3) := by
  classical
  dsimp only
  intro P θ C ht hreg heq
  obtain ⟨hθ,hC,hA,hF⟩ := hreg
  refine BNSeven.conclusion P θ C hθ ht hC hA ?_
  intro s hs
  obtain ⟨h1,h2,h3⟩ := hF s hs
  exact ⟨h1,h2,h3,heq s hs⟩
