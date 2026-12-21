import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Defs
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Anal

noncomputable section
open Filter
open scoped Topology
namespace V16
open V17 RR17
namespace RR16

private def num (p : ℂ) := Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))
private def deno (p : ℂ) := Complex.cos (2*(Real.pi:ℂ)*p)

private lemma numDeriv (p : ℂ) :
    HasDerivAt num (-Complex.sin (2*(Real.pi:ℂ)*(p^2-p-1/16)) * (2*(Real.pi:ℂ)*(2*p-1))) p := by
  have h := ((((hasDerivAt_pow 2 p).sub (hasDerivAt_id p)).sub_const (1/16)).const_mul
    (2*(Real.pi:ℂ))).ccos
  convert h using 2
  · simp [num]
  · simp
  · simp

private lemma denDeriv (p : ℂ) :
    HasDerivAt deno (-Complex.sin (2*(Real.pi:ℂ)*p) * (2*(Real.pi:ℂ))) p := by
  have h := ((hasDerivAt_id p).const_mul (2*(Real.pi:ℂ))).ccos
  convert h using 2
  · simp [deno]
  · simp
  · simp

private lemma numAnalytic (p : ℂ) : AnalyticAt ℂ num p :=
  Differentiable.analyticAt (fun q => (numDeriv q).differentiableAt) p

private lemma denAnalytic (p : ℂ) : AnalyticAt ℂ deno p :=
  Differentiable.analyticAt (fun q => (denDeriv q).differentiableAt) p

private lemma denZeros {p : ℂ} (hp : ‖p‖ ≤ 7/10) (h : deno p = 0) :
    p = -1/4 ∨ p = 1/4 := by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : p = (((2*(k:ℝ)+1)/4 : ℝ) : ℂ) := by
    push_cast
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi)
    rw [hk]; ring
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hp)
  rw [he, Complex.ofReal_re] at hr
  have k1 : (-2:ℝ) < (k:ℝ) := by linarith
  have k2 : (k:ℝ) < 1 := by linarith
  have k1' : -2 < k := by exact_mod_cast k1
  have k2' : k < 1 := by exact_mod_cast k2
  have : k = -1 ∨ k = 0 := by omega
  rcases this with rfl | rfl
  · left; rw [he]; norm_num
  · right; rw [he]; norm_num

/-- Auxiliary extension. Only the value at the negative quarter changes. -/
def extension (p : ℂ) : ℂ := if p = -1/4 then 3/2 else coeff p

private lemma localRatio (a : ℂ) (ha : a ≠ 3/4) :
    ∀ᶠ p in 𝓝 a, p ≠ a → extension p = num p / deno p := by
  have avoid (b : ℂ) : ∀ᶠ p in 𝓝 a, p ≠ a → p ≠ b := by
    by_cases h : a = b
    · subst b; exact Eventually.of_forall (fun _ h => h)
    · filter_upwards [continuousAt_id.eventually_ne h] with p hp
      exact fun _ => hp
  filter_upwards [avoid (-1/4), avoid (1/4), continuousAt_id.eventually_ne ha] with p hn hp ht h
  change p ≠ 3/4 at ht
  rw [extension, ite_eq_right (hn h), coeff, ite_eq_right (not_or.mpr ⟨hp h, ht⟩)]
  rfl

-- Use divided differences at the two common zeros, as in SM23.
private lemma special {a : ℂ} (ha : a ≠ 3/4) (hn : num a = 0) (hd : deno a = 0)
    (hd' : deriv deno a ≠ 0) (hr : deriv num a / deriv deno a = extension a) :
    AnalyticAt ℂ extension a := by
  have h : AnalyticAt ℂ (fun p => dslope num a p / dslope deno a p) a := by
    apply AnalyticAt.div ((numAnalytic a).dslope a) ((denAnalytic a).dslope a)
    rw [dslope_same]; exact hd'
  apply h.congr
  filter_upwards [localRatio a ha] with p hp
  by_cases he : p = a
  · rw [he, dslope_same, dslope_same, hr]
  rw [hp he, dslope_of_ne _ he, dslope_of_ne _ he, slope_def_field, slope_def_field,
    hn, hd, sub_zero, sub_zero]
  exact div_div_div_cancel_right₀ (sub_ne_zero.2 he) _ _

theorem extensionAnalytic {p : ℂ} (hp : ‖p‖ ≤ 7/10) : AnalyticAt ℂ extension p := by
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hz : deno p = 0
  · rcases denZeros hp hz with rfl | rfl
    · have h1 : 2*(Real.pi:ℂ)*((-1/4:ℂ)^2-(-1/4)-1/16) = (Real.pi:ℂ)/2 := by ring
      have h2 : 2*(Real.pi:ℂ)*(-1/4:ℂ) = -((Real.pi:ℂ)/2) := by ring
      refine special (by norm_num) ?_ hz ?_ ?_
      · rw [num, h1, Complex.cos_pi_div_two]
      · rw [(denDeriv _).deriv, h2, Complex.sin_neg, Complex.sin_pi_div_two]
        simp
      · rw [(denDeriv _).deriv, (numDeriv _).deriv, h2, h1, Complex.sin_neg,
          Complex.sin_pi_div_two, extension, ite_eq_left rfl]
        field_simp
        <;> norm_num
    · have h1 : 2*(Real.pi:ℂ)*((1/4:ℂ)^2-1/4-1/16) = -((Real.pi:ℂ)/2) := by ring
      have h2 : 2*(Real.pi:ℂ)*(1/4:ℂ) = (Real.pi:ℂ)/2 := by ring
      refine special (by norm_num) ?_ hz ?_ ?_
      · rw [num, h1, Complex.cos_neg, Complex.cos_pi_div_two]
      · rw [(denDeriv _).deriv, h2, Complex.sin_pi_div_two]
        simp
      · rw [(denDeriv _).deriv, (numDeriv _).deriv, h2, h1, Complex.sin_neg,
          Complex.sin_pi_div_two, extension, ite_eq_right (by norm_num : (1/4:ℂ) ≠ -1/4),
          coeff, ite_eq_left (Or.inl rfl)]
        field_simp
        <;> norm_num
  have hn : p ≠ -1/4 := by
    rintro rfl
    apply hz
    rw [deno, show 2*(Real.pi:ℂ)*(-1/4:ℂ) = -((Real.pi:ℂ)/2) by ring,
      Complex.cos_neg, Complex.cos_pi_div_two]
  have hq : p ≠ 1/4 := by
    rintro rfl
    apply hz
    rw [deno, show 2*(Real.pi:ℂ)*(1/4:ℂ) = (Real.pi:ℂ)/2 by ring, Complex.cos_pi_div_two]
  have ht : p ≠ 3/4 := by
    rintro rfl
    norm_num [norm_div, Complex.norm_ofNat] at hp
  have h : AnalyticAt ℂ (fun q => num q / deno q) p := (numAnalytic p).div (denAnalytic p) hz
  apply h.congr
  filter_upwards [localRatio p ht] with q hq'
  by_cases he : q = p
  · rw [he, extension, ite_eq_right hn, coeff, ite_eq_right (not_or.mpr ⟨hq, ht⟩)]
    rfl
  exact (hq' he).symm

theorem coeffAnalytic {p : ℂ} (hp : ‖p‖ ≤ 7/10) (hn : p ≠ -1/4) :
    AnalyticAt ℂ coeff p := by
  apply (extensionAnalytic hp).congr
  filter_upwards [continuousAt_id.eventually_ne hn] with q hq
  exact ite_eq_right hq

theorem coeff_neg_quarter : coeff (-1/4) = 0 := by
  rw [coeff, ite_eq_right (by norm_num : ¬ ((-1/4 : ℂ) = 1/4 ∨ (-1/4 : ℂ) = 3/4)), ratio,
    show 2*(Real.pi:ℂ)*(-1/4:ℂ) = -((Real.pi:ℂ)/2) by ring,
    Complex.cos_neg, Complex.cos_pi_div_two, div_zero]

theorem coeffBound : ∃ C : ℝ, 0 < C ∧ ∀ p : ℂ, ‖p‖ ≤ 7/10 → ‖coeff p‖ ≤ C := by
  have hc : ContinuousOn extension (Metric.closedBall (0 : ℂ) (7/10)) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    exact (extensionAnalytic hp).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, fun p hp => ?_⟩
  by_cases he : p = -1/4
  · subst p
    rw [coeff_neg_quarter, norm_zero]
    positivity
  have hle := hC p (by rwa [Metric.mem_closedBall, dist_zero_right])
  rw [extension, ite_eq_right he] at hle
  linarith [le_abs_self C]

theorem coeff_limit_neg_quarter :
    Tendsto coeff (𝓝[≠] (-1/4 : ℂ)) (𝓝 (3/2 : ℂ)) := by
  have hp : ‖(-1/4 : ℂ)‖ ≤ 7/10 := by norm_num [norm_div, Complex.norm_ofNat]
  have h := (extensionAnalytic hp).continuousAt.continuousWithinAt
    (s := {(-1/4 : ℂ)}ᶜ)
  rw [ContinuousWithinAt, show extension (-1/4) = 3/2 by rw [extension, ite_eq_left rfl]] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact ite_eq_right (show q ≠ -1/4 from hq)

theorem coeff_not_continuous : ¬ ContinuousAt coeff (-1/4 : ℂ) := by
  intro h
  have he := tendsto_nhds_unique coeff_limit_neg_quarter
    (h.tendsto.mono_left nhdsWithin_le_nhds)
  rw [coeff_neg_quarter] at he
  norm_num at he

theorem coeff_not_analytic_disk :
    ¬ (∀ p : ℂ, ‖p‖ ≤ 7/10 → AnalyticAt ℂ coeff p) := by
  intro h
  exact coeff_not_continuous
    (h (-1/4) (by norm_num [norm_div, Complex.norm_ofNat])).continuousAt

private lemma scale_window (K : ℕ) (hK : 400 ≤ (K : ℝ)) (b : ℝ) (hb : interval K b)
    (z : ℂ) (hz : ‖z - (b : ℂ)‖ ≤ 1/4) :
    (K : ℝ)^2 - 26 ≤ (scale z).re ∧ ‖scale z - (K : ℂ)^2‖ ≤ 5*(K:ℝ)/4 := by
  have hpi := Real.pi_gt_three
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  rw [Complex.sub_re, Complex.ofReal_re] at hr
  obtain ⟨hlo, hhi⟩ := hb
  constructor
  · have he : scale z = z * (((2*Real.pi)⁻¹ : ℝ) : ℂ) := by
      unfold scale
      push_cast
      rw [div_eq_mul_inv]
    rw [he, Complex.re_mul_ofReal, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    unfold t at hlo
    linarith
  have hd : ‖(b : ℂ) - (t K : ℂ)‖ ≤ 7*(K : ℝ) + 150 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdist : ‖z - (t K : ℂ)‖ ≤ ‖z - (b : ℂ)‖ + ‖(b : ℂ) - (t K : ℂ)‖ := by
    simpa only [dist_eq_norm] using dist_triangle z (b : ℂ) (t K : ℂ)
  have he : scale z - (K : ℂ)^2 = (z - (t K : ℂ)) / (2 * (Real.pi : ℂ)) := by
    unfold scale t
    push_cast
    field_simp
  rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpi.le) (Nat.cast_nonneg (α := ℝ) K)]

theorem shift_window (K : ℕ) (hK : 400 ≤ (K : ℝ)) (b : ℝ) (hb : interval K b)
    (z : ℂ) (hz : ‖z - (b : ℂ)‖ ≤ 1/4) :
    1 ≤ (scale z).re ∧ -1/8 ≤ (RR17.shift K z).re ∧ ‖RR17.shift K z‖ ≤ 7/10 := by
  obtain ⟨hy, hdiff⟩ := scale_window K hK b hb z hz
  let s := scale z ^ (1/2 : ℂ)
  have hs : 0 ≤ s.re := by
    dsimp [s]
    rw [one_div, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hsq : s^2 = scale z := by
    dsimp [s]
    rw [one_div]
    exact Complex.cpow_ofNat_inv_pow _ 2
  have hsr : (K : ℝ) - 1/8 ≤ s.re := by
    have hys := congrArg Complex.re hsq
    rw [pow_two, Complex.mul_re] at hys
    by_contra! hlt
    have haux := mul_pos (sub_pos.mpr hlt) (show 0 < (K:ℝ) - 1/8 + s.re by linarith)
    nlinarith [sq_nonneg s.im]
  refine ⟨by nlinarith, ?_, ?_⟩
  · change -1/8 ≤ (s - (K : ℂ)).re
    rw [Complex.sub_re, Complex.natCast_re]
    linarith
  have hplus : 2*(K : ℝ) - 1/8 ≤ ‖s + (K : ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.natCast_re]
    linarith
  have hprod : ‖s - (K : ℂ)‖ * ‖s + (K : ℂ)‖ ≤ 5*(K : ℝ)/4 := by
    rw [← norm_mul, show (s - (K : ℂ)) * (s + (K : ℂ)) = s^2 - (K : ℂ)^2 by ring, hsq]
    exact hdiff
  change ‖s - (K : ℂ)‖ ≤ 7/10
  apply le_of_mul_le_mul_right _ (show 0 < ‖s + (K : ℂ)‖ by linarith)
  linarith

theorem analytic_window (K : ℕ) (hK : 400 ≤ (K : ℝ)) (b : ℝ) (hb : interval K b)
    (z : ℂ) (hz : ‖z - (b : ℂ)‖ ≤ 1/4) :
    AnalyticAt ℂ (rr K) z ∧ ‖rr K z‖ ≤ ‖coeff (RR17.shift K z)‖ ∧ ‖RR17.shift K z‖ ≤ 7/10 := by
  obtain ⟨hy, hlow, hp⟩ := shift_window K hK b hb z hz
  have hn : RR17.shift K z ≠ -1/4 := by
    intro he
    rw [he] at hlow
    norm_num at hlow
  have hslit : scale z ∈ Complex.slitPlane := Or.inl (by linarith)
  have ha : AnalyticAt ℂ scale z := analyticAt_id.div_const
  have h₁ : AnalyticAt ℂ (fun u => scale u ^ (-1/4 : ℂ)) z :=
    ha.cpow analyticAt_const hslit
  have h₂ : AnalyticAt ℂ (RR17.shift K) z :=
    (ha.cpow analyticAt_const hslit).sub analyticAt_const
  have h₃ : AnalyticAt ℂ (coeff ∘ RR17.shift K) z := (coeffAnalytic hp hn).comp h₂
  exact ⟨(analyticAt_const.mul h₁).mul h₃, RR17.bound K z hy, hp⟩

end RR16

theorem rr_interval_of_ge :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 400 ≤ K → ∀ b : ℝ, interval K b →
      ∀ z : ℂ, ‖z - (b : ℂ)‖ ≤ 1/4 →
        AnalyticAt ℂ (rr K) z ∧ ‖rr K z‖ ≤ C := by
  obtain ⟨C,hC,hbnd⟩ := RR16.coeffBound
  refine ⟨C,hC,fun K hK b hb z hz => ?_⟩
  obtain ⟨ha, hle, hp⟩ := RR16.analytic_window K (by exact_mod_cast hK) b hb z hz
  exact ⟨ha, hle.trans (hbnd _ hp)⟩

theorem rr_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop, ∀ b : ℝ, interval K b →
      ∀ z : ℂ, ‖z - (b : ℂ)‖ ≤ 1/4 →
        AnalyticAt ℂ (rr K) z ∧ ‖rr K z‖ ≤ C := by
  obtain ⟨C,hC,hbnd⟩ := rr_interval_of_ge
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 400] with K hK
  exact hbnd K hK

end V16
end
