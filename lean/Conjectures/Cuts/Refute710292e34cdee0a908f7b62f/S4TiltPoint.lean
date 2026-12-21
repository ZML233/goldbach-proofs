import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Tilt

section
noncomputable section
open V17 MeasureTheory Filter Finset
namespace SM4

private theorem tilt_norm_cast {q : ℝ} (hq : 0 ≤ q) : ‖(q : ℂ)‖ = q := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]

private theorem tilt_sub_ne {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hx
  exact lt_irrefl _ hx

private theorem tilt_den_ne {q : ℝ} {z : ℂ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hz : ‖z‖ = 1) : 1 + (q : ℂ) * z ≠ 0 := by
  rw [← sub_neg_eq_add]
  apply tilt_sub_ne
  rw [norm_neg, norm_mul, tilt_norm_cast hq, hz, mul_one]
  exact hq1

theorem norm_mob {q : ℝ} {z : ℂ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hz : ‖z‖ = 1) : ‖mob q z‖ = 1 := by
  have hs : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have he : ‖z + (q : ℂ)‖ = ‖1 + (q : ℂ) * z‖ := by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_add, Complex.normSq_add,
      Complex.normSq_mul, hs]
    simp [Complex.mul_re, mul_comm]
  rw [mob, norm_div, he, div_self (norm_ne_zero_iff.mpr (tilt_den_ne hq hq1 hz))]

private theorem tilt_mob_mul {q : ℝ} {z : ℂ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hz : ‖z‖ = 1) : mob q z * (1 + (q : ℂ) * z) = z + q := by
  exact div_mul_cancel₀ _ (tilt_den_ne hq hq1 hz)

theorem inv_one_sub_mul_mob {q : ℝ} {z : ℂ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hz : ‖z‖ = 1) :
    (1 - (q : ℂ) * mob q z)⁻¹ = (1 + (q : ℂ) * z) / (1 - (q : ℂ)^2) := by
  rw [← inv_div, inv_inj, eq_div_iff (tilt_den_ne hq hq1 hz)]
  rw [sub_mul, mul_assoc, tilt_mob_mul hq hq1 hz]
  ring

private theorem tilt_log_upper (u : ℂ) (hu : 1 + u ≠ 0) :
    Real.log ‖1 + u‖ ≤ u.re + ‖u‖^2 / 2 := by
  have hp := Real.log_le_sub_one_of_pos (pow_pos (norm_pos_iff.mpr hu) 2)
  rw [Real.log_pow, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq u] at hp
  norm_num at hp
  linarith

private theorem tilt_log_quot {q : ℝ} {B D : ℂ} (hq : 0 ≤ q) (hq1 : q ≤ 1/100)
    (hB : ‖B‖ ≤ 4*q^2) (hD : ‖1-D‖ ≤ 5*q) :
    Real.log ‖1 + B/D‖ ≤ B.re + 10000*q^3 := by
  have hn := norm_sub_norm_le (1 : ℂ) D
  rw [norm_one] at hn
  have hd : 1/2 ≤ ‖D‖ := by linarith
  have hd0 : D ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu : ‖B/D‖ ≤ 8*q^2 := by
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖D‖)]
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg q)]
  have hu0 : 1 + B/D ≠ 0 := by
    rw [← sub_neg_eq_add]
    apply tilt_sub_ne
    rw [norm_neg]
    nlinarith [mul_le_mul_of_nonneg_left hq1 hq]
  have herr : ‖B/D - B‖ ≤ 40*q^3 := by
    have he : B/D - B = B/D * (1-D) := by rw [mul_sub, mul_one, div_mul_cancel₀ _ hd0]
    rw [he, norm_mul]
    calc
      _ ≤ (8*q^2) * (5*q) := mul_le_mul hu hD (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hre := (Complex.re_le_norm _).trans herr
  rw [Complex.sub_re] at hre
  have hsq : ‖B/D‖^2 ≤ 64*q^3 := by
    calc
      _ ≤ (8*q^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hu _
      _ = 64*q^3*q := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)
  linarith [tilt_log_upper _ hu0, pow_nonneg hq 3]

private theorem tilt_ratio_eq {Q z m w : ℂ} (hc : 1 + Q*z ≠ 0)
    (hm : m*(1 + Q*z) = z + Q) (hd : (1 - Q*m*w)*(1 - Q*z) ≠ 0) :
    (1 - Q*m)*(1 - Q*z*w) / ((1 - Q*m*w)*(1 - Q*z)) =
      1 + Q^2*((1-z^2)*(w-1)) / (1 - ((Q*z)^2 + Q*(z+Q)*w*(1-Q*z))) := by
  have hd' : (1 - Q*m*w)*(1 - Q*z)*(1 + Q*z) =
      1 - ((Q*z)^2 + Q*(z+Q)*w*(1-Q*z)) := by
    rw [← hm]
    ring
  have hn : (1 - Q*m)*(1 - Q*z*w)*(1 + Q*z) =
      (1 - Q*m*w)*(1 - Q*z)*(1 + Q*z) + Q^2*((1-z^2)*(w-1)) := by
    calc
      _ = (1 + Q*z - Q*(m*(1 + Q*z)))*(1 - Q*z*w) := by ring
      _ = (1 + Q*z - Q*(m*(1 + Q*z))*w)*(1 - Q*z) +
          Q^2*((1-z^2)*(w-1)) := by rw [hm]; ring
      _ = _ := by ring
  rw [← mul_div_mul_right _ _ hc, hn, add_div, div_self (mul_ne_zero hd hc), hd']

private theorem tilt_logs {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    (-Real.log ‖c‖ - (-Real.log ‖a‖)) - (-Real.log ‖b‖ - (-Real.log ‖d‖)) =
      Real.log ‖a*b/(c*d)‖ := by
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (mul_ne_zero ha hb))
    (norm_ne_zero_iff.mpr (mul_ne_zero hc hd)), norm_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb),
    Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hd)]
  ring

private theorem tilt_D_bound {q : ℝ} {z w : ℂ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖1 - (1 - (((q : ℂ)*z)^2 + (q : ℂ)*(z+q)*w*(1-(q : ℂ)*z)))‖ ≤ 5*q := by
  have ha : ‖z + (q : ℂ)‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [hz, tilt_norm_cast hq]
    linarith
  have hb : ‖1 - (q : ℂ)*z‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_mul, tilt_norm_cast hq, hz]
    linarith
  rw [sub_sub_cancel]
  apply (norm_add_le _ _).trans
  simp only [norm_pow, norm_mul, hz, hw, tilt_norm_cast hq, mul_one]
  calc
    _ ≤ q^2 + q*2*2 := by gcongr
    _ ≤ _ := by nlinarith

private theorem tilt_B_bound {q : ℝ} {z w : ℂ} (hq : 0 ≤ q)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖(q : ℂ)^2*((1-z^2)*(w-1))‖ ≤ 4*q^2 := by
  rw [norm_mul, norm_pow, tilt_norm_cast hq, norm_mul]
  calc
    _ ≤ q^2 * ((‖(1 : ℂ)‖ + ‖z^2‖) * (‖w‖ + ‖(1 : ℂ)‖)) := by
      gcongr <;> exact norm_sub_le _ _
    _ = _ := by rw [norm_pow, hz, hw, norm_one]; ring

theorem tiltFactor_le {q : ℝ} {z w : ℂ} (hq : 0 ≤ q) (hq1 : q ≤ 1/100)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (-Real.log ‖1 - (q : ℂ)*mob q z*w‖ - (-Real.log ‖1 - (q : ℂ)*mob q z‖)) -
    (-Real.log ‖1 - (q : ℂ)*z*w‖ - (-Real.log ‖1 - (q : ℂ)*z‖)) ≤
      q^2*((w.re-1) - (z^2*(w-1)).re) + 10000*q^3 := by
  have hlt : q < 1 := by linarith
  have hm := norm_mob hq hlt hz
  have ha : 1 - (q : ℂ)*mob q z ≠ 0 := by
    apply tilt_sub_ne
    rw [norm_mul, tilt_norm_cast hq, hm, mul_one]
    exact hlt
  have hb : 1 - (q : ℂ)*z*w ≠ 0 := by
    apply tilt_sub_ne
    rw [norm_mul, norm_mul, tilt_norm_cast hq, hz, hw, mul_one, mul_one]
    exact hlt
  have hc : 1 - (q : ℂ)*mob q z*w ≠ 0 := by
    apply tilt_sub_ne
    rw [norm_mul, norm_mul, tilt_norm_cast hq, hm, hw, mul_one, mul_one]
    exact hlt
  have hd : 1 - (q : ℂ)*z ≠ 0 := by
    apply tilt_sub_ne
    rw [norm_mul, tilt_norm_cast hq, hz, mul_one]
    exact hlt
  rw [tilt_logs ha hb hc hd, tilt_ratio_eq (tilt_den_ne hq hlt hz)
    (tilt_mob_mul hq hlt hz) (mul_ne_zero hc hd)]
  refine (tilt_log_quot hq hq1 (tilt_B_bound hq hz hw) (tilt_D_bound hq hlt hz hw)).trans ?_
  rw [← Complex.ofReal_pow, sub_mul (1 : ℂ), one_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.one_re, le_refl]

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

private lemma tilt_det_logA {l : ℕ} (hl : 0 < (l:ℝ)) :
    Real.log (A l) ≤ 4 * (l:ℝ) := by
  have hhalf := Real.log_le_sub_one_of_pos (show 0 < (l:ℝ) / 2 by positivity)
  rw [Real.log_div hl.ne' (by norm_num)] at hhalf
  rw [A, Real.log_pow]
  norm_num
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

private lemma tilt_det_point {u m r c b a : ℝ} {t t₀ p d s : ℂ}
    (hu : 1 ≤ u) (hm : 0 < m) (ha : 0 < a) (hal : Real.log a ≤ 4*u)
    (ht : t ≠ 0) (ht₀ : t₀ ≠ 0) (hp : p ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0)
    (hr : r ≤ -10*u) (h₀ : ‖t₀‖ = m * Real.exp r)
    (htail : |Real.log ‖p / d‖ - b| ≤ u)
    (hratio : Real.log ‖t / t₀‖ - b ≤ c + 2)
    (hc : c ≤ Real.log (a / ‖s‖) + u) :
    ‖t‖ ≤ (m * Real.exp (-2*u)) * ‖p / (s*d)‖ := by
  have hlow := (abs_le.mp htail).1
  have hpt := norm_pos_iff.mpr ht
  have hpp := norm_pos_iff.mpr hp
  have hpd := norm_pos_iff.mpr hd
  have hps := norm_pos_iff.mpr hs
  have hpe := Real.exp_pos (-2*u)
  rw [norm_div, Real.log_div hpp.ne' hpd.ne'] at hlow
  rw [norm_div, Real.log_div hpt.ne' (norm_pos_iff.mpr ht₀).ne',
      h₀, Real.log_mul hm.ne' (Real.exp_pos r).ne', Real.log_exp] at hratio
  rw [Real.log_div ha.ne' hps.ne'] at hc
  rw [norm_div, norm_mul]
  apply (Real.log_le_log_iff hpt
    (mul_pos (mul_pos hm hpe) (div_pos hpp (mul_pos hps hpd)))).mp
  rw [Real.log_mul (mul_pos hm hpe).ne' (div_pos hpp (mul_pos hps hpd)).ne',
      Real.log_mul hm.ne' hpe.ne', Real.log_exp,
      Real.log_div hpp.ne' (mul_pos hps hpd).ne', Real.log_mul hps.ne' hpd.ne']
  linarith only [hu, hal, hr, hlow, hratio, hc]

private lemma tilt_det_scale {u m n : ℝ} (hu : 0 ≤ u) (hm : 0 < m)
    (hmn : m ≤ Real.exp u * n) :
    (m * Real.exp (-2*u))^2 * Real.exp u ≤ Real.exp (-u) * n * m := by
  calc
    _ = m * (Real.exp (-3*u) * m) := by
      rw [show -3*u = (-2*u + -2*u) + u by ring, Real.exp_add, Real.exp_add]
      ring
    _ ≤ (Real.exp u * n) * (Real.exp (-3*u) * m) :=
      mul_le_mul_of_nonneg_right hmn (by positivity)
    _ = Real.exp (-2*u) * n * m := by
      rw [show -2*u = u + -3*u by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      have hn : 0 < n := pos_of_mul_pos_right (hm.trans_le hmn) (Real.exp_pos u).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith)) hn.le) hm.le

theorem tilt_bessel_eventually :
    ∀ᶠ l : ℕ in atTop, ∀ (K : ℕ) (x : X K),
      Real.exp (-(l:ℝ)) * (N l:ℝ) * centerMass K l ≤
        ∑ k ∈ modes l, ‖Rtilt K l x k‖^2 →
      (∀ k ∈ modes l, |tailLog K l x k| ≤ (l:ℝ)) →
      rootSum K l x ≤ -10 * (l:ℝ) →
      ‖Rtilt K l x 0‖ = centerMass K l * Real.exp (rootSum K l x) →
      (∀ k ∈ modes l, Real.log ‖Rtilt K l x k / Rtilt K l x 0‖ -
          Real.log ‖Rband K l x k / Rband K l x 0‖ ≤ cosCost K l k + 2) →
      centerMass K l ≤ Real.exp (l:ℝ) * (N l:ℝ) →
      (∀ k ∈ modes l, cosCost K l k ≤ Real.log (A l / ‖zetaPt l k‖) + (l:ℝ)) →
      (∀ k ∈ modes l, Rtilt K l x k ≠ 0) →
      (∀ k ∈ modes l, Rband K l x k ≠ 0) →
      (∀ k ∈ modes l, prodL K x (zetaPt l k) ≠ 0) →
      D K x ≠ 0 →
      Real.exp (l:ℝ) ≤ besselValue K l x := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with l hl
  intro K x hsum htail hr h₀ hratio hmn hc ht _hb hp hd
  have hu : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hlp : 0 < (l:ℝ) := by linarith
  have ha : 0 < A l := pow_pos hlp 8
  have hz : (0:ℤ) ∈ modes l := by simp [modes]
  have hm : 0 < centerMass K l := by
    have hpos := norm_pos_iff.mpr (ht 0 hz)
    rw [h₀] at hpos
    exact pos_of_mul_pos_left hpos (Real.exp_pos _).le
  have hpoint (k : ℤ) (hk : k ∈ modes l) :
      ‖Rtilt K l x k‖ ≤ (centerMass K l * Real.exp (-2*(l:ℝ))) *
        ‖prodL K x (zetaPt l k) / (zetaPt l k * D K x)‖ := by
    have hs : zetaPt l k ≠ 0 := by
      intro he
      have hre := congrArg Complex.re he
      simp [zetaPt] at hre
      exact ha.ne' hre
    exact tilt_det_point hu hm ha (tilt_det_logA hlp) (ht k hk) (ht 0 hz) (hp k hk)
      hd hs hr h₀ (htail k hk) (hratio k hk) (hc k hk)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos
    (mul_pos hm (Real.exp_pos (-2*(l:ℝ)))))
  refine (tilt_det_scale hlp.le hm hmn).trans (hsum.trans ?_)
  unfold besselValue
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hpoint k hk) 2

theorem tilt_bessel_of_good_events :
    ∀ᶠ l : ℕ in atTop, ∀ (K : ℕ) (x : X K),
      Real.exp (-(l:ℝ)) * (N l:ℝ) * centerMass K l ≤
        ∑ k ∈ modes l, ‖Rtilt K l x k‖^2 →
      (∀ k ∈ modes l, |tailLog K l x k| ≤ (l:ℝ)) →
      (∀ k ∈ modes l, |noise K l x k| ≤ 1) →
      (∑ p ∈ band K l, (q K l p)^3) ≤ (1:ℝ)/10000 →
      rootSum K l x ≤ -10 * (l:ℝ) →
      ‖Rtilt K l x 0‖ = centerMass K l * Real.exp (rootSum K l x) →
      (∀ k ∈ modes l, Real.log ‖Rtilt K l x k / Rtilt K l x 0‖ -
          Real.log ‖Rband K l x k / Rband K l x 0‖ ≤ cosCost K l k + 2) →
      centerMass K l ≤ Real.exp (l:ℝ) * (N l:ℝ) →
      (∀ k ∈ modes l, cosCost K l k ≤ Real.log (A l / ‖zetaPt l k‖) + (l:ℝ)) →
      (∀ k ∈ modes l, Rtilt K l x k ≠ 0) →
      (∀ k ∈ modes l, Rband K l x k ≠ 0) →
      (∀ k ∈ modes l, prodL K x (zetaPt l k) ≠ 0) →
      D K x ≠ 0 →
      Real.exp (l:ℝ) ≤ besselValue K l x := by
  filter_upwards [tilt_bessel_eventually] with l hl
  intro K x hsum htail _hnoise _hcube
  exact hl K x hsum htail

end SM4
end
end
