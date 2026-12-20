import Conjectures.BrownianBuriedPoints.Landing.StolzConeCore
import Conjectures.BrownianBuriedPoints.Landing.HarmonicLaw
import Mathlib.Analysis.Real.Pi.Bounds
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingStolzCone

open Complex Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open Conjectures.BrownianBuriedPoints.LandingMakarovMGF
open Conjectures.BrownianBuriedPoints.LandingHarmonicLaw
open scoped Real

noncomputable section

/-- Explicit harmonic minorant on `stolzCone j₂ j₁ ε`:
`u_low(z) = sinh(β * log(2^{-j₂} / ‖z‖)) * cos(β * arg(-I * z)) / sinh(β * (j₁ - j₂) * log 2)`,
real part of a holomorphic function on all of `uhp`! -/
def stolzLowerHarm (j₂ j₁ : ℕ) (ε : ℝ) (z : ℂ) : ℝ :=
  let β : ℝ := Real.pi / (Real.pi - 2 * ε)
  let W : ℂ := (β : ℂ) * ((Real.log ((2 : ℝ)⁻¹ ^ j₂) : ℂ) - Complex.log (-Complex.I * z))
  ((Complex.exp W - Complex.exp (-W)) /
    (2 * (Real.sinh (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) : ℂ))).re

lemma stolzLowerHarm_eq (j₂ j₁ : ℕ) (ε : ℝ) {z : ℂ} (_hz : z ∈ uhp) :
    let β : ℝ := Real.pi / (Real.pi - 2 * ε)
    stolzLowerHarm j₂ j₁ ε z =
      Real.sinh (β * (Real.log ((2 : ℝ)⁻¹ ^ j₂) - Real.log ‖z‖)) *
        Real.cos (β * Complex.arg (-Complex.I * z)) /
        Real.sinh (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) := by
  intro β
  unfold stolzLowerHarm
  set W : ℂ := (β : ℂ) * ((Real.log ((2 : ℝ)⁻¹ ^ j₂) : ℂ) - Complex.log (-Complex.I * z))
  set D : ℝ := Real.sinh (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2)
  have hre_div : ((Complex.exp W - Complex.exp (-W)) / (2 * (D : ℂ))).re =
      (Complex.exp W - Complex.exp (-W)).re / (2 * D) := by
    have heq : (2 : ℂ) * (D : ℂ) = ((2 * D : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.div_ofReal_re]
  rw [hre_div, Complex.sub_re, Complex.exp_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
    Real.cos_neg]
  have hWre : W.re = β * (Real.log ((2 : ℝ)⁻¹ ^ j₂) - Real.log ‖z‖) := by
    dsimp [W]
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.log_re]
    have hn : ‖-Complex.I * z‖ = ‖z‖ := by simp
    rw [hn]
  have hWim : W.im = -(β * Complex.arg (-Complex.I * z)) := by
    dsimp [W]
    rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, Complex.log_im, zero_sub, mul_neg]
  rw [hWre, hWim, Real.cos_neg, ← sub_mul, Real.sinh_eq]
  ring

lemma isHarmonicOn_stolzLowerHarm (j₂ j₁ : ℕ) (ε : ℝ) :
    IsHarmonicOn (stolzLowerHarm j₂ j₁ ε) uhp := by
  refine isHarmonicOn_re_of_holo isOpen_uhp ?_
  intro z hz
  have hd_log : DifferentiableAt ℂ (fun w : ℂ => Complex.log (-Complex.I * w)) z :=
    (Complex.differentiableAt_log (neg_I_mul_mem_slitPlane hz)).comp z
      (differentiableAt_id.const_mul (-Complex.I))
  have hd_W : DifferentiableAt ℂ
      (fun w : ℂ => ((Real.pi / (Real.pi - 2 * ε) : ℝ) : ℂ) *
        ((Real.log ((2 : ℝ)⁻¹ ^ j₂) : ℂ) - Complex.log (-Complex.I * w))) z :=
    ((differentiableAt_const _).sub hd_log).const_mul _
  exact ((hd_W.cexp.sub hd_W.neg.cexp).div_const _).differentiableWithinAt

lemma stolzLowerHarm_at_axis {j₂ j₁ : ℕ} (h12 : j₂ + 1 < j₁) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Real.exp (-(Real.pi / (Real.pi - 2 * ε)) * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) ≤
      stolzLowerHarm j₂ j₁ ε (Complex.I * (((2 : ℝ)⁻¹ ^ (j₂ + 1) : ℝ) : ℂ)) := by
  set β : ℝ := Real.pi / (Real.pi - 2 * ε)
  have hβ_ge1 : 1 ≤ β := (one_le_div (by linarith [Real.pi_gt_three])).mpr (by linarith)
  set z₀ : ℂ := Complex.I * (((2 : ℝ)⁻¹ ^ (j₂ + 1) : ℝ) : ℂ)
  have hz₀_uhp : z₀ ∈ uhp := by
    change 0 < z₀.im
    dsimp only [z₀]
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [stolzLowerHarm_eq j₂ j₁ ε hz₀_uhp]
  have harg0 : Complex.arg (-Complex.I * z₀) = 0 := by
    have heq : -Complex.I * z₀ = (((2 : ℝ)⁻¹ ^ (j₂ + 1) : ℝ) : ℂ) := by
      dsimp [z₀]; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [heq]; exact Complex.arg_ofReal_of_nonneg (by positivity)
  have hnorm0 : ‖z₀‖ = (2 : ℝ)⁻¹ ^ (j₂ + 1) := by
    dsimp [z₀]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hdiff_log : Real.log ((2 : ℝ)⁻¹ ^ j₂) - Real.log ‖z₀‖ = Real.log 2 := by
    rw [hnorm0, ← Real.log_div (by positivity) (by positivity)]
    have hq : (2 : ℝ)⁻¹ ^ j₂ / (2 : ℝ)⁻¹ ^ (j₂ + 1) = 2 := by
      rw [pow_succ]; field_simp [(show (2 : ℝ)⁻¹ ^ j₂ ≠ 0 by positivity)]
    rw [hq]
  rw [harg0, mul_zero, Real.cos_zero, mul_one, hdiff_log]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_pos : 0 < Real.sinh (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) := by
    have hx : 0 < β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2 :=
      mul_pos (mul_pos (by linarith) (by exact_mod_cast (by omega : 0 < j₁ - j₂))) hlog2_pos
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -(β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) < β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2 by linarith)]
  have hnum_ge : 3 / 4 ≤ Real.sinh (β * Real.log 2) := by
    have hmono : Real.sinh (Real.log 2) ≤ Real.sinh (β * Real.log 2) := by
      have hle : Real.log 2 ≤ β * Real.log 2 := by nlinarith
      rw [Real.sinh_eq, Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr hle, Real.exp_le_exp.mpr (neg_le_neg hle)]
    have hval : Real.sinh (Real.log 2) = 3 / 4 := by
      rw [Real.sinh_eq, Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    linarith
  have hden_le : Real.sinh (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) ≤
      Real.exp (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2))]
  calc Real.exp (-β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2)
      = 1 / Real.exp (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) := by
        rw [one_div, ← Real.exp_neg]; congr 1; ring
    _ ≤ (3 / 2) / Real.exp (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) :=
        div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos _).le
    _ = (3 / 4) / (Real.exp (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) / 2) := by ring
    _ ≤ Real.sinh (β * Real.log 2) / Real.sinh (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) :=
        (div_le_div_of_nonneg_right hnum_ge (by positivity)).trans
          (div_le_div_of_nonneg_left (by linarith) hD_pos hden_le)

/-- **Wide-cone crossing lower bound via Maximum Principle:**
If `h : ℂ → ℝ` is `C²` harmonic on `stolzCone j₂ j₁ ε`, nonnegative on `stolzCone j₂ j₁ ε`,
and `liminf_{z → q} h z ≥ 1` at every inner-arc point `q ∈ frontier (stolzCone j₂ j₁ ε)` with
`‖q‖ = 2^{-j₁}`, then `stolzLowerHarm j₂ j₁ ε z ≤ h z` for all `z ∈ stolzCone j₂ j₁ ε`. -/
theorem stolz_lower_harm_le {j₂ j₁ : ℕ} (h12 : j₂ < j₁) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {h : ℂ → ℝ} (hh : IsHarmonicOn h (stolzCone j₂ j₁ ε))
    (hh_nn : ∀ z ∈ stolzCone j₂ j₁ ε, 0 ≤ h z)
    (hh_inner : ∀ q ∈ frontier (stolzCone j₂ j₁ ε), ‖q‖ = (2 : ℝ)⁻¹ ^ j₁ →
      ∀ δ : ℝ, 0 < δ → ∃ r > 0, ∀ z ∈ stolzCone j₂ j₁ ε, dist z q < r → 1 - δ ≤ h z) :
    ∀ z ∈ stolzCone j₂ j₁ ε, stolzLowerHarm j₂ j₁ ε z ≤ h z := by
  have hε_pi : ε < Real.pi / 2 := by linarith [Real.pi_gt_three]
  set β : ℝ := Real.pi / (Real.pi - 2 * ε)
  have hβ_pos : 0 < β := div_pos Real.pi_pos (by linarith [Real.pi_gt_three])
  have hD_pos : 0 < Real.sinh (β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) := by
    have hx : 0 < β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2 :=
      mul_pos (mul_pos hβ_pos (by exact_mod_cast (Nat.sub_pos_of_lt h12))) (Real.log_pos (by norm_num))
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -(β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) < β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2 by linarith)]
  have hsub_uhp : stolzCone j₂ j₁ ε ⊆ uhp := subset_closure.trans (closure_stolzCone_subset_uhp j₂ j₁ hε0 hε_pi)
  have hdiff_harm : IsHarmonicOn (fun z => stolzLowerHarm j₂ j₁ ε z - h z) (stolzCone j₂ j₁ ε) :=
    isHarmonicOn_sub (isHarmonicOn_mono (isHarmonicOn_stolzLowerHarm j₂ j₁ ε) (isOpen_stolzCone j₂ j₁ ε) hsub_uhp) hh
  have hle0 := max_principle_harmonic_limsup (isOpen_stolzCone j₂ j₁ ε) (isBounded_stolzCone j₂ j₁ ε)
    hdiff_harm (M := 0) ?_
  · intro z hz; linarith [hle0 z hz]
  · intro q hq δ hδ
    have hq_cl := closure_stolzCone_subset j₂ j₁ ε hq.1
    have hq_uhp : q ∈ uhp := closure_stolzCone_subset_uhp j₂ j₁ hε0 hε_pi hq.1
    have hu_cont : ContinuousAt (stolzLowerHarm j₂ j₁ ε) q :=
      (isHarmonicOn_continuousOn (isHarmonicOn_stolzLowerHarm j₂ j₁ ε)).continuousAt (isOpen_uhp.mem_nhds hq_uhp)
    -- Every `q ∈ frontier (stolzCone j₂ j₁ ε)` lies on one of: `‖q‖ = 2^{-j₁}`, `‖q‖ = 2^{-j₂}`, or `sin ε * ‖q‖ = q.im`!
    by_cases hq_in : ‖q‖ = (2 : ℝ)⁻¹ ^ j₁
    · -- Inner arc: `u_low q ≤ 1` and `h z ≥ 1 - δ/2` near `q`!
      have huq_le1 : stolzLowerHarm j₂ j₁ ε q ≤ 1 := by
        rw [stolzLowerHarm_eq j₂ j₁ ε hq_uhp, hq_in]
        have hlog_eq : Real.log ((2 : ℝ)⁻¹ ^ j₂) - Real.log ((2 : ℝ)⁻¹ ^ j₁) = ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2 := by
          rw [Real.log_pow, Real.log_pow, Real.log_inv, Nat.cast_sub h12.le]; ring
        rw [hlog_eq, show β * (((j₁ - j₂ : ℕ) : ℝ) * Real.log 2) = β * ((j₁ - j₂ : ℕ) : ℝ) * Real.log 2 by ring,
          mul_div_cancel_left₀ _ hD_pos.ne']
        exact Real.cos_le_one _
      obtain ⟨r₁, hr₁, h1⟩ := Metric.continuousAt_iff.mp hu_cont (δ / 2) (half_pos hδ)
      obtain ⟨r₂, hr₂, h2⟩ := hh_inner q hq hq_in (δ / 2) (half_pos hδ)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz hdz => ?_⟩
      have ha : stolzLowerHarm j₂ j₁ ε z ≤ stolzLowerHarm j₂ j₁ ε q + δ / 2 := by
        have := h1 (hdz.trans_le (min_le_left _ _)); rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
      have hb : 1 - δ / 2 ≤ h z := h2 z hz (hdz.trans_le (min_le_right _ _))
      linarith
    · -- Outer arc (`‖q‖ = 2^{-j₂}`) or side rays (`sin ε * ‖q‖ = q.im`): `u_low q = 0` and `h z ≥ 0`!
      have huq_eq0 : stolzLowerHarm j₂ j₁ ε q = 0 := by
        have hor : ‖q‖ = (2 : ℝ)⁻¹ ^ j₂ ∨ Real.sin ε * ‖q‖ = q.im := by
          by_contra hneither; push Not at hneither
          exact hq.2 ((isOpen_stolzCone j₂ j₁ ε).interior_eq.symm ▸
            ⟨lt_of_le_of_ne hq_cl.1 (Ne.symm hq_in), lt_of_le_of_ne hq_cl.2.1 hneither.1,
              lt_of_le_of_ne hq_cl.2.2 hneither.2⟩)
        rw [stolzLowerHarm_eq j₂ j₁ ε hq_uhp]
        rcases hor with h_out | h_side
        · rw [h_out, sub_self, mul_zero, Real.sinh_zero, zero_mul, zero_div]
        · have harg_abs : |Complex.arg (-Complex.I * q)| = Real.pi / 2 - ε := by
            have hle := abs_arg_le_of_sin_mul_norm_le hq_uhp hε0 hε_pi hq_cl.2.2
            have hcos : Real.cos |Complex.arg (-Complex.I * q)| = Real.cos (Real.pi / 2 - ε) := by
              rw [Real.cos_abs, cos_arg_neg_I_mul hq_uhp, ← h_side,
                mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (fun h0 => by rw [h0] at hq_uhp; simp [uhp] at hq_uhp)),
                Real.cos_pi_div_two_sub]
            exact Real.injOn_cos ⟨abs_nonneg _, (arg_neg_I_mul_lt hq_uhp).le.trans (by linarith [Real.pi_pos])⟩
              ⟨by linarith, by linarith⟩ hcos
          have hcos0 : Real.cos (β * Complex.arg (-Complex.I * q)) = 0 := by
            rw [← Real.cos_abs, abs_mul, abs_of_pos hβ_pos, harg_abs]
            have hprod : β * (Real.pi / 2 - ε) = Real.pi / 2 := by
              dsimp [β]; field_simp [(show Real.pi - 2 * ε ≠ 0 by linarith [Real.pi_gt_three])]
            rw [hprod, Real.cos_pi_div_two]
          rw [hcos0, mul_zero, zero_div]
      obtain ⟨r₁, hr₁, h1⟩ := Metric.continuousAt_iff.mp hu_cont δ hδ
      refine ⟨r₁, hr₁, fun z hz hdz => ?_⟩
      have ha := h1 hdz; rw [Real.dist_eq, huq_eq0, sub_zero] at ha
      linarith [(abs_lt.mp ha).2, hh_nn z hz]

/-! ### 5. Stage-2 UHP harmonic barriers (inward & outward, zero branch cuts, removable puncture) -/

/-- Inward UHP harmonic barrier: `1` on `sphere 0 r ∩ uhp`, `0` on `ℝ \ [-r, r]`, `≤ 2 r / ‖z‖` on `‖z‖ ≥ 2 r`. -/
def uhpBarrierIn (r : ℝ) (z : ℂ) : ℝ :=
  (2 / Real.pi) * (Complex.log ((z - (r : ℂ)) / (z + (r : ℂ)))).im

/-- Outward UHP harmonic barrier: `1` on `sphere 0 r ∩ uhp`, `0` on `(-r, r)`, `≤ 2 ‖z‖ / r` on `‖z‖ ≤ r / 2`. -/
def uhpBarrierOut (r : ℝ) (z : ℂ) : ℝ :=
  (2 / Real.pi) * (Complex.log (((r : ℂ) + z) / ((r : ℂ) - z))).im

private lemma ratio_in_im_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ uhp) :
    0 < ((z - (r : ℂ)) / (z + (r : ℂ))).im := by
  have hne : z + (r : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show 0 < z.im from hz]
  rw [Complex.div_im, ← sub_div]
  have hnum : (z - (r : ℂ)).im * (z + (r : ℂ)).re - (z - (r : ℂ)).re * (z + (r : ℂ)).im = 2 * r * z.im := by
    simp; ring
  rw [hnum]
  exact div_pos (mul_pos (by positivity) hz) (Complex.normSq_pos.mpr hne)

private lemma ratio_out_im_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ uhp) :
    0 < (((r : ℂ) + z) / ((r : ℂ) - z)).im := by
  have hne : (r : ℂ) - z ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show 0 < z.im from hz]
  rw [Complex.div_im, ← sub_div]
  have hnum : ((r : ℂ) + z).im * ((r : ℂ) - z).re - ((r : ℂ) + z).re * ((r : ℂ) - z).im = 2 * r * z.im := by
    simp; ring
  rw [hnum]
  exact div_pos (mul_pos (by positivity) hz) (Complex.normSq_pos.mpr hne)

lemma isHarmonicOn_uhpBarrierIn {r : ℝ} (hr : 0 < r) : IsHarmonicOn (uhpBarrierIn r) uhp := by
  refine isHarmonicOn_const_mul (2 / Real.pi) (isHarmonicOn_im_of_holo isOpen_uhp fun z hz => ?_)
  have hne : z + (r : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show 0 < z.im from hz]
  have hslit : (z - (r : ℂ)) / (z + (r : ℂ)) ∈ Complex.slitPlane := Or.inr (ratio_in_im_pos hr hz).ne'
  exact ((Complex.differentiableAt_log hslit).comp z
    ((differentiableAt_id.sub_const (r : ℂ)).div (differentiableAt_id.add_const (r : ℂ)) hne)).differentiableWithinAt

lemma isHarmonicOn_uhpBarrierOut {r : ℝ} (hr : 0 < r) : IsHarmonicOn (uhpBarrierOut r) uhp := by
  refine isHarmonicOn_const_mul (2 / Real.pi) (isHarmonicOn_im_of_holo isOpen_uhp fun z hz => ?_)
  have hne : (r : ℂ) - z ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show 0 < z.im from hz]
  have hslit : ((r : ℂ) + z) / ((r : ℂ) - z) ∈ Complex.slitPlane := Or.inr (ratio_out_im_pos hr hz).ne'
  exact ((Complex.differentiableAt_log hslit).comp z
    (((differentiableAt_const (r : ℂ)).add differentiableAt_id).div
      ((differentiableAt_const (r : ℂ)).sub differentiableAt_id) hne)).differentiableWithinAt

lemma uhpBarrierIn_nonneg {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ uhp) : 0 ≤ uhpBarrierIn r z := by
  unfold uhpBarrierIn; rw [Complex.log_im]
  exact mul_nonneg (by positivity) (Complex.arg_nonneg_iff.mpr (ratio_in_im_pos hr hz).le)

lemma uhpBarrierOut_nonneg {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ uhp) : 0 ≤ uhpBarrierOut r z := by
  unfold uhpBarrierOut; rw [Complex.log_im]
  exact mul_nonneg (by positivity) (Complex.arg_nonneg_iff.mpr (ratio_out_im_pos hr hz).le)

lemma uhpBarrierIn_eq_one_on_sphere {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ uhp) (hn : ‖z‖ = r) :
    uhpBarrierIn r z = 1 := by
  unfold uhpBarrierIn; rw [Complex.log_im]
  have hre0 : ((z - (r : ℂ)) / (z + (r : ℂ))).re = 0 := by
    rw [Complex.div_re, ← add_div]
    have hnum : (z - (r : ℂ)).re * (z + (r : ℂ)).re + (z - (r : ℂ)).im * (z + (r : ℂ)).im = ‖z‖ ^ 2 - r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnum, hn, sub_self, zero_div]
  have harg : Complex.arg ((z - (r : ℂ)) / (z + (r : ℂ))) = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨hre0, ratio_in_im_pos hr hz⟩
  rw [harg]; field_simp [Real.pi_pos.ne']

lemma uhpBarrierOut_eq_one_on_sphere {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ uhp) (hn : ‖z‖ = r) :
    uhpBarrierOut r z = 1 := by
  unfold uhpBarrierOut; rw [Complex.log_im]
  have hre0 : (((r : ℂ) + z) / ((r : ℂ) - z)).re = 0 := by
    rw [Complex.div_re, ← add_div]
    have hnum : ((r : ℂ) + z).re * ((r : ℂ) - z).re + ((r : ℂ) + z).im * ((r : ℂ) - z).im = r ^ 2 - ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnum, hn, sub_self, zero_div]
  have harg : Complex.arg (((r : ℂ) + z) / ((r : ℂ) - z)) = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨hre0, ratio_out_im_pos hr hz⟩
  rw [harg]; field_simp [Real.pi_pos.ne']

private lemma arg_le_im_div_re {w : ℂ} (hre : 0 < w.re) (him : 0 ≤ w.im) :
    Complex.arg w ≤ w.im / w.re := by
  have hne : w ≠ 0 := fun h0 => by rw [h0] at hre; simp at hre
  have harg_nn : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him
  have hcos_pos : 0 < Real.cos (Complex.arg w) := by
    rw [Complex.cos_arg hne]; exact div_pos hre (norm_pos_iff.mpr hne)
  have harg_lt : Complex.arg w < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Complex.arg_le_pi w])
    linarith
  have htan : Real.tan (Complex.arg w) = w.im / w.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hne]
    field_simp [(norm_pos_iff.mpr hne).ne', hre.ne']
  rw [← Real.arctan_tan (by linarith [Real.pi_pos]) harg_lt, htan]
  exact Real.arctan_le_self (div_nonneg him hre.le)

lemma uhpBarrierIn_le {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ uhp) (h2r : 2 * r ≤ ‖z‖) :
    uhpBarrierIn r z ≤ 2 * r / ‖z‖ := by
  unfold uhpBarrierIn; rw [Complex.log_im]
  have hne : z + (r : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show 0 < z.im from hz]
  set w : ℂ := (z - (r : ℂ)) / (z + (r : ℂ))
  have hw_im : w.im = 2 * r * z.im / Complex.normSq (z + (r : ℂ)) := by
    dsimp [w]; rw [Complex.div_im, ← sub_div]; congr 1; simp; ring
  have hw_re : w.re = (‖z‖ ^ 2 - r ^ 2) / Complex.normSq (z + (r : ℂ)) := by
    dsimp [w]; rw [Complex.div_re, ← add_div]; congr 1; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hw_re_pos : 0 < w.re := by
    rw [hw_re]; exact div_pos (by nlinarith) (Complex.normSq_pos.mpr hne)
  have harg_le : Complex.arg w ≤ 2 * r * ‖z‖ / (‖z‖ ^ 2 - r ^ 2) := by
    have h1 := arg_le_im_div_re hw_re_pos (ratio_in_im_pos hr hz).le
    rw [hw_im, hw_re, div_div_div_cancel_right₀ (Complex.normSq_pos.mpr hne).ne'] at h1
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Complex.im_le_norm z) (by positivity)) (by nlinarith))
  have h34 : (3 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 - r ^ 2 := by nlinarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have harg2 : Complex.arg w ≤ (8 / 3 : ℝ) * (r / ‖z‖) := by
    calc Complex.arg w ≤ 2 * r * ‖z‖ / ((3 / 4 : ℝ) * ‖z‖ ^ 2) :=
          harg_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h34)
      _ = (8 / 3 : ℝ) * (r / ‖z‖) := by field_simp [hz_pos.ne']; ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcoef : (2 / Real.pi) * (8 / 3 : ℝ) ≤ 2 := by
    rw [show (2 / Real.pi) * (8 / 3 : ℝ) = 16 / (3 * Real.pi) by ring, div_le_iff₀ (by positivity)]
    linarith
  calc (2 / Real.pi) * Complex.arg w ≤ (2 / Real.pi) * ((8 / 3 : ℝ) * (r / ‖z‖)) :=
        mul_le_mul_of_nonneg_left harg2 (by positivity)
    _ = ((2 / Real.pi) * (8 / 3 : ℝ)) * (r / ‖z‖) := by ring
    _ ≤ 2 * (r / ‖z‖) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 2 * r / ‖z‖ := by ring

lemma uhpBarrierOut_le {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ uhp) (h2z : ‖z‖ ≤ r / 2) :
    uhpBarrierOut r z ≤ 2 * ‖z‖ / r := by
  unfold uhpBarrierOut; rw [Complex.log_im]
  have hne : (r : ℂ) - z ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show 0 < z.im from hz]
  set w : ℂ := ((r : ℂ) + z) / ((r : ℂ) - z)
  have hw_im : w.im = 2 * r * z.im / Complex.normSq ((r : ℂ) - z) := by
    dsimp [w]; rw [Complex.div_im, ← sub_div]; congr 1; simp; ring
  have hw_re : w.re = (r ^ 2 - ‖z‖ ^ 2) / Complex.normSq ((r : ℂ) - z) := by
    dsimp [w]; rw [Complex.div_re, ← add_div]; congr 1; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hw_re_pos : 0 < w.re := by
    rw [hw_re]; exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.mpr hne)
  have harg_le : Complex.arg w ≤ 2 * r * ‖z‖ / (r ^ 2 - ‖z‖ ^ 2) := by
    have h1 := arg_le_im_div_re hw_re_pos (ratio_out_im_pos hr hz).le
    rw [hw_im, hw_re, div_div_div_cancel_right₀ (Complex.normSq_pos.mpr hne).ne'] at h1
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Complex.im_le_norm z) (by positivity))
      (by nlinarith [norm_nonneg z]))
  have h34 : (3 / 4 : ℝ) * r ^ 2 ≤ r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have harg2 : Complex.arg w ≤ (8 / 3 : ℝ) * (‖z‖ / r) := by
    calc Complex.arg w ≤ 2 * r * ‖z‖ / ((3 / 4 : ℝ) * r ^ 2) :=
          harg_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h34)
      _ = (8 / 3 : ℝ) * (‖z‖ / r) := by field_simp [hr.ne']; ring
  have hcoef : (2 / Real.pi) * (8 / 3 : ℝ) ≤ 2 := by
    rw [show (2 / Real.pi) * (8 / 3 : ℝ) = 16 / (3 * Real.pi) by ring, div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  calc (2 / Real.pi) * Complex.arg w ≤ (2 / Real.pi) * ((8 / 3 : ℝ) * (‖z‖ / r)) :=
        mul_le_mul_of_nonneg_left harg2 (by positivity)
    _ = ((2 / Real.pi) * (8 / 3 : ℝ)) * (‖z‖ / r) := by ring
    _ ≤ 2 * (‖z‖ / r) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 2 * ‖z‖ / r := by ring

/-- **Stage-2 Outward UHP Maximum Principle (with optional removable puncture `z_p`):**
If `h` is `[0, 1]`-valued `C²` harmonic on `(uhp ∩ ball 0 r_out) \ {z_p}` and vanishes uniformly
as `‖cayley θ z‖ → 1`, then `h z ≤ uhpBarrierOut r_out z` everywhere in `(uhp ∩ ball 0 r_out) \ {z_p}`. -/
theorem stage2_uhp_outward_bound (θ : ℝ) {r_out : ℝ} (hr : 0 < r_out) (z_p : ℂ)
    {h : ℂ → ℝ} (hh : IsHarmonicOn h ((uhp ∩ Metric.ball 0 r_out) \ {z_p}))
    (hh_le1 : ∀ z ∈ (uhp ∩ Metric.ball 0 r_out) \ {z_p}, h z ≤ 1)
    (hh_vanish : ∀ δ : ℝ, 0 < δ → ∃ r_bd : ℝ, r_bd < 1 ∧
      ∀ z ∈ (uhp ∩ Metric.ball 0 r_out) \ {z_p}, r_bd < ‖cayley θ z‖ → h z ≤ δ) :
    ∀ z ∈ (uhp ∩ Metric.ball 0 r_out) \ {z_p}, h z ≤ uhpBarrierOut r_out z := by
  set W : Set ℂ := (uhp ∩ Metric.ball (0 : ℂ) r_out) \ {z_p}
  have hW_open : IsOpen W := (isOpen_uhp.inter Metric.isOpen_ball).sdiff isClosed_singleton
  have hW_bdd : Bornology.IsBounded W := Metric.isBounded_ball.subset (Set.sdiff_subset.trans Set.inter_subset_right)
  set R_log : ℝ := 2 * r_out + ‖z_p‖ + 1
  have hR_pos : 0 < R_log := by positivity
  intro z₀ hz₀
  suffices hδ : ∀ δ : ℝ, 0 < δ → h z₀ - uhpBarrierOut r_out z₀ + δ * (Real.log ‖z₀ - z_p‖ - Real.log R_log) ≤ 0 by
    by_contra hgt; push Not at hgt
    have hlog_neg : Real.log ‖z₀ - z_p‖ - Real.log R_log < 0 := by
      have hlt : ‖z₀ - z_p‖ < R_log := by
        have hz1 : ‖z₀‖ < r_out := by simpa [Metric.mem_ball, dist_zero_right] using hz₀.1.2
        have htri := norm_sub_le z₀ z_p
        dsimp [R_log]; linarith
      exact sub_neg.mpr (Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz₀.2)) hlt)
    set δ : ℝ := (h z₀ - uhpBarrierOut r_out z₀) / (2 * (Real.log R_log - Real.log ‖z₀ - z_p‖))
    have h1 := hδ δ (div_pos (sub_pos.mpr hgt) (by linarith))
    have h2 : δ * (Real.log ‖z₀ - z_p‖ - Real.log R_log) = -(h z₀ - uhpBarrierOut r_out z₀) / 2 := by
      dsimp [δ]; field_simp [(show Real.log R_log - Real.log ‖z₀ - z_p‖ ≠ 0 by linarith)]; ring
    linarith
  intro δ hδ
  let F : ℂ → ℝ := fun z => h z - uhpBarrierOut r_out z + δ * (Real.log ‖z - z_p‖ - Real.log R_log)
  have hF_harm : IsHarmonicOn F W :=
    isHarmonicOn_add
      (isHarmonicOn_sub hh (isHarmonicOn_mono (isHarmonicOn_uhpBarrierOut hr) hW_open (Set.sdiff_subset.trans Set.inter_subset_left)))
      (isHarmonicOn_const_mul δ (isHarmonicOn_sub
        (isHarmonicOn_mono (isHarmonicOn_log_norm_sub z_p) hW_open (fun _ hz => hz.2))
        (isHarmonicOn_const _ hW_open)))
  have hlog_np : ∀ z ∈ W, Real.log ‖z - z_p‖ - Real.log R_log ≤ 0 := fun z hz => by
    have hz1 : ‖z‖ < r_out := by simpa [Metric.mem_ball, dist_zero_right] using hz.1.2
    have hle : ‖z - z_p‖ ≤ R_log := by have := norm_sub_le z z_p; dsimp [R_log]; linarith
    exact sub_nonpos.mpr (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)) hle)
  refine max_principle_harmonic_limsup hW_open hW_bdd hF_harm (M := 0) ?_ z₀ hz₀
  intro q hq ε hε
  by_cases hqp : q = z_p
  · set ρ : ℝ := min 1 (R_log * Real.exp (-2 / δ))
    refine ⟨ρ, lt_min zero_lt_one (by positivity), fun z hz hdz => ?_⟩
    have hzw_lt : ‖z - z_p‖ < R_log * Real.exp (-2 / δ) := by
      rw [hqp, dist_eq_norm] at hdz; exact hdz.trans_le (min_le_right _ _)
    have hlog_le : Real.log ‖z - z_p‖ - Real.log R_log ≤ -2 / δ := by
      rw [← Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)).ne' hR_pos.ne']
      exact (Real.log_lt_log (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)) hR_pos)
        ((div_lt_iff₀ hR_pos).mpr (by linarith))).le.trans (by rw [Real.log_exp])
    have hmul : δ * (Real.log ‖z - z_p‖ - Real.log R_log) ≤ -2 := by
      have := mul_le_mul_of_nonneg_left hlog_le hδ.le
      have hrew : δ * (-2 / δ) = -2 := by field_simp [hδ.ne']
      linarith
    dsimp [F]; linarith [hh_le1 z hz, uhpBarrierOut_nonneg hr hz.1.1]
  · have hq_im_nn : 0 ≤ q.im :=
      (closure_minimal (fun z (hz : z ∈ W) => (show 0 < z.im from hz.1.1).le)
        (isClosed_le continuous_const Complex.continuous_im)) hq.1
    by_cases hq_real : q.im = 0
    · obtain ⟨r_bd, hr_bd, hvan⟩ := hh_vanish ε hε
      have htend := cayley_norm_tendsto_one_of_real θ hq_real
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (htend.eventually (Ioi_mem_nhds hr_bd))
      refine ⟨ρ, hρ, fun z hz hdz => ?_⟩
      have h1 : h z ≤ ε := hvan z hz (hball ⟨Metric.mem_ball.mpr hdz, hz.1.1⟩)
      have h2 := uhpBarrierOut_nonneg hr hz.1.1
      have h3 := mul_nonpos_of_nonneg_of_nonpos hδ.le (hlog_np z hz)
      dsimp [F]; linarith
    · -- `q ∈ uhp`, so `‖q‖ = r_out`, where `uhpBarrierOut r_out q = 1`!
      have hq_uhp : q ∈ uhp := lt_of_le_of_ne hq_im_nn (Ne.symm hq_real)
      have hq_norm : ‖q‖ = r_out := by
        have hle : ‖q‖ ≤ r_out := by
          have := closure_minimal (Set.sdiff_subset.trans (Set.inter_subset_right.trans Metric.ball_subset_closedBall))
            isClosed_closedBall hq.1
          simpa [Metric.mem_closedBall, dist_zero_right] using this
        refine le_antisymm hle ?_
        by_contra hlt; push Not at hlt
        exact hq.2 (hW_open.interior_eq.symm ▸ ⟨⟨hq_uhp, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩, hqp⟩)
      have hcont : ContinuousAt (uhpBarrierOut r_out) q :=
        (isHarmonicOn_continuousOn (isHarmonicOn_uhpBarrierOut hr)).continuousAt (isOpen_uhp.mem_nhds hq_uhp)
      obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
      refine ⟨ρ, hρ, fun z hz hdz => ?_⟩
      have h1 := hball hdz
      rw [Real.dist_eq, uhpBarrierOut_eq_one_on_sphere hr hq_uhp hq_norm] at h1
      have h2 := hh_le1 z hz
      have h3 := mul_nonpos_of_nonneg_of_nonpos hδ.le (hlog_np z hz)
      dsimp [F]; linarith [(abs_lt.mp h1).1]

/-- **Stage-2 Inward UHP Maximum Principle (with optional removable puncture `z_p`):**
If `h` is `≤ 1` and `C²` harmonic on `(uhp \ closedBall 0 r_in) \ {z_p}` and vanishes uniformly
as `‖cayley θ z‖ → 1`, then `h z ≤ uhpBarrierIn r_in z` everywhere in `(uhp \ closedBall 0 r_in) \ {z_p}`. -/
theorem stage2_uhp_inward_bound (θ : ℝ) {r_in : ℝ} (hr : 0 < r_in) (z_p : ℂ)
    {h : ℂ → ℝ} (hh : IsHarmonicOn h ((uhp \ Metric.closedBall 0 r_in) \ {z_p}))
    (hh_le1 : ∀ z ∈ (uhp \ Metric.closedBall 0 r_in) \ {z_p}, h z ≤ 1)
    (hh_vanish : ∀ δ : ℝ, 0 < δ → ∃ r_bd : ℝ, r_bd < 1 ∧
      ∀ z ∈ (uhp \ Metric.closedBall 0 r_in) \ {z_p}, r_bd < ‖cayley θ z‖ → h z ≤ δ) :
    ∀ z ∈ (uhp \ Metric.closedBall 0 r_in) \ {z_p}, h z ≤ uhpBarrierIn r_in z := by
  intro z₀ hz₀
  -- For any `M ≥ max (2 * ‖z₀‖ + 1) (2 * r_in + 1)`, apply `max_principle_harmonic_limsup` on
  -- `W_M := ((uhp ∩ ball 0 M) \ closedBall 0 r_in) \ {z_p}` comparing `h` with `uhpBarrierIn r_in + uhpBarrierOut M`!
  suffices hM : ∀ M : ℝ, max (2 * ‖z₀‖ + 1) (2 * r_in + 1) ≤ M →
      h z₀ ≤ uhpBarrierIn r_in z₀ + 2 * ‖z₀‖ / M by
    by_contra hgt; push Not at hgt
    set M : ℝ := max (max (2 * ‖z₀‖ + 1) (2 * r_in + 1)) (4 * ‖z₀‖ / (h z₀ - uhpBarrierIn r_in z₀) + 1)
    have h1 := hM M (le_max_left _ _)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans (le_max_left _ _))
    have hM_big : 4 * ‖z₀‖ / (h z₀ - uhpBarrierIn r_in z₀) < M := by
      have := le_max_right (max (2 * ‖z₀‖ + 1) (2 * r_in + 1)) (4 * ‖z₀‖ / (h z₀ - uhpBarrierIn r_in z₀) + 1)
      linarith
    have hsmall : 2 * ‖z₀‖ / M ≤ (h z₀ - uhpBarrierIn r_in z₀) / 2 := by
      rw [div_le_iff₀ hM_pos]
      have h2 := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hM_big
      linarith
    linarith
  intro M hM_ge
  have hM_2z : 2 * ‖z₀‖ + 1 ≤ M := (le_max_left _ _).trans hM_ge
  have hM_2r : 2 * r_in + 1 ≤ M := (le_max_right _ _).trans hM_ge
  have hM_pos : 0 < M := by linarith
  have hz₀_M : ‖z₀‖ ≤ M / 2 := by linarith
  suffices hbar : h z₀ ≤ uhpBarrierIn r_in z₀ + uhpBarrierOut M z₀ by
    linarith [uhpBarrierOut_le hM_pos hz₀.1.1 hz₀_M]
  set W : Set ℂ := ((uhp ∩ Metric.ball (0 : ℂ) M) \ Metric.closedBall 0 r_in) \ {z_p}
  have hW_open : IsOpen W :=
    ((isOpen_uhp.inter Metric.isOpen_ball).sdiff isClosed_closedBall).sdiff isClosed_singleton
  have hW_bdd : Bornology.IsBounded W :=
    Metric.isBounded_ball.subset (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.inter_subset_right))
  have hW_sub_dom : W ⊆ (uhp \ Metric.closedBall 0 r_in) \ {z_p} := fun z hz => ⟨⟨hz.1.1.1, hz.1.2⟩, hz.2⟩
  have hz₀_W : z₀ ∈ W := ⟨⟨⟨hz₀.1.1, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩, hz₀.1.2⟩, hz₀.2⟩
  set R_log : ℝ := 2 * M + ‖z_p‖ + 1
  have hR_pos : 0 < R_log := by positivity
  suffices hδ : ∀ δ : ℝ, 0 < δ →
      h z₀ - (uhpBarrierIn r_in z₀ + uhpBarrierOut M z₀) + δ * (Real.log ‖z₀ - z_p‖ - Real.log R_log) ≤ 0 by
    by_contra hgt; push Not at hgt
    have hlog_neg : Real.log ‖z₀ - z_p‖ - Real.log R_log < 0 := by
      have hlt : ‖z₀ - z_p‖ < R_log := by have := norm_sub_le z₀ z_p; dsimp [R_log]; linarith
      exact sub_neg.mpr (Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz₀.2)) hlt)
    set δ : ℝ := (h z₀ - (uhpBarrierIn r_in z₀ + uhpBarrierOut M z₀)) /
      (2 * (Real.log R_log - Real.log ‖z₀ - z_p‖))
    have h1 := hδ δ (div_pos (sub_pos.mpr hgt) (by linarith))
    have h2 : δ * (Real.log ‖z₀ - z_p‖ - Real.log R_log) =
        -(h z₀ - (uhpBarrierIn r_in z₀ + uhpBarrierOut M z₀)) / 2 := by
      dsimp [δ]; field_simp [(show Real.log R_log - Real.log ‖z₀ - z_p‖ ≠ 0 by linarith)]; ring
    linarith
  intro δ hδ
  let F : ℂ → ℝ := fun z =>
    h z - (uhpBarrierIn r_in z + uhpBarrierOut M z) + δ * (Real.log ‖z - z_p‖ - Real.log R_log)
  have hF_harm : IsHarmonicOn F W :=
    isHarmonicOn_add
      (isHarmonicOn_sub (isHarmonicOn_mono hh hW_open hW_sub_dom)
        (isHarmonicOn_add
          (isHarmonicOn_mono (isHarmonicOn_uhpBarrierIn hr) hW_open (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.inter_subset_left)))
          (isHarmonicOn_mono (isHarmonicOn_uhpBarrierOut hM_pos) hW_open (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.inter_subset_left)))))
      (isHarmonicOn_const_mul δ (isHarmonicOn_sub
        (isHarmonicOn_mono (isHarmonicOn_log_norm_sub z_p) hW_open (fun _ hz => hz.2))
        (isHarmonicOn_const _ hW_open)))
  have hlog_np : ∀ z ∈ W, Real.log ‖z - z_p‖ - Real.log R_log ≤ 0 := fun z hz => by
    have hz1 : ‖z‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hz.1.1.2
    have hle : ‖z - z_p‖ ≤ R_log := by have := norm_sub_le z z_p; dsimp [R_log]; linarith
    exact sub_nonpos.mpr (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)) hle)
  refine max_principle_harmonic_limsup hW_open hW_bdd hF_harm (M := 0) ?_ z₀ hz₀_W
  intro q hq ε hε
  by_cases hqp : q = z_p
  · set ρ : ℝ := min 1 (R_log * Real.exp (-2 / δ))
    refine ⟨ρ, lt_min zero_lt_one (by positivity), fun z hz hdz => ?_⟩
    have hzw_lt : ‖z - z_p‖ < R_log * Real.exp (-2 / δ) := by
      rw [hqp, dist_eq_norm] at hdz; exact hdz.trans_le (min_le_right _ _)
    have hlog_le : Real.log ‖z - z_p‖ - Real.log R_log ≤ -2 / δ := by
      rw [← Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)).ne' hR_pos.ne']
      exact (Real.log_lt_log (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)) hR_pos)
        ((div_lt_iff₀ hR_pos).mpr (by linarith))).le.trans (by rw [Real.log_exp])
    have hmul : δ * (Real.log ‖z - z_p‖ - Real.log R_log) ≤ -2 := by
      have := mul_le_mul_of_nonneg_left hlog_le hδ.le
      have hrew : δ * (-2 / δ) = -2 := by field_simp [hδ.ne']
      linarith
    dsimp [F]
    linarith [hh_le1 z (hW_sub_dom hz), uhpBarrierIn_nonneg hr hz.1.1.1, uhpBarrierOut_nonneg hM_pos hz.1.1.1]
  · have hq_im_nn : 0 ≤ q.im :=
      (closure_minimal (fun z (hz : z ∈ W) => (show 0 < z.im from hz.1.1.1).le)
        (isClosed_le continuous_const Complex.continuous_im)) hq.1
    by_cases hq_real : q.im = 0
    · obtain ⟨r_bd, hr_bd, hvan⟩ := hh_vanish ε hε
      have htend := cayley_norm_tendsto_one_of_real θ hq_real
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (htend.eventually (Ioi_mem_nhds hr_bd))
      refine ⟨ρ, hρ, fun z hz hdz => ?_⟩
      have h1 : h z ≤ ε := hvan z (hW_sub_dom hz) (hball ⟨Metric.mem_ball.mpr hdz, hz.1.1.1⟩)
      have h2 := uhpBarrierIn_nonneg hr hz.1.1.1
      have h3 := uhpBarrierOut_nonneg hM_pos hz.1.1.1
      have h4 := mul_nonpos_of_nonneg_of_nonpos hδ.le (hlog_np z hz)
      dsimp [F]; linarith
    · -- `q ∈ uhp`: either `‖q‖ = r_in` or `‖q‖ = M`!
      have hq_uhp : q ∈ uhp := lt_of_le_of_ne hq_im_nn (Ne.symm hq_real)
      have hq_ge : r_in ≤ ‖q‖ := by
        refine closure_minimal (fun z (hz : z ∈ W) => ?_) (isClosed_le continuous_const continuous_norm) hq.1
        have hnot := hz.1.2; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot; exact hnot.le
      have hq_le : ‖q‖ ≤ M := by
        have := closure_minimal (Set.sdiff_subset.trans (Set.sdiff_subset.trans (Set.inter_subset_right.trans Metric.ball_subset_closedBall)))
          isClosed_closedBall hq.1
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have hor : ‖q‖ = r_in ∨ ‖q‖ = M := by
        by_contra hneither; push Not at hneither
        have hlt1 : r_in < ‖q‖ := lt_of_le_of_ne hq_ge (Ne.symm hneither.1)
        have hlt2 : ‖q‖ < M := lt_of_le_of_ne hq_le hneither.2
        exact hq.2 (hW_open.interior_eq.symm ▸
          ⟨⟨⟨hq_uhp, by simpa [Metric.mem_ball, dist_zero_right] using hlt2⟩,
            by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hlt1⟩, hqp⟩)
      have hsum_ge1 : 1 ≤ uhpBarrierIn r_in q + uhpBarrierOut M q := by
        rcases hor with h_in | h_out
        · rw [uhpBarrierIn_eq_one_on_sphere hr hq_uhp h_in]
          linarith [uhpBarrierOut_nonneg hM_pos hq_uhp]
        · rw [uhpBarrierOut_eq_one_on_sphere hM_pos hq_uhp h_out]
          linarith [uhpBarrierIn_nonneg hr hq_uhp]
      have hcont : ContinuousAt (fun z => uhpBarrierIn r_in z + uhpBarrierOut M z) q :=
        ((isHarmonicOn_continuousOn (isHarmonicOn_uhpBarrierIn hr)).continuousAt (isOpen_uhp.mem_nhds hq_uhp)).add
          ((isHarmonicOn_continuousOn (isHarmonicOn_uhpBarrierOut hM_pos)).continuousAt (isOpen_uhp.mem_nhds hq_uhp))
      obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
      refine ⟨ρ, hρ, fun z hz hdz => ?_⟩
      have h1 := hball hdz; rw [Real.dist_eq] at h1
      have h2 := hh_le1 z (hW_sub_dom hz)
      have h3 := mul_nonpos_of_nonneg_of_nonpos hδ.le (hlog_np z hz)
      dsimp [F]; linarith [(abs_lt.mp h1).1]

end

end Conjectures.BrownianBuriedPoints.LandingStolzCone
