import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.BrownianBuriedPoints.OrderedVisits.ExitHarmonic
import Conjectures.BrownianBuriedPoints.OrderedVisits.KoebeHalfPlane

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsExit

open MeasureTheory ProbabilityTheory Set Topology Filter Metric Complex
open scoped ENNReal NNReal Real
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.OrderedVisitsHarmonicMVP
open Conjectures.BrownianBuriedPoints.OrderedVisitsRotationalTube
open Conjectures.BrownianBuriedPoints.OrderedVisitsExitHarmonic
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe

noncomputable section

/-! ### Part A: 1D/2D Second-Derivative Test and Holomorphic Harmonicity -/

lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ 2 f a) (hmax : IsLocalMax f a) :
    deriv (deriv f) a ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hf'_a : deriv f a = 0 := hmax.deriv_eq_zero
  have hf_ev : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ 2 f x := hf.eventually (by simp)
  have hf''_cont : ContinuousAt (deriv (deriv f)) a :=
    ((hf.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  have h1 : ∀ᶠ x in 𝓝 a, f x ≤ f a := hmax
  have h2 : ∀ᶠ x in 𝓝 a, 0 < deriv (deriv f) x := hf''_cont.eventually (Ioi_mem_nhds hpos)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and hf_ev))
  set b : ℝ := a + ε / 2
  have hab : a < b := by dsimp [b]; linarith
  have hsub : Set.Icc a b ⊆ Metric.ball a ε := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
    dsimp [b] at hx; linarith [hx.2]
  have hf'_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) x := fun x hx =>
    (((hball (hsub hx)).2.2).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x := fun x hx =>
    ((hball (hsub hx)).2.2).differentiableAt (by norm_num)
  have hstrict_f' : StrictMonoOn (deriv f) (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun x hx => (hf'_diff x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hball (hsub (interior_subset hx))).2.1)
  have hstrict_f : StrictMonoOn f (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun x hx => (hf_diff x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        have := hstrict_f' ⟨le_rfl, hab.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
        linarith)
  have hlt : f a < f b := hstrict_f ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hle : f b ≤ f a := (hball (hsub ⟨hab.le, le_rfl⟩)).1
  linarith

set_option maxHeartbeats 400000 in
lemma holo_im_contDiff_harmonic {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    let v : ℝ × ℝ → ℝ := fun p => (Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).im
    ContDiffAt ℝ 2 v (z₀.re, z₀.im) ∧
    deriv (fun x => deriv (fun x' => v (x', z₀.im)) x) z₀.re +
      deriv (fun y => deriv (fun y' => v (z₀.re, y')) y) z₀.im = 0 := by
  intro v
  let toC : ℝ × ℝ →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    ((ContinuousLinearMap.toSpanSingleton ℂ Complex.I).restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have htoC_apply : ∀ p : ℝ × ℝ, toC p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p => by
    simp [toC, mul_comm]
  have hv_eq : v = fun p => Complex.imCLM (Φ (toC p)) := by
    ext p; simp [v, htoC_apply]
  have hΦ_c2 : ContDiffAt ℝ 2 Φ z₀ :=
    ((hΦ.analyticAt (hU.mem_nhds hz₀)).contDiffAt (n := 2)).restrict_scalars ℝ
  have hv_c2 : ContDiffAt ℝ 2 v (z₀.re, z₀.im) := by
    rw [hv_eq]
    have h1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Φ (toC p)) (z₀.re, z₀.im) := by
      have hz_eq : toC (z₀.re, z₀.im) = z₀ := by rw [htoC_apply]; exact Complex.re_add_im z₀
      rw [← hz_eq] at hΦ_c2
      exact hΦ_c2.comp (z₀.re, z₀.im) toC.contDiff.contDiffAt
    exact Complex.imCLM.contDiff.contDiffAt.comp (z₀.re, z₀.im) h1
  -- Directional derivatives along `x` and `y` for any `Ψ` differentiable on `U`!
  have hdx : ∀ (Ψ : ℂ → ℂ), DifferentiableOn ℂ Ψ U → ∀ z ∈ U,
      HasDerivAt (fun x' : ℝ => (Ψ ((x' : ℂ) + (z.im : ℂ) * Complex.I)).im) (deriv Ψ z).im z.re := by
    intro Ψ hΨ z hz
    have h1 : HasDerivAt (fun x' : ℝ => (x' : ℂ) + (z.im : ℂ) * Complex.I) 1 z.re := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * Complex.I)
    have hΨz := (hΨ.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hz_eq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    rw [← hz_eq] at hΨz
    have hc := (hΨz.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt z.re h1
    have hc' : HasDerivAt (fun x' : ℝ => Ψ ((x' : ℂ) + (z.im : ℂ) * Complex.I)) (deriv Ψ z) z.re := by
      refine hc.congr_deriv ?_; simp [hz_eq]
    simpa only [Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.re hc'
  have hdy : ∀ (Ψ : ℂ → ℂ), DifferentiableOn ℂ Ψ U → ∀ z ∈ U,
      HasDerivAt (fun y' : ℝ => (Ψ ((z.re : ℂ) + (y' : ℂ) * Complex.I)).im) (Complex.I * deriv Ψ z).im z.im := by
    intro Ψ hΨ z hz
    have h1 : HasDerivAt (fun y' : ℝ => (z.re : ℂ) + (y' : ℂ) * Complex.I) Complex.I z.im := by
      have h0 : HasDerivAt (fun y' : ℝ => (y' : ℂ) * Complex.I) (1 * Complex.I) z.im :=
        (Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I
      exact (h0.const_add (z.re : ℂ)).congr_deriv (one_mul _)
    have hΨz := (hΨ.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hz_eq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    rw [← hz_eq] at hΨz
    have hc := (hΨz.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt z.im h1
    have hc' : HasDerivAt (fun y' : ℝ => Ψ ((z.re : ℂ) + (y' : ℂ) * Complex.I)) (Complex.I * deriv Ψ z) z.im := by
      refine hc.congr_deriv ?_; rw [hz_eq]; simp
    simpa only [Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.im hc'
  have hΦ' : DifferentiableOn ℂ (deriv Φ) U := hΦ.deriv hU
  have hev_x : (fun x : ℝ => deriv (fun x' => v (x', z₀.im)) x) =ᶠ[𝓝 z₀.re]
      fun x => (deriv Φ ((x : ℂ) + (z₀.im : ℂ) * Complex.I)).im := by
    have hcont_x : Continuous (fun x : ℝ => (x : ℂ) + (z₀.im : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have hmem_x : (z₀.re : ℂ) + (z₀.im : ℂ) * Complex.I ∈ U := by rwa [Complex.re_add_im]
    filter_upwards [hcont_x.continuousAt.preimage_mem_nhds (hU.mem_nhds hmem_x)] with x hx
    have hx_re : ((x : ℂ) + (z₀.im : ℂ) * Complex.I).re = x := by simp
    have hx_im : ((x : ℂ) + (z₀.im : ℂ) * Complex.I).im = z₀.im := by simp
    have hd := hdx Φ hΦ ((x : ℂ) + (z₀.im : ℂ) * Complex.I) hx
    rw [hx_re, hx_im] at hd
    exact hd.deriv
  have hev_y : (fun y : ℝ => deriv (fun y' => v (z₀.re, y')) y) =ᶠ[𝓝 z₀.im]
      fun y => (Complex.I * deriv Φ ((z₀.re : ℂ) + (y : ℂ) * Complex.I)).im := by
    have hcont_y : Continuous (fun y : ℝ => (z₀.re : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hmem_y : (z₀.re : ℂ) + (z₀.im : ℂ) * Complex.I ∈ U := by rwa [Complex.re_add_im]
    filter_upwards [hcont_y.continuousAt.preimage_mem_nhds (hU.mem_nhds hmem_y)] with y hy
    have hy_re : ((z₀.re : ℂ) + (y : ℂ) * Complex.I).re = z₀.re := by simp
    have hy_im : ((z₀.re : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hd := hdy Φ hΦ ((z₀.re : ℂ) + (y : ℂ) * Complex.I) hy
    rw [hy_re, hy_im] at hd
    exact hd.deriv
  have hdxx : deriv (fun x => deriv (fun x' => v (x', z₀.im)) x) z₀.re = (deriv (deriv Φ) z₀).im :=
    ((hdx (deriv Φ) hΦ' z₀ hz₀).congr_of_eventuallyEq hev_x).deriv
  have hdyy : deriv (fun y => deriv (fun y' => v (z₀.re, y')) y) z₀.im = -(deriv (deriv Φ) z₀).im := by
    have hIΦ' : DifferentiableOn ℂ (fun z => Complex.I * deriv Φ z) U := hΦ'.const_mul Complex.I
    have hd := (hdy (fun z => Complex.I * deriv Φ z) hIΦ' z₀ hz₀).congr_of_eventuallyEq hev_y
    have hderiv_IΦ' : deriv (fun z => Complex.I * deriv Φ z) z₀ = Complex.I * deriv (deriv Φ) z₀ := by
      have := ((hΦ'.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.const_mul Complex.I).deriv
      exact this
    rw [hd.deriv, hderiv_IΦ', ← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.neg_im]
  exact ⟨hv_c2, by rw [hdxx, hdyy, add_neg_cancel]⟩

/-! ### Part B: Explicit Half-Disk Harmonic Barrier `hPlus` -/

/-- Möbius map sending the upper unit half-disk to the first quadrant. -/
def mobiusH (w : ℂ) : ℂ := (1 + w) / (1 - w)

/-- Explicit harmonic barrier on the upper unit half-disk: `1` on `{‖w‖ = 1, w.im > 0}`,
`0` on `(-1, 1)`, and `≤ 2 * w.im` for `‖w‖ ≤ 1 / 2`. -/
def hPlus (w : ℂ) : ℝ := (2 / Real.pi) * Complex.arg (mobiusH w)

lemma mobiusH_re_im {w : ℂ} (hw : w ≠ 1) :
    (mobiusH w).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 ∧
    (mobiusH w).im = 2 * w.im / ‖1 - w‖ ^ 2 := by
  have hden : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  dsimp only [mobiusH]
  rw [Complex.div_re, Complex.div_im, Complex.normSq_eq_norm_sq]
  constructor
  · have : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [← add_div, this]
  · have : (1 + w).im * (1 - w).re - (1 + w).re * (1 - w).im = 2 * w.im := by
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [← sub_div, this]

lemma mobiusH_mem_slitPlane {w : ℂ} (hw_im : 0 < w.im) : mobiusH w ∈ Complex.slitPlane := by
  have hw1 : w ≠ 1 := fun h => by rw [h, Complex.one_im] at hw_im; exact lt_irrefl 0 hw_im
  have him : 0 < (mobiusH w).im := by
    rw [(mobiusH_re_im hw1).2]
    have hden : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm)
    positivity
  exact Or.inr him.ne'

lemma hPlus_nonneg_le_one {w : ℂ} (hw_norm : ‖w‖ ≤ 1) (hw_im : 0 < w.im) :
    0 ≤ hPlus w ∧ hPlus w ≤ 1 := by
  have hw1 : w ≠ 1 := fun h => by rw [h, Complex.one_im] at hw_im; exact lt_irrefl 0 hw_im
  have hden : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm)
  have hre : 0 ≤ (mobiusH w).re := by
    rw [(mobiusH_re_im hw1).1]
    exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
  have him : 0 < (mobiusH w).im := by
    rw [(mobiusH_re_im hw1).2]; positivity
  have harg_pos : 0 < Complex.arg (mobiusH w) := by
    by_contra hle; push Not at hle
    have h1 : Real.sin (Complex.arg (mobiusH w)) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le
    rw [Complex.sin_arg] at h1
    have hn : 0 < ‖mobiusH w‖ := norm_pos_iff.mpr (fun h0 => by rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him)
    have h2 : 0 < (mobiusH w).im / ‖mobiusH w‖ := div_pos him hn
    linarith
  have harg_le : Complex.arg (mobiusH w) ≤ Real.pi / 2 := by
    by_contra hgt; push Not at hgt
    have h1 : Real.cos (Complex.arg (mobiusH w)) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt ((Complex.arg_le_pi _).trans_lt (by linarith [Real.pi_pos]))
    have hne : mobiusH w ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
    rw [Complex.cos_arg hne] at h1
    have hn : 0 < ‖mobiusH w‖ := norm_pos_iff.mpr hne
    have h2 : 0 ≤ (mobiusH w).re / ‖mobiusH w‖ := div_nonneg hre hn.le
    linarith
  dsimp only [hPlus]
  constructor
  · exact mul_nonneg (by positivity) harg_pos.le
  · have : (2 / Real.pi) * Complex.arg (mobiusH w) ≤ (2 / Real.pi) * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left harg_le (by positivity)
    have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_pos.ne']
    linarith

lemma hPlus_eq_one_of_norm_eq_one {w : ℂ} (hw_norm : ‖w‖ = 1) (hw_im : 0 < w.im) :
    hPlus w = 1 := by
  have hw1 : w ≠ 1 := fun h => by rw [h, Complex.one_im] at hw_im; exact lt_irrefl 0 hw_im
  have hden : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm)
  have hre : (mobiusH w).re = 0 := by rw [(mobiusH_re_im hw1).1, hw_norm]; simp
  have him : 0 < (mobiusH w).im := by rw [(mobiusH_re_im hw1).2]; positivity
  have harg : Complex.arg (mobiusH w) = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, him⟩
  dsimp only [hPlus]
  rw [harg]; field_simp [Real.pi_pos.ne']

lemma continuousOn_hPlus : ContinuousOn hPlus {w : ℂ | ‖w‖ ≤ 1 ∧ 0 < w.im} := by
  intro w hw
  have hw1 : w ≠ 1 := fun h => by have him := hw.2; rw [h, Complex.one_im] at him; exact lt_irrefl 0 him
  have hnum : ContinuousAt (fun z : ℂ => 1 + z) w := continuousAt_const.add continuousAt_id
  have hden : ContinuousAt (fun z : ℂ => 1 - z) w := continuousAt_const.sub continuousAt_id
  have hmob_cont : ContinuousAt mobiusH w := hnum.div hden (sub_ne_zero.mpr hw1.symm)
  have harg_cont : ContinuousAt (fun z : ℂ => Complex.arg (mobiusH z)) w :=
    (Complex.continuousAt_arg (mobiusH_mem_slitPlane hw.2)).comp hmob_cont
  have hmul_cont : ContinuousAt (fun z : ℂ => (2 / Real.pi) * Complex.arg (mobiusH z)) w :=
    continuousAt_const.mul harg_cont
  exact hmul_cont.continuousWithinAt

lemma hPlus_le_two_im {w : ℂ} (hw_norm : ‖w‖ ≤ 1 / 2) (hw_im : 0 < w.im) :
    hPlus w ≤ 2 * w.im := by
  have hw1 : w ≠ 1 := fun h => by rw [h, Complex.one_im] at hw_im; exact lt_irrefl 0 hw_im
  have hden : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm)
  have h1mw2 : 3 / 4 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hre : 0 < (mobiusH w).re := by
    rw [(mobiusH_re_im hw1).1]; exact div_pos (by linarith) (sq_pos_of_pos hden)
  have him : 0 < (mobiusH w).im := by rw [(mobiusH_re_im hw1).2]; positivity
  -- Prove `Complex.arg z ≤ z.im / z.re` via `Real.arctan t ≤ t`!
  have hne : mobiusH w ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
  have harg_lt : Complex.arg (mobiusH w) < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have h1 : Real.cos (Complex.arg (mobiusH w)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge ((Complex.arg_le_pi _).trans (by linarith [Real.pi_pos]))
    rw [Complex.cos_arg hne] at h1
    have hn : 0 < ‖mobiusH w‖ := norm_pos_iff.mpr hne
    have h2 : 0 < (mobiusH w).re / ‖mobiusH w‖ := div_pos hre hn
    linarith
  have harg_pos : 0 < Complex.arg (mobiusH w) := by
    by_contra hle; push Not at hle
    have h1 : Real.sin (Complex.arg (mobiusH w)) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le
    rw [Complex.sin_arg] at h1
    have hn : 0 < ‖mobiusH w‖ := norm_pos_iff.mpr hne
    have h2 : 0 < (mobiusH w).im / ‖mobiusH w‖ := div_pos him hn
    linarith
  have htan : Real.tan (Complex.arg (mobiusH w)) = (mobiusH w).im / (mobiusH w).re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hne]
    have hn : ‖mobiusH w‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    field_simp [hn]
  have harg_eq : Complex.arg (mobiusH w) = Real.arctan ((mobiusH w).im / (mobiusH w).re) := by
    rw [← htan, Real.arctan_tan (by linarith) harg_lt]
  have harctan_le : ∀ t : ℝ, 0 ≤ t → Real.arctan t ≤ t := fun t ht => by
    have hmono : MonotoneOn (fun s : ℝ => s - Real.arctan s) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (continuous_id.sub Real.continuous_arctan).continuousOn
        (fun s _ => ((hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)).differentiableAt.differentiableWithinAt)
        (fun s _ => by
          have hd : HasDerivAt (fun x : ℝ => x - Real.arctan x) (1 - 1 / (1 + s ^ 2)) s :=
            (hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)
          rw [hd.deriv]
          have h1 : 1 / (1 + s ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity)
          linarith)
    have := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp at this; linarith
  have hratio : (mobiusH w).im / (mobiusH w).re = 2 * w.im / (1 - ‖w‖ ^ 2) := by
    rw [(mobiusH_re_im hw1).1, (mobiusH_re_im hw1).2]
    field_simp [hden.ne']
  have harg_le_ratio : Complex.arg (mobiusH w) ≤ (8 / 3 : ℝ) * w.im := by
    rw [harg_eq, hratio]
    calc Real.arctan (2 * w.im / (1 - ‖w‖ ^ 2))
        ≤ 2 * w.im / (1 - ‖w‖ ^ 2) := harctan_le _ (by positivity)
      _ ≤ 2 * w.im / (3 / 4) := div_le_div_of_nonneg_left (by linarith) (by norm_num) h1mw2
      _ = (8 / 3 : ℝ) * w.im := by ring
  dsimp only [hPlus]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2pi : 2 / Real.pi ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi3.le
  nlinarith

/-! ### Part C: Measurability & Locality of Exit Events Before Leaving an Open Domain -/

/-- Event that Brownian motion starting at `y` stays in `G` up to a rational time `q ≥ 0`
at which it lies in `T`. -/
def HitTargetIn (G T : Set ℂ) (y : ℂ) : Set Ω :=
  {f : Ω | ∃ q : ℚ, 0 ≤ (q : ℝ) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) (q : ℝ), y + X f s ∈ G) ∧
    y + X f (q : ℝ) ∈ T}

lemma measurableSet_prod_HitTargetIn {G T : Set ℂ} (hG : IsOpen G) (hGne : Gᶜ.Nonempty)
    (hT : IsOpen T) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ HitTargetIn G T p.1} := by
  have heq : {p : ℂ × Ω | p.2 ∈ HitTargetIn G T p.1} =
      ⋃ (q : ℚ) (_ : 0 ≤ (q : ℝ)),
        ((⋃ n : ℕ, ⋂ (r : ℚ) (_ : 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ (q : ℝ)),
          {p : ℂ × Ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist (p.1 + X p.2 (r : ℝ)) Gᶜ}) ∩
         {p : ℂ × Ω | p.1 + X p.2 (q : ℝ) ∈ T}) := by
    ext ⟨y, f⟩
    simp only [Set.mem_ofPred_eq, HitTargetIn, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, exists_prop]
    refine exists_congr fun q => and_congr_right fun hq => and_congr_left fun _ => ?_
    constructor
    · intro hstay
      have hcont : ContinuousOn (fun s : ℝ => Metric.infDist (y + X f s) Gᶜ) (Set.Icc 0 (q : ℝ)) :=
        (Metric.continuous_infDist_pt Gᶜ).comp_continuousOn
          (continuous_const.add (continuous_X f)).continuousOn
      obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hq⟩ hcont
      have hpos : 0 < Metric.infDist (y + X f s₀) Gᶜ :=
        (hG.isClosed_compl.notMem_iff_infDist_pos hGne).mp (by simpa using hstay s₀ hs₀)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨n, fun r hr => hn.le.trans (hmin hr)⟩
    · rintro ⟨n, hn⟩ s hs
      have hcont : Continuous (fun t : ℝ => Metric.infDist (y + X f t) Gᶜ) :=
        (Metric.continuous_infDist_pt Gᶜ).comp (continuous_const.add (continuous_X f))
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist (y + X f s) Gᶜ := by
        by_cases hq0 : (q : ℝ) = 0
        · have hs0 : s = 0 := le_antisymm (hq0 ▸ hs.2) hs.1
          subst hs0; simpa using hn 0 ⟨le_rfl, hq⟩
        · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne hq (Ne.symm hq0)
          -- Approximate `s ∈ [0, q]` by rationals in `[0, q]`!
          by_contra hlt; push Not at hlt
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
            ((1 : ℝ) / ((n : ℝ) + 1) - Metric.infDist (y + X f s) Gᶜ) (by linarith)
          set lo : ℝ := max 0 (s - δ / 2)
          set hi : ℝ := min (q : ℝ) (s + δ / 2)
          have hlohi : lo < hi := by
            dsimp only [lo, hi]
            refine lt_min ?_ ?_
            · exact max_lt hq_pos (by linarith [hs.2])
            · exact max_lt (by linarith [hs.1]) (by linarith)
          obtain ⟨r, hlo_r, hr_hi⟩ := exists_rat_btwn hlohi
          have hr_mem : 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ (q : ℝ) :=
            ⟨(le_max_left 0 _).trans hlo_r.le, hr_hi.le.trans (min_le_left _ _)⟩
          have hr_dist : dist (r : ℝ) s < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : s - δ / 2 < (r : ℝ) := (le_max_right 0 _).trans_lt hlo_r
            have h2 : (r : ℝ) < s + δ / 2 := hr_hi.trans_le (min_le_right _ _)
            constructor <;> linarith
          have hclose := hball hr_dist
          rw [Real.dist_eq] at hclose
          have hr_ge := hn r hr_mem
          have habs := (abs_lt.mp hclose).2
          linarith
      have hpos : 0 < Metric.infDist (y + X f s) Gᶜ := lt_of_lt_of_le (by positivity) hle
      have hnot : y + X f s ∉ Gᶜ := (hG.isClosed_compl.notMem_iff_infDist_pos hGne).mpr hpos
      simpa using hnot
  rw [heq]
  have heval_meas : ∀ t : ℝ, Measurable (fun p : ℂ × Ω => p.1 + X p.2 t) := fun t =>
    measurable_fst.add ((measurable_X_eval t).comp measurable_snd)
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le measurable_const
      ((Metric.continuous_infDist_pt Gᶜ).measurable.comp (heval_meas (r : ℝ)))
  · exact hT.measurableSet.preimage (heval_meas (q : ℝ))

lemma HitTargetIn_local {U G T : Set ℂ} (hT : IsOpen T) (hUG : U ⊆ G) (hdisj : Disjoint U T)
    {y : ℂ} {t₀ : ℝ≥0} {f : Ω}
    (hstay : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), y + X f s ∈ U) :
    f ∈ HitTargetIn G T y ↔ shiftMap2 t₀ f ∈ HitTargetIn G T (y + X f t₀) := by
  have hshift_eq : ∀ u : ℝ, 0 ≤ u → (y + X f t₀) + X (shiftMap2 t₀ f) u = y + X f ((t₀ : ℝ) + u) :=
    fun u hu => by rw [X_shiftMap2 t₀ f hu]; ring
  have ht0_nn : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.2
  constructor
  · rintro ⟨q, hq, hG_q, hT_q⟩
    have ht0_lt_q : (t₀ : ℝ) < (q : ℝ) := by
      by_contra hle; push Not at hle
      exact Set.disjoint_left.mp hdisj (hstay (q : ℝ) ⟨hq, hle⟩) hT_q
    have hcont : Continuous (fun s : ℝ => y + X f s) := continuous_const.add (continuous_X f)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (hT.mem_nhds hT_q))
    set a : ℝ := max 0 ((q : ℝ) - (t₀ : ℝ) - δ / 2)
    have ha_lt : a < (q : ℝ) - (t₀ : ℝ) := max_lt (by linarith) (by linarith)
    obtain ⟨q', hq'_lo, hq'_hi⟩ := exists_rat_btwn ha_lt
    have hq'_nn : 0 ≤ (q' : ℝ) := (le_max_left 0 _).trans hq'_lo.le
    refine ⟨q', hq'_nn, ?_, ?_⟩
    · intro u hu
      rw [hshift_eq u hu.1]
      exact hG_q ((t₀ : ℝ) + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [hshift_eq (q' : ℝ) hq'_nn]
      have hdist : dist ((t₀ : ℝ) + (q' : ℝ)) (q : ℝ) < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : (q : ℝ) - (t₀ : ℝ) - δ / 2 < (q' : ℝ) := (le_max_right 0 _).trans_lt hq'_lo
        constructor <;> linarith
      exact hball hdist
  · rintro ⟨q', hq', hG_q', hT_q'⟩
    have hq'_pos : 0 < (q' : ℝ) := by
      by_contra hle; push Not at hle
      have hq0 : (q' : ℝ) = 0 := le_antisymm hle hq'
      rw [hq0, hshift_eq 0 le_rfl, add_zero] at hT_q'
      exact Set.disjoint_left.mp hdisj (hstay (t₀ : ℝ) ⟨t₀.2, le_rfl⟩) hT_q'
    rw [hshift_eq (q' : ℝ) hq'] at hT_q'
    have hcont : Continuous (fun s : ℝ => y + X f s) := continuous_const.add (continuous_X f)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (hT.mem_nhds hT_q'))
    set a : ℝ := max (t₀ : ℝ) ((t₀ : ℝ) + (q' : ℝ) - δ / 2)
    have ha_lt : a < (t₀ : ℝ) + (q' : ℝ) := max_lt (by linarith) (by linarith)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn ha_lt
    have hq_nn : 0 ≤ (q : ℝ) := t₀.2.trans ((le_max_left _ _).trans hq_lo.le)
    refine ⟨q, hq_nn, ?_, ?_⟩
    · intro s hs
      by_cases hst : s ≤ (t₀ : ℝ)
      · exact hUG (hstay s ⟨hs.1, hst⟩)
      · push Not at hst
        have hu_mem : s - (t₀ : ℝ) ∈ Set.Icc (0 : ℝ) (q' : ℝ) := ⟨by linarith, by linarith [hs.2]⟩
        have h1 := hG_q' (s - (t₀ : ℝ)) hu_mem
        rwa [hshift_eq (s - (t₀ : ℝ)) hu_mem.1, add_sub_cancel] at h1
    · have hdist : dist (q : ℝ) ((t₀ : ℝ) + (q' : ℝ)) < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : (t₀ : ℝ) + (q' : ℝ) - δ / 2 < (q : ℝ) := (le_max_right _ _).trans_lt hq_lo
        constructor <;> linarith
      exact hball hdist

/-! ### Part D: Main Half-Plane Harmonic Exit Bounds (Outward and Inward) -/

/-- Outward exit event: stay in `V` until reaching `{‖gInv w‖ > R}`. -/
def HitOuterBeforeExit (V : Set ℂ) (g : ℂ → ℂ) (R : ℝ) (y : ℂ) : Set Ω :=
  HitTargetIn V (g '' {z : ℂ | z ∈ UHP ∧ R < ‖z‖}) y

/-- Inward exit event: stay in `V` until reaching `{‖gInv w‖ < R}`. -/
def HitInnerBeforeExit (V : Set ℂ) (g : ℂ → ℂ) (R : ℝ) (y : ℂ) : Set Ω :=
  HitTargetIn V (g '' {z : ℂ | z ∈ UHP ∧ ‖z‖ < R}) y

set_option maxHeartbeats 1500000 in
/-- Truncated outward exit bound on `U_ε = g '' {‖z‖ < R ∧ ε < z.im}` via harmonic max principle. -/
private lemma prob_hit_outer_trunc {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {y₀ : ℂ} (hy₀ : y₀ ∈ g '' {z : ℂ | ‖z‖ < R ∧ ε < z.im}) :
    (P.prod P).real (HitTargetIn (g '' {z : ℂ | ε < z.im}) (g '' {z : ℂ | R < ‖z‖ ∧ ε < z.im}) y₀) ≤
      hPlus (Function.invFunOn g UHP y₀ / (R : ℂ)) := by
  let μ := P.prod P
  have hR_pos : 0 < R := hε.trans hεR
  obtain ⟨hbij_inv, hleft, hright, hcont_inv, hdiff_inv, hderiv_inv⟩ :=
    holo_inv_differentiableOn isOpen_UHP hV hg hbij
  set gInv := Function.invFunOn g UHP
  set D_ε : Set ℂ := {z : ℂ | ‖z‖ < R ∧ ε < z.im}
  set K_ε : Set ℂ := {z : ℂ | ‖z‖ ≤ R ∧ ε ≤ z.im}
  set G_ε : Set ℂ := g '' {z : ℂ | ε < z.im}
  set T_ε : Set ℂ := g '' {z : ℂ | R < ‖z‖ ∧ ε < z.im}
  set U_ε : Set ℂ := g '' D_ε
  have hD_sub : D_ε ⊆ UHP := fun z hz => hε.trans hz.2
  have hK_sub : K_ε ⊆ UHP := fun z hz => hε.trans_le hz.2
  have hG_sub_UHP : {z : ℂ | ε < z.im} ⊆ UHP := fun z hz => hε.trans hz
  have hT_sub_UHP : {z : ℂ | R < ‖z‖ ∧ ε < z.im} ⊆ UHP := fun z hz => hε.trans hz.2
  have hD_open : IsOpen D_ε :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hG_open : IsOpen G_ε :=
    holo_isOpen_image isOpen_UHP (isOpen_lt continuous_const Complex.continuous_im) hG_sub_UHP hg hbij.injOn
  have hT_open : IsOpen T_ε :=
    holo_isOpen_image isOpen_UHP
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const Complex.continuous_im))
      hT_sub_UHP hg hbij.injOn
  have hU_open : IsOpen U_ε := holo_isOpen_image isOpen_UHP hD_open hD_sub hg hbij.injOn
  have hG_sub_V : G_ε ⊆ V := by rintro _ ⟨z, hz, rfl⟩; exact hbij.mapsTo (hG_sub_UHP hz)
  have hGne : G_εᶜ.Nonempty := hVne.mono (Set.compl_subset_compl.mpr hG_sub_V)
  have hUG : U_ε ⊆ G_ε := Set.image_mono fun z hz => hz.2
  have hUT_disj : Disjoint U_ε T_ε := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hzeq : z₁ = z₂ := hbij.injOn (hD_sub hz₁) (hT_sub_UHP hz₂) heq.symm
    subst hzeq; linarith [hz₁.1, hz₂.1]
  -- Compactness of `g '' K_ε` and `closure U_ε ⊆ g '' K_ε`!
  have hK_comp : IsCompact K_ε := by
    have hsub_cb : K_ε ⊆ Metric.closedBall (0 : ℂ) R := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.1
    have hK_cl : IsClosed K_ε :=
      (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
    exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hK_cl hsub_cb
  have hgK_comp : IsCompact (g '' K_ε) := hK_comp.image_of_continuousOn (hg.continuousOn.mono hK_sub)
  have hU_sub_gK : U_ε ⊆ g '' K_ε := Set.image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hclU_sub : closure U_ε ⊆ g '' K_ε := closure_minimal hU_sub_gK hgK_comp.isClosed
  have hclU_comp : IsCompact (closure U_ε) := hgK_comp.of_isClosed_subset isClosed_closure hclU_sub
  -- Exit probability `u` and harmonic barrier `H_R`!
  let Ev : ℂ → Set Ω := HitTargetIn G_ε T_ε
  let u : ℂ → ℝ := fun y => μ.real (Ev y)
  let H_R : ℂ → ℝ := fun y => hPlus (gInv y / (R : ℂ))
  have hEv_meas_all : MeasurableSet {p : ℂ × Ω | p.2 ∈ Ev p.1} :=
    measurableSet_prod_HitTargetIn hG_open hGne hT_open
  have hEv_meas_U : MeasurableSet {p : ℂ × Ω | p.1 ∈ U_ε ∧ p.2 ∈ Ev p.1} :=
    (hU_open.measurableSet.preimage measurable_fst).inter hEv_meas_all
  have hloc_U : ∀ y ∈ U_ε, ∀ r > 0, Metric.ball y r ⊆ U_ε → ∀ t₀ : ℝ≥0, ∀ f : Ω,
      (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), y + X f s ∈ Metric.ball y r) →
      (f ∈ Ev y ↔ shiftMap2 t₀ f ∈ Ev (y + X f t₀)) := fun y _ _ _ hbr t₀ f hstay =>
    HitTargetIn_local hT_open hUG hUT_disj (fun s hs => hbr (hstay s hs))
  have hu_cont : ContinuousOn u U_ε :=
    exitProb_continuousOn_of_local hB.toIsPreBrownianReal hU_open Ev hEv_meas_U hloc_U
  have hu_harm : ∀ y ∈ U_ε,
      let v : ℝ × ℝ → ℝ := fun p => u ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
      ContDiffAt ℝ 2 v (y.re, y.im) ∧
      deriv (fun x => deriv (fun x' => v (x', y.im)) x) y.re +
        deriv (fun t => deriv (fun t' => v (y.re, t')) t) y.im = 0 :=
    fun y hy => exitProb_contDiff_harmonic_of_local hB hU_open Ev hEv_meas_U hloc_U hy
  -- `H_R` is `C^2` harmonic on `U_ε` and continuous on `g '' K_ε`!
  have hHR_harm : ∀ y ∈ U_ε,
      let v : ℝ × ℝ → ℝ := fun p => H_R ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
      ContDiffAt ℝ 2 v (y.re, y.im) ∧
      deriv (fun x => deriv (fun x' => v (x', y.im)) x) y.re +
        deriv (fun t => deriv (fun t' => v (y.re, t')) t) y.im = 0 := by
    intro y hy
    let Φ : ℂ → ℂ := fun w => ((2 / Real.pi : ℝ) : ℂ) * Complex.log (mobiusH (gInv w / (R : ℂ)))
    have hΦ_diff : DifferentiableOn ℂ Φ U_ε := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hw
      have hzU : z ∈ UHP := hD_sub hz
      have hgwV : g z ∈ V := hbij.mapsTo hzU
      have hdiv_im : 0 < (z / (R : ℂ)).im := by
        rw [Complex.div_ofReal_im]; exact div_pos hzU hR_pos
      have hdiv_ne1 : z / (R : ℂ) ≠ 1 := fun h => by
        rw [h, Complex.one_im] at hdiv_im; exact lt_irrefl 0 hdiv_im
      have h1 : DifferentiableAt ℂ (fun u => gInv u / (R : ℂ)) (g z) :=
        (hdiff_inv.differentiableAt (hV.mem_nhds hgwV)).div_const (R : ℂ)
      have h2 : DifferentiableAt ℂ mobiusH (gInv (g z) / (R : ℂ)) := by
        rw [hleft z hzU]
        exact (differentiableAt_const (1 : ℂ) |>.add differentiableAt_id).div
          (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id) (sub_ne_zero.mpr hdiv_ne1.symm)
      have h3 : DifferentiableAt ℂ Complex.log (mobiusH (gInv (g z) / (R : ℂ))) := by
        rw [hleft z hzU]
        exact Complex.differentiableAt_log (mobiusH_mem_slitPlane hdiv_im)
      exact ((h3.comp (g z) (h2.comp (g z) h1)).const_mul _).differentiableWithinAt
    have hΦ_im : ∀ w ∈ U_ε, (Φ w).im = H_R w := fun w _ => by
      dsimp only [Φ, H_R, hPlus]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]
    have hharm := holo_im_contDiff_harmonic hU_open hΦ_diff hy
    -- Local equality of `v` and `(Φ ·).im` around `(y.re, y.im)`!
    have hev_v : (fun p : ℝ × ℝ => H_R ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =ᶠ[𝓝 (y.re, y.im)]
        fun p : ℝ × ℝ => (Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).im := by
      have hcont_p : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
      have hmem : (y.re : ℂ) + (y.im : ℂ) * Complex.I ∈ U_ε := by rwa [Complex.re_add_im]
      filter_upwards [hcont_p.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hmem)] with p hp
      exact (hΦ_im _ hp).symm
    have hcont_x : Continuous (fun x : ℝ => (x : ℂ) + (y.im : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have hcont_y : Continuous (fun t : ℝ => (y.re : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hmem_xy : (y.re : ℂ) + (y.im : ℂ) * Complex.I ∈ U_ε := by rwa [Complex.re_add_im]
    have hev_dx : (fun x : ℝ => deriv (fun x' : ℝ => H_R ((x' : ℂ) + (y.im : ℂ) * Complex.I)) x) =ᶠ[𝓝 y.re]
        fun x : ℝ => deriv (fun x' : ℝ => (Φ ((x' : ℂ) + (y.im : ℂ) * Complex.I)).im) x := by
      filter_upwards [hcont_x.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hmem_xy)] with x hx
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hcont_x.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hx)] with x' hx'
      exact (hΦ_im _ hx').symm
    have hev_dy : (fun t : ℝ => deriv (fun t' : ℝ => H_R ((y.re : ℂ) + (t' : ℂ) * Complex.I)) t) =ᶠ[𝓝 y.im]
        fun t : ℝ => deriv (fun t' : ℝ => (Φ ((y.re : ℂ) + (t' : ℂ) * Complex.I)).im) t := by
      filter_upwards [hcont_y.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hmem_xy)] with t ht
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hcont_y.continuousAt.preimage_mem_nhds (hU_open.mem_nhds ht)] with t' ht'
      exact (hΦ_im _ ht').symm
    refine ⟨hharm.1.congr_of_eventuallyEq hev_v, ?_⟩
    rw [hev_dx.deriv_eq, hev_dy.deriv_eq]
    exact hharm.2
  have hHR_cont : ContinuousOn H_R (g '' K_ε) := by
    have hgK_sub_V : g '' K_ε ⊆ V := by rintro _ ⟨z, hz, rfl⟩; exact hbij.mapsTo (hK_sub hz)
    refine continuousOn_hPlus.comp ((hcont_inv.mono hgK_sub_V).div_const (R : ℂ)) ?_
    rintro _ ⟨z, hz, rfl⟩
    change gInv (g z) / (R : ℂ) ∈ {w : ℂ | ‖w‖ ≤ 1 ∧ 0 < w.im}
    rw [hleft z (hK_sub hz)]
    refine ⟨?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, div_le_one hR_pos]
      exact hz.1
    · rw [Complex.div_ofReal_im]; exact div_pos (hε.trans_le hz.2) hR_pos
  -- Boundary vanishing of `u` at every bottom boundary point `y_b = g z_b` (`‖z_b‖ < R ∧ z_b.im = ε`)!
  obtain ⟨c₀, hc₀_pos, hc₀_lt1, hscale⟩ := exitProb_scale_decay hB
  have hu_tendsto_zero : ∀ y_b ∈ g '' {z : ℂ | ‖z‖ < R ∧ z.im = ε},
      Tendsto u (𝓝[U_ε] y_b) (𝓝 0) := by
    rintro _ ⟨z_b, ⟨hzb_lt, hzb_im⟩, rfl⟩
    have hzb_UHP : z_b ∈ UHP := by change 0 < z_b.im; linarith
    have hyb_V : g z_b ∈ V := hbij.mapsTo hzb_UHP
    have hc_ne : deriv g z_b ≠ 0 := holo_deriv_ne_zero_of_injOn isOpen_UHP hg hbij.injOn hzb_UHP
    set c : ℂ := deriv g z_b
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    -- Use `HasStrictDerivAt gInv c⁻¹ (g z_b)` to build small exterior balls in `{Im z < ε}`!
    have hgInv_hd : HasDerivAt gInv c⁻¹ (g z_b) := by
      have := (hdiff_inv.differentiableAt (hV.mem_nhds hyb_V)).hasDerivAt
      rwa [hderiv_inv (g z_b) hyb_V, hleft z_b hzb_UHP] at this
    have hopen_ltR : IsOpen (g '' {z : ℂ | z ∈ UHP ∧ ‖z‖ < R}) :=
      holo_isOpen_image isOpen_UHP (isOpen_UHP.inter (isOpen_lt continuous_norm continuous_const))
        (fun z hz => hz.1) hg hbij.injOn
    have hyb_ltR : g z_b ∈ g '' {z : ℂ | z ∈ UHP ∧ ‖z‖ < R} := ⟨z_b, ⟨hzb_UHP, hzb_lt⟩, rfl⟩
    have hlittle := (hasDerivAt_iff_isLittleO.mp hgInv_hd).bound (by positivity : (0 : ℝ) < 1 / (8 * ‖c‖))
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.eventually_nhds_iff.mp
      (hlittle.and (hopen_ltR.mem_nhds hyb_ltR))
    -- Direction pointing downward in `UHP`: `dir := -I * c / ‖c‖` (`‖dir‖ = 1`, `c⁻¹ * dir = -I / ‖c‖`)!
    set dir : ℂ := -Complex.I * c / (‖c‖ : ℂ)
    have hdir_norm : ‖dir‖ = 1 := by
      dsimp only [dir]
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, div_self hc_pos.ne']
    have hexterior : ∀ s : ℝ, 0 < s → 3 * s < ρ₀ →
        ∀ w ∈ Metric.ball (g z_b + ((2 * s : ℝ) : ℂ) * dir) (s / 4), w ∉ G_ε := by
      intro s hs hsρ w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hdist_yb : ‖w - g z_b‖ < (9 / 4 : ℝ) * s := by
        have htri : ‖w - g z_b‖ ≤ ‖w - (g z_b + ((2 * s : ℝ) : ℂ) * dir)‖ + ‖((2 * s : ℝ) : ℂ) * dir‖ := by
          calc ‖w - g z_b‖ = ‖(w - (g z_b + ((2 * s : ℝ) : ℂ) * dir)) + ((2 * s : ℝ) : ℂ) * dir‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hdir_norm, mul_one] at htri
        linarith
      have hw_ρ : dist w (g z_b) < ρ₀ := by rw [dist_eq_norm]; linarith
      have hbound := (hρ₀_ball hw_ρ).1
      have hw_ltR := (hρ₀_ball hw_ρ).2
      rw [hleft z_b hzb_UHP] at hbound
      have hlin_im : (c⁻¹ * (w - g z_b)).im < -(7 / 4 : ℝ) * s / ‖c‖ := by
        have hdecomp : c⁻¹ * (w - g z_b) =
            c⁻¹ * (w - (g z_b + ((2 * s : ℝ) : ℂ) * dir)) - ((2 * s / ‖c‖ : ℝ) : ℂ) * Complex.I := by
          dsimp only [dir]
          have h1 : c⁻¹ * (((2 * s : ℝ) : ℂ) * (-Complex.I * c / (‖c‖ : ℂ))) =
              -((2 * s / ‖c‖ : ℝ) : ℂ) * Complex.I := by
            push_cast; field_simp [hc_ne, Complex.ofReal_ne_zero.mpr hc_pos.ne']
          linear_combination h1
        have him_rhs : (c⁻¹ * (w - (g z_b + ((2 * s : ℝ) : ℂ) * dir)) -
            ((2 * s / ‖c‖ : ℝ) : ℂ) * Complex.I).im =
            (c⁻¹ * (w - (g z_b + ((2 * s : ℝ) : ℂ) * dir))).im - 2 * s / ‖c‖ := by
          have h2 : (((2 * s / ‖c‖ : ℝ) : ℂ) * Complex.I).im = 2 * s / ‖c‖ := by simp
          rw [Complex.sub_im, h2]
        rw [hdecomp, him_rhs]
        have h1 : (c⁻¹ * (w - (g z_b + ((2 * s : ℝ) : ℂ) * dir))).im < (s / 4) / ‖c‖ := by
          calc (c⁻¹ * (w - (g z_b + ((2 * s : ℝ) : ℂ) * dir))).im
              ≤ ‖c⁻¹ * (w - (g z_b + ((2 * s : ℝ) : ℂ) * dir))‖ := Complex.im_le_norm _
            _ = ‖w - (g z_b + ((2 * s : ℝ) : ℂ) * dir)‖ / ‖c‖ := by rw [norm_mul, norm_inv, div_eq_inv_mul]
            _ < (s / 4) / ‖c‖ := div_lt_div_of_pos_right hw hc_pos
        linarith [show -(7 / 4 : ℝ) * s / ‖c‖ = (s / 4) / ‖c‖ - 2 * s / ‖c‖ by ring]
      have herr_im : (gInv w - z_b - c⁻¹ * (w - g z_b)).im ≤ (9 / 32 : ℝ) * s / ‖c‖ := by
        calc (gInv w - z_b - c⁻¹ * (w - g z_b)).im
            ≤ ‖gInv w - z_b - c⁻¹ * (w - g z_b)‖ := Complex.im_le_norm _
          _ ≤ 1 / (8 * ‖c‖) * ‖w - g z_b‖ := by simpa only [smul_eq_mul, mul_comm c⁻¹] using hbound
          _ ≤ 1 / (8 * ‖c‖) * ((9 / 4 : ℝ) * s) := mul_le_mul_of_nonneg_left hdist_yb.le (by positivity)
          _ = (9 / 32 : ℝ) * s / ‖c‖ := by ring
      have hgInv_im_lt : (gInv w).im < ε := by
        have hsub : (gInv w).im - z_b.im - (c⁻¹ * (w - g z_b)).im =
            (gInv w - z_b - c⁻¹ * (w - g z_b)).im := by simp
        have hpos_diff : 0 < (47 / 32 : ℝ) * s / ‖c‖ := by positivity
        have halg : -(7 / 4 : ℝ) * s / ‖c‖ + (9 / 32 : ℝ) * s / ‖c‖ = -((47 / 32 : ℝ) * s / ‖c‖) := by ring
        linarith
      rintro ⟨z, hz_im, rfl⟩
      rw [hleft z (hG_sub_UHP hz_im)] at hgInv_im_lt
      have hzim : ε < z.im := hz_im
      linarith
    -- Now use `exitProb_scale_decay` to prove `Tendsto u (𝓝[U_ε] (g z_b)) (𝓝 0)`!
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have hpow_lim : Tendsto (fun M : ℕ => (1 - c₀) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow_lim δ hδ)
    have hM_le : (1 - c₀) ^ M < δ := by
      have := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) M)] at this
      exact this
    set r₀ : ℝ := ρ₀ / (4 * (8 : ℝ) ^ M)
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
    refine ⟨r₀, hr₀_pos, fun y _ hy_dist => ?_⟩
    have hu_nn : 0 ≤ u y := MeasureTheory.measureReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nn]
    have h8M_lt : (8 : ℝ) ^ M * r₀ < ρ₀ := by
      dsimp only [r₀]
      have h8pos : (0 : ℝ) < (8 : ℝ) ^ M := by positivity
      have : (8 : ℝ) ^ M * (ρ₀ / (4 * (8 : ℝ) ^ M)) = ρ₀ / 4 := by field_simp [h8pos.ne']
      linarith
    have hball_ltR : Metric.ball (g z_b) ((8 : ℝ) ^ M * r₀) ⊆ g '' {z : ℂ | z ∈ UHP ∧ ‖z‖ < R} :=
      fun w hw => (hρ₀_ball ((Metric.mem_ball.mp hw).trans h8M_lt)).2
    have hball_disj_T : Disjoint (Metric.ball (g z_b) ((8 : ℝ) ^ M * r₀)) T_ε := by
      rw [Set.disjoint_left]
      intro w hw ⟨z₂, hz₂, heq⟩
      obtain ⟨z₁, ⟨hz₁U, hz₁lt⟩, hgw⟩ := hball_ltR hw
      have hzeq : z₁ = z₂ := hbij.injOn hz₁U (hT_sub_UHP hz₂) (hgw.trans heq.symm)
      subst hzeq; linarith [hz₂.1]
    have hdec := hscale M (g z_b) r₀ hr₀_pos
      (fun k => g z_b + ((2 * ((8 : ℝ) ^ k * r₀) : ℝ) : ℂ) * dir)
      (fun k _ => by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          hdir_norm, mul_one, abs_of_pos (by positivity)]
        linarith [show (0 : ℝ) < (8 : ℝ) ^ k * r₀ by positivity])
      Ev
      ((Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter hEv_meas_all)
      (fun k hk z hz f hhit hstay hEvz => by
        -- Path hits exterior ball at time `t_k = (8^k * r₀)^2`, staying inside `ball (g z_b) (7 * 8^k * r₀) ⊆ V \ T_ε`!
        obtain ⟨q, hq, hG_q, hT_q⟩ := hEvz
        have h8k_le : (8 : ℝ) ^ (k + 1) ≤ (8 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hk
        have h7_le : 7 * ((8 : ℝ) ^ k * r₀) ≤ (8 : ℝ) ^ M * r₀ := by
          have h8k_pos : (0 : ℝ) < (8 : ℝ) ^ k := by positivity
          have h1 : 7 * (8 : ℝ) ^ k ≤ (8 : ℝ) ^ (k + 1) := by rw [pow_succ']; linarith
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h1.trans h8k_le) hr₀_pos.le
        have h3_lt : 3 * ((8 : ℝ) ^ k * r₀) < ρ₀ := by linarith
        have hnotG : z + X f (((8 : ℝ) ^ k * r₀) ^ 2) ∉ G_ε :=
          hexterior ((8 : ℝ) ^ k * r₀) (by positivity) h3_lt _ (by rw [Metric.mem_ball, dist_eq_norm]; exact hhit)
        by_cases hq_le : (q : ℝ) ≤ ((8 : ℝ) ^ k * r₀) ^ 2
        · have hmem_ball : z + X f (q : ℝ) ∈ Metric.ball (g z_b) ((8 : ℝ) ^ M * r₀) :=
            Metric.mem_ball.mpr ((hstay (q : ℝ) ⟨hq, hq_le⟩).trans_le h7_le)
          exact Set.disjoint_left.mp hball_disj_T hmem_ball hT_q
        · push Not at hq_le
          exact hnotG (hG_q (((8 : ℝ) ^ k * r₀) ^ 2) ⟨by positivity, hq_le.le⟩))
      (fun z _ t₀ f hstay hEvz => by
        have hstay_b : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), z + X f s ∈ Metric.ball (g z_b) ((8 : ℝ) ^ M * r₀) :=
          fun s hs => Metric.mem_ball.mpr (hstay s hs)
        -- If `f ∈ Ev z` and stays in `ball (g z_b) (8^M r₀)` (disjoint from `T_ε`), then `q > t₀`!
        obtain ⟨q, hq, hG_q, hT_q⟩ := hEvz
        have ht0_lt_q : (t₀ : ℝ) < (q : ℝ) := by
          by_contra hle; push Not at hle
          exact Set.disjoint_left.mp hball_disj_T (hstay_b (q : ℝ) ⟨hq, hle⟩) hT_q
        have hcont : Continuous (fun s : ℝ => z + X f s) := continuous_const.add (continuous_X f)
        obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
          (hcont.continuousAt.preimage_mem_nhds (hT_open.mem_nhds hT_q))
        set a₁ : ℝ := max 0 ((q : ℝ) - (t₀ : ℝ) - δ₁ / 2)
        have ha₁_lt : a₁ < (q : ℝ) - (t₀ : ℝ) := max_lt (by linarith) (by linarith)
        obtain ⟨q', hq'_lo, hq'_hi⟩ := exists_rat_btwn ha₁_lt
        have hq'_nn : 0 ≤ (q' : ℝ) := (le_max_left 0 _).trans hq'_lo.le
        refine ⟨q', hq'_nn, ?_, ?_⟩
        · intro u hu
          rw [X_shiftMap2 t₀ f hu.1]
          have ht0_nn : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.2
          have hadd : z + X f t₀ + (X f ((t₀ : ℝ) + u) - X f t₀) = z + X f ((t₀ : ℝ) + u) := by ring
          rw [hadd]
          exact hG_q ((t₀ : ℝ) + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · rw [X_shiftMap2 t₀ f hq'_nn]
          have hadd : z + X f t₀ + (X f ((t₀ : ℝ) + (q' : ℝ)) - X f t₀) = z + X f ((t₀ : ℝ) + (q' : ℝ)) := by ring
          rw [hadd]
          have hdist : dist ((t₀ : ℝ) + (q' : ℝ)) (q : ℝ) < δ₁ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : (q : ℝ) - (t₀ : ℝ) - δ₁ / 2 < (q' : ℝ) := (le_max_right 0 _).trans_lt hq'_lo
            constructor <;> linarith
          exact hball₁ hdist)
      y (Metric.mem_ball.mpr hy_dist)
    exact hdec.trans_lt hM_le
  -- 2D Harmonic Maximum Principle on `U_ε`: bound `‖y‖` on compact `closure U_ε`, then add `η * (‖y‖^2 - M_sq)`!
  obtain ⟨R_bd, hR_bd⟩ := hclU_comp.isBounded.subset_closedBall (0 : ℂ)
  set M_sq : ℝ := R_bd ^ 2 + 1
  have hM_sq_pos : 0 < M_sq := by dsimp [M_sq]; positivity
  have hnorm_sq_le : ∀ y ∈ U_ε, ‖y‖ ^ 2 ≤ M_sq := fun y hy => by
    have h1 : ‖y‖ ≤ R_bd := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_bd (subset_closure hy)
    have hR_nn : 0 ≤ R_bd := (norm_nonneg y).trans h1
    dsimp only [M_sq]
    nlinarith [norm_nonneg y]
  suffices hη_all : ∀ η : ℝ, 0 < η → u y₀ ≤ H_R y₀ + η * M_sq by
    by_contra hgt; push Not at hgt
    set η : ℝ := (u y₀ - H_R y₀) / (2 * M_sq)
    have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
    have hle := hη_all η hη_pos
    have hbound : η * M_sq < u y₀ - H_R y₀ := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  intro η hη
  let W : ℂ → ℝ := fun y => u y - H_R y + η * (‖y‖ ^ 2 - M_sq)
  have hW_bdd : BddAbove (W '' U_ε) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hsq_le := hnorm_sq_le y hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hu1 : u (g z) ≤ 1 := probReal_le_one
    have hHR_nn : 0 ≤ H_R (g z) := by
      dsimp only [H_R]
      rw [hleft z (hD_sub hz)]
      refine (hPlus_nonneg_le_one ?_ ?_).1
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, div_le_one hR_pos]
        exact hz.1.le
      · rw [Complex.div_ofReal_im]; exact div_pos (hD_sub hz) hR_pos
    have hterm_np : η * (‖g z‖ ^ 2 - M_sq) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le (by linarith)
    dsimp only [W]; linarith
  set M_sup : ℝ := sSup (W '' U_ε)
  have hW_le_M : W y₀ ≤ M_sup := le_csSup hW_bdd ⟨y₀, hy₀, rfl⟩
  suffices hM_nonpos : M_sup ≤ 0 by
    dsimp only [W] at hW_le_M
    nlinarith [sq_nonneg ‖y₀‖]
  by_contra hM_pos; push Not at hM_pos
  -- Pick a maximizing sequence `y_n ∈ U_ε` with `W (y_n) → M_sup` and extract a convergent subsequence!
  have hseq : ∀ n : ℕ, ∃ y ∈ U_ε, M_sup - 1 / ((n : ℝ) + 1) < W y := fun n => by
    have hlt : M_sup - 1 / ((n : ℝ) + 1) < sSup (W '' U_ε) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨y, hy, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup (⟨W y₀, ⟨y₀, hy₀, rfl⟩⟩ : (W '' U_ε).Nonempty) hlt
    exact ⟨y, hy, hgt⟩
  choose ys hys_mem hys_gt using hseq
  obtain ⟨y_star, hy_star_cl, φ, hφ_mono, hφ_tend⟩ :=
    hclU_comp.tendsto_subseq (fun n => subset_closure (hys_mem n))
  have hW_tend : Tendsto (fun k => W (ys (φ k))) atTop (𝓝 M_sup) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ => M_sup - 1 / (((φ k : ℕ) : ℝ) + 1)) (h := fun _ => M_sup) ?_ tendsto_const_nhds
      (fun k => (hys_gt (φ k)).le) (fun k => le_csSup hW_bdd ⟨ys (φ k), hys_mem (φ k), rfl⟩)
    have h1 : Tendsto (fun n : ℕ => M_sup - 1 / ((n : ℝ) + 1)) atTop (𝓝 (M_sup - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    exact h1.comp hφ_mono.tendsto_atTop
  by_cases hy_in_U : y_star ∈ U_ε
  · -- Case 1: Interior maximum at `y_star ∈ U_ε` ⇒ contradiction with `ΔW(y_star) = +4η > 0`!
    have hW_cont_at : ContinuousAt W y_star := by
      have h1 : ContinuousAt u y_star := hu_cont.continuousAt (hU_open.mem_nhds hy_in_U)
      have h2 : ContinuousAt H_R y_star :=
        (hHR_cont.mono hU_sub_gK).continuousAt (hU_open.mem_nhds hy_in_U)
      have h3 : ContinuousAt (fun y : ℂ => η * (‖y‖ ^ 2 - M_sq)) y_star :=
        continuousAt_const.mul ((continuous_norm.continuousAt.pow 2).sub continuousAt_const)
      exact (h1.sub h2).add h3
    have hWy_star : W y_star = M_sup :=
      tendsto_nhds_unique (hW_cont_at.tendsto.comp hφ_tend) hW_tend
    let w2 : ℝ × ℝ → ℝ := fun p => W ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    have hw2_max : IsLocalMax w2 (y_star.re, y_star.im) := by
      have hcont_p : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
      have hmem_p : (y_star.re : ℂ) + (y_star.im : ℂ) * Complex.I ∈ U_ε := by rwa [Complex.re_add_im]
      filter_upwards [hcont_p.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hmem_p)] with p hp
      dsimp only [w2]
      rw [Complex.re_add_im, hWy_star]
      exact le_csSup hW_bdd ⟨_, hp, rfl⟩
    -- Compute `w2_xx + w2_yy = +4 * η > 0` vs `w2_xx ≤ 0` and `w2_yy ≤ 0`!
    let u2 : ℝ × ℝ → ℝ := fun p => u ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    let h2 : ℝ × ℝ → ℝ := fun p => H_R ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    let q2 : ℝ × ℝ → ℝ := fun p => η * (p.1 ^ 2 + p.2 ^ 2 - M_sq)
    have hw2_eq : w2 = fun p => u2 p - h2 p + q2 p := by
      ext p; dsimp only [w2, W, u2, h2, q2]
      have hnsq : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [hnsq]
    have hu2_c2 := (hu_harm y_star hy_in_U).1
    have hh2_c2 := (hHR_harm y_star hy_in_U).1
    have hq2_c2 : ContDiffAt ℝ 2 q2 (y_star.re, y_star.im) :=
      contDiffAt_const.mul (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sub contDiffAt_const)
    have hw2_c2 : ContDiffAt ℝ 2 w2 (y_star.re, y_star.im) := by
      rw [hw2_eq]; exact (hu2_c2.sub hh2_c2).add hq2_c2
    have hcd_x : ContDiffAt ℝ 2 (fun x : ℝ => (x, y_star.im)) y_star.re :=
      contDiffAt_id.prodMk contDiffAt_const
    have hcd_y : ContDiffAt ℝ 2 (fun t : ℝ => (y_star.re, t)) y_star.im :=
      contDiffAt_const.prodMk contDiffAt_id
    have hxx_le : deriv (fun x => deriv (fun x' => w2 (x', y_star.im)) x) y_star.re ≤ 0 := by
      refine second_deriv_nonpos_of_isLocalMax ?_ ?_
      · exact ContDiffAt.comp (g := w2) y_star.re hw2_c2 hcd_x
      · exact hw2_max.comp_of_tendsto (g := fun x : ℝ => (x, y_star.im)) hcd_x.continuousAt.tendsto
    have hyy_le : deriv (fun t => deriv (fun t' => w2 (y_star.re, t')) t) y_star.im ≤ 0 := by
      refine second_deriv_nonpos_of_isLocalMax ?_ ?_
      · exact ContDiffAt.comp (g := w2) y_star.im hw2_c2 hcd_y
      · exact hw2_max.comp_of_tendsto (g := fun t : ℝ => (y_star.re, t)) hcd_y.continuousAt.tendsto
    -- Compute `w2_xx` and `w2_yy` as sums of derivatives of `u2, h2, q2`!
    have hsum_xx : deriv (fun x => deriv (fun x' => w2 (x', y_star.im)) x) y_star.re =
        deriv (fun x => deriv (fun x' => u2 (x', y_star.im)) x) y_star.re -
        deriv (fun x => deriv (fun x' => h2 (x', y_star.im)) x) y_star.re + 2 * η := by
      have hu_x : ContDiffAt ℝ 2 (fun x => u2 (x, y_star.im)) y_star.re :=
        ContDiffAt.comp (g := u2) y_star.re hu2_c2 hcd_x
      have hh_x : ContDiffAt ℝ 2 (fun x => h2 (x, y_star.im)) y_star.re :=
        ContDiffAt.comp (g := h2) y_star.re hh2_c2 hcd_x
      have hev1 : (fun x => deriv (fun x' => w2 (x', y_star.im)) x) =ᶠ[𝓝 y_star.re]
          fun x => deriv (fun x' => u2 (x', y_star.im)) x -
            deriv (fun x' => h2 (x', y_star.im)) x + (2 * η * x) := by
        filter_upwards [(hu_x.eventually (by simp)).and (hh_x.eventually (by simp))] with x hx
        have hd1 := (hx.1.differentiableAt (by norm_num)).hasDerivAt
        have hd2 := (hx.2.differentiableAt (by norm_num)).hasDerivAt
        have hd3 : HasDerivAt (fun x' : ℝ => q2 (x', y_star.im)) (2 * η * x) x := by
          dsimp only [q2]
          have := ((((hasDerivAt_pow 2 x).add_const (y_star.im ^ 2)).sub_const M_sq).const_mul η)
          refine this.congr_deriv ?_; simp [pow_one]; ring
        have hfn : (fun x' => w2 (x', y_star.im)) =
            fun x' => u2 (x', y_star.im) - h2 (x', y_star.im) + q2 (x', y_star.im) := by
          ext x'; rw [hw2_eq]
        rw [hfn]; exact ((hd1.sub hd2).add hd3).deriv
      rw [hev1.deriv_eq]
      have hd1' := ((hu_x.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      have hd2' := ((hh_x.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      have hd3' : HasDerivAt (fun x : ℝ => 2 * η * x) (2 * η) y_star.re :=
        ((hasDerivAt_id y_star.re).const_mul (2 * η)).congr_deriv (by ring)
      exact ((hd1'.sub hd2').add hd3').deriv
    have hsum_yy : deriv (fun t => deriv (fun t' => w2 (y_star.re, t')) t) y_star.im =
        deriv (fun t => deriv (fun t' => u2 (y_star.re, t')) t) y_star.im -
        deriv (fun t => deriv (fun t' => h2 (y_star.re, t')) t) y_star.im + 2 * η := by
      have hu_y : ContDiffAt ℝ 2 (fun t => u2 (y_star.re, t)) y_star.im :=
        ContDiffAt.comp (g := u2) y_star.im hu2_c2 hcd_y
      have hh_y : ContDiffAt ℝ 2 (fun t => h2 (y_star.re, t)) y_star.im :=
        ContDiffAt.comp (g := h2) y_star.im hh2_c2 hcd_y
      have hev1 : (fun t => deriv (fun t' => w2 (y_star.re, t')) t) =ᶠ[𝓝 y_star.im]
          fun t => deriv (fun t' => u2 (y_star.re, t')) t -
            deriv (fun t' => h2 (y_star.re, t')) t + (2 * η * t) := by
        filter_upwards [(hu_y.eventually (by simp)).and (hh_y.eventually (by simp))] with t ht
        have hd1 := (ht.1.differentiableAt (by norm_num)).hasDerivAt
        have hd2 := (ht.2.differentiableAt (by norm_num)).hasDerivAt
        have hd3 : HasDerivAt (fun t' : ℝ => q2 (y_star.re, t')) (2 * η * t) t := by
          dsimp only [q2]
          have := ((((hasDerivAt_const t (y_star.re ^ 2)).add (hasDerivAt_pow 2 t)).sub_const M_sq).const_mul η)
          refine this.congr_deriv ?_; simp [pow_one]; ring
        have hfn : (fun t' => w2 (y_star.re, t')) =
            fun t' => u2 (y_star.re, t') - h2 (y_star.re, t') + q2 (y_star.re, t') := by
          ext t'; rw [hw2_eq]
        rw [hfn]; exact ((hd1.sub hd2).add hd3).deriv
      rw [hev1.deriv_eq]
      have hd1' := ((hu_y.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      have hd2' := ((hh_y.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      have hd3' : HasDerivAt (fun t : ℝ => 2 * η * t) (2 * η) y_star.im :=
        ((hasDerivAt_id y_star.im).const_mul (2 * η)).congr_deriv (by ring)
      exact ((hd1'.sub hd2').add hd3').deriv
    have hu_lap := (hu_harm y_star hy_in_U).2
    have hh_lap := (hHR_harm y_star hy_in_U).2
    dsimp only [u2, h2] at hsum_xx hsum_yy
    dsimp only at hu_lap hh_lap
    have hcomb : deriv (fun x => deriv (fun x' => w2 (x', y_star.im)) x) y_star.re +
        deriv (fun t => deriv (fun t' => w2 (y_star.re, t')) t) y_star.im ≤ 0 := by linarith
    rw [hsum_xx, hsum_yy] at hcomb
    have hrearr : ∀ a b c d : ℝ,
        (a - b + 2 * η) + (c - d + 2 * η) = (a + c) - (b + d) + 4 * η := fun _ _ _ _ => by ring
    rw [hrearr, hu_lap, hh_lap] at hcomb
    linarith
  · -- Case 2: Boundary point `y_star ∈ closure U_ε \ U_ε` ⇒ either `‖z*‖ = R` or (`‖z*‖ < R ∧ z*.im = ε`)!
    obtain ⟨z_star, ⟨hzs_le, hzs_ge⟩, rfl⟩ := hclU_sub hy_star_cl
    have hzs_notD : ¬ (‖z_star‖ < R ∧ ε < z_star.im) := fun h => hy_in_U ⟨z_star, h, rfl⟩
    by_cases hnorm_eq : ‖z_star‖ = R
    · -- Top arc: `H_R (g z_star) = 1`, `u ≤ 1` ⇒ `M_sup ≤ 0`!
      have hHR_lim : Tendsto (fun k => H_R (ys (φ k))) atTop (𝓝 (H_R (g z_star))) := by
        have h1 : Tendsto (fun k => ys (φ k)) atTop (𝓝[g '' K_ε] (g z_star)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
            (Eventually.of_forall fun k => hU_sub_gK (hys_mem (φ k)))
        exact (hHR_cont (g z_star) ⟨z_star, ⟨hzs_le, hzs_ge⟩, rfl⟩).tendsto.comp h1
      have hHR_val : H_R (g z_star) = 1 := by
        dsimp only [H_R]
        rw [hleft z_star (hK_sub ⟨hzs_le, hzs_ge⟩)]
        refine hPlus_eq_one_of_norm_eq_one ?_ ?_
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, hnorm_eq, div_self hR_pos.ne']
        · rw [Complex.div_ofReal_im]; exact div_pos (hε.trans_le hzs_ge) hR_pos
      have hle_seq : ∀ k : ℕ, W (ys (φ k)) ≤ 1 - H_R (ys (φ k)) := fun k => by
        dsimp only [W]
        have hu1 : u (ys (φ k)) ≤ 1 := probReal_le_one
        have hsq : η * (‖ys (φ k)‖ ^ 2 - M_sq) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hη.le (by linarith [hnorm_sq_le _ (hys_mem (φ k))])
        linarith
      have hlim_rhs : Tendsto (fun k => 1 - H_R (ys (φ k))) atTop (𝓝 (1 - 1)) := by
        rw [← hHR_val]; exact tendsto_const_nhds.sub hHR_lim
      rw [sub_self] at hlim_rhs
      have hM_le0 : M_sup ≤ 0 := le_of_tendsto_of_tendsto hW_tend hlim_rhs (Eventually.of_forall hle_seq)
      linarith
    · -- Bottom segment: `‖z_star‖ < R` and `z_star.im = ε`, so `u → 0` and `H_R ≥ 0` ⇒ `M_sup ≤ 0`!
      have hzs_lt : ‖z_star‖ < R := lt_of_le_of_ne hzs_le hnorm_eq
      have hzs_im : z_star.im = ε := by
        by_contra hne; exact hzs_notD ⟨hzs_lt, lt_of_le_of_ne hzs_ge (Ne.symm hne)⟩
      have hu_lim : Tendsto (fun k => u (ys (φ k))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => ys (φ k)) atTop (𝓝[U_ε] (g z_star)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
            (Eventually.of_forall fun k => hys_mem (φ k))
        exact (hu_tendsto_zero (g z_star) ⟨z_star, ⟨hzs_lt, hzs_im⟩, rfl⟩).comp h1
      have hle_seq : ∀ k : ℕ, W (ys (φ k)) ≤ u (ys (φ k)) := fun k => by
        dsimp only [W]
        have hsq : η * (‖ys (φ k)‖ ^ 2 - M_sq) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hη.le (by linarith [hnorm_sq_le _ (hys_mem (φ k))])
        obtain ⟨z, hz, hy_eq⟩ := hys_mem (φ k)
        have hHR_nn : 0 ≤ H_R (ys (φ k)) := by
          rw [← hy_eq]; dsimp only [H_R]
          rw [hleft z (hD_sub hz)]
          refine (hPlus_nonneg_le_one ?_ ?_).1
          · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, div_le_one hR_pos]
            exact hz.1.le
          · rw [Complex.div_ofReal_im]; exact div_pos (hD_sub hz) hR_pos
        linarith
      have hM_le0 : M_sup ≤ 0 := le_of_tendsto_of_tendsto hW_tend hu_lim (Eventually.of_forall hle_seq)
      linarith

/-- Outward half-plane harmonic exit bound:
starting at `y ∈ V` with `‖gInv y‖ < R`, the probability of hitting `{‖gInv w‖ > R}` before exiting `V`
is at most `hPlus (gInv y / R)`. -/
lemma prob_hit_outer_before_exit {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {R : ℝ} (hR : 0 < R) {y : ℂ} (hy : y ∈ V)
    (hy_lt : ‖Function.invFunOn g UHP y‖ < R) :
    (P.prod P) (HitOuterBeforeExit V g R y) ≤
      ENNReal.ofReal (hPlus (Function.invFunOn g UHP y / (R : ℂ))) := by
  let μ := P.prod P
  obtain ⟨hbij_inv, hleft, hright, hcont_inv, _, _⟩ :=
    holo_inv_differentiableOn isOpen_UHP hV hg hbij
  set gInv := Function.invFunOn g UHP
  set z₀ : ℂ := gInv y
  have hz₀_UHP : z₀ ∈ UHP := hbij_inv.mapsTo hy
  have hgz₀ : g z₀ = y := hright y hy
  -- Express `HitOuterBeforeExit V g R y` as an increasing union over `n : ℕ` with `ε_n = min (z₀.im / 2) (R / 2) / (n + 1)`!
  set ε₀ : ℝ := min (z₀.im / 2) (R / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by have : 0 < z₀.im := hz₀_UHP; linarith) (by linarith)
  let Ev_n : ℕ → Set Ω := fun n =>
    HitTargetIn (g '' {z : ℂ | ε₀ / ((n : ℝ) + 1) < z.im})
      (g '' {z : ℂ | R < ‖z‖ ∧ ε₀ / ((n : ℝ) + 1) < z.im}) y
  have hmono : Monotone Ev_n := by
    intro m n hmn f ⟨q, hq, hG, hT⟩
    have hdiv_le : ε₀ / ((n : ℝ) + 1) ≤ ε₀ / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hε₀_pos.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    refine ⟨q, hq, fun s hs => ?_, ?_⟩
    · obtain ⟨z, hz, heq⟩ := hG s hs
      exact ⟨z, hdiv_le.trans_lt hz, heq⟩
    · obtain ⟨z, ⟨hzR, hzim⟩, heq⟩ := hT
      exact ⟨z, ⟨hzR, hdiv_le.trans_lt hzim⟩, heq⟩
  have hunion : HitOuterBeforeExit V g R y = ⋃ n : ℕ, Ev_n n := by
    ext f
    simp only [HitOuterBeforeExit, HitTargetIn, Ev_n, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, hstay, ⟨z_q, ⟨hzqU, hzqR⟩, hzq_eq⟩⟩
      have hcont_im : ContinuousOn (fun s : ℝ => (gInv (y + X f s)).im) (Set.Icc 0 (q : ℝ)) :=
        Complex.continuous_im.comp_continuousOn
          (hcont_inv.comp (continuous_const.add (continuous_X f)).continuousOn hstay)
      obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hq⟩ hcont_im
      have hmin_pos : 0 < (gInv (y + X f s₀)).im := hbij_inv.mapsTo (hstay s₀ hs₀)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hmin_pos hε₀_pos)
      have hε_lt : ε₀ / ((n : ℝ) + 1) < (gInv (y + X f s₀)).im := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_div_iff₀ (by positivity) hε₀_pos).mp hn
        nlinarith
      refine ⟨n, q, hq, fun s hs => ?_, ?_⟩
      · refine ⟨gInv (y + X f s), hε_lt.trans_le (hmin hs), hright _ (hstay s hs)⟩
      · refine ⟨z_q, ⟨hzqR, ?_⟩, hzq_eq⟩
        have hzq_inv : gInv (y + X f (q : ℝ)) = z_q := by rw [← hzq_eq, hleft z_q hzqU]
        rw [← hzq_inv]; exact hε_lt.trans_le (hmin ⟨hq, le_rfl⟩)
    · rintro ⟨n, q, hq, hstay, ⟨z_q, ⟨hzqR, hzq_im⟩, hzq_eq⟩⟩
      have hε_pos : 0 < ε₀ / ((n : ℝ) + 1) := by positivity
      refine ⟨q, hq, fun s hs => ?_, ⟨z_q, ⟨hε_pos.trans hzq_im, hzqR⟩, hzq_eq⟩⟩
      obtain ⟨z, hz, heq⟩ := hstay s hs
      rw [← heq]; exact hbij.mapsTo (hε_pos.trans hz)
  rw [hunion, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  set ε : ℝ := ε₀ / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le_ε₀ : ε ≤ ε₀ := div_le_self hε₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lt_R : ε < R := hε_le_ε₀.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hε_lt_im : ε < z₀.im := hε_le_ε₀.trans_lt ((min_le_left _ _).trans_lt (by have : 0 < z₀.im := hz₀_UHP; linarith))
  have hle_real := prob_hit_outer_trunc hB hV hVne hg hbij hε_pos hε_lt_R
    (y₀ := y) ⟨z₀, ⟨hy_lt, hε_lt_im⟩, hgz₀⟩
  have hfin : μ (Ev_n n) ≠ ⊤ := measure_ne_top μ _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Inward half-plane harmonic exit bound:
starting at `y ∈ V` with `R < ‖gInv y‖`, the probability of hitting `{‖gInv w‖ < R}` before exiting `V`
is at most `hPlus (-R / gInv y)`. -/
lemma prob_hit_inner_before_exit {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {R : ℝ} (hR : 0 < R) {y : ℂ} (hy : y ∈ V)
    (hy_gt : R < ‖Function.invFunOn g UHP y‖) :
    (P.prod P) (HitInnerBeforeExit V g R y) ≤
      ENNReal.ofReal (hPlus (-(R : ℂ) / Function.invFunOn g UHP y)) := by
  obtain ⟨hbij_inv, hleft, hright, _, _, _⟩ :=
    holo_inv_differentiableOn isOpen_UHP hV hg hbij
  -- Apply `prob_hit_outer_before_exit` to `g̃ z := g (-1 / z)` and radius `R⁻¹`!
  let invMap : ℂ → ℂ := fun z => -(1 : ℂ) / z
  have hinv_ne0 : ∀ z ∈ UHP, z ≠ 0 := fun z hz h0 => by
    have him : 0 < z.im := hz; rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
  have hinv_UHP : ∀ z ∈ UHP, invMap z ∈ UHP := fun z hz => by
    change 0 < (-(1 : ℂ) / z).im
    rw [Complex.div_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    have hnsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr (hinv_ne0 z hz)
    have hz' : 0 < z.im := hz
    simp only [neg_zero, zero_mul, neg_mul, one_mul, zero_div, zero_sub, neg_div, neg_neg]
    exact div_pos hz' hnsq
  have hinv_invol : ∀ z ∈ UHP, invMap (invMap z) = z := fun z hz => by
    dsimp only [invMap]; field_simp [hinv_ne0 z hz]
  have hinv_bij : Set.BijOn invMap UHP UHP :=
    ⟨hinv_UHP,
      fun z₁ hz₁ z₂ hz₂ heq => by rw [← hinv_invol z₁ hz₁, ← hinv_invol z₂ hz₂, heq],
      fun z hz => ⟨invMap z, hinv_UHP z hz, hinv_invol z hz⟩⟩
  have hinv_diff : DifferentiableOn ℂ invMap UHP :=
    (differentiableOn_const (-(1 : ℂ))).div differentiableOn_id hinv_ne0
  let gTilde : ℂ → ℂ := g ∘ invMap
  have hgT_diff : DifferentiableOn ℂ gTilde UHP := hg.comp hinv_diff hinv_bij.mapsTo
  have hgT_bij : Set.BijOn gTilde UHP V := hbij.comp hinv_bij
  have hgT_inv : ∀ w ∈ V, Function.invFunOn gTilde UHP w = invMap (Function.invFunOn g UHP w) := by
    intro w hw
    have hzU : Function.invFunOn g UHP w ∈ UHP := hbij_inv.mapsTo hw
    have h1 : gTilde (invMap (Function.invFunOn g UHP w)) = w := by
      dsimp only [gTilde, Function.comp_apply]
      rw [hinv_invol _ hzU, hright w hw]
    have hleft_T := (holo_inv_differentiableOn isOpen_UHP hV hgT_diff hgT_bij).2.1
    calc Function.invFunOn gTilde UHP w
        = Function.invFunOn gTilde UHP (gTilde (invMap (Function.invFunOn g UHP w))) := by rw [h1]
      _ = invMap (Function.invFunOn g UHP w) := hleft_T _ (hinv_UHP _ hzU)
  have hnorm_y : ‖Function.invFunOn gTilde UHP y‖ < R⁻¹ := by
    rw [hgT_inv y hy]
    dsimp only [invMap]
    rw [norm_div, norm_neg, norm_one, one_div]
    exact inv_strictAnti₀ hR hy_gt
  have hbd := prob_hit_outer_before_exit hB hV hVne hgT_diff hgT_bij (inv_pos.mpr hR) hy hnorm_y
  have harg_eq : Function.invFunOn gTilde UHP y / ((R⁻¹ : ℝ) : ℂ) =
      -(R : ℂ) / Function.invFunOn g UHP y := by
    rw [hgT_inv y hy]
    dsimp only [invMap]
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hzy : Function.invFunOn g UHP y ≠ 0 := hinv_ne0 _ (hbij_inv.mapsTo hy)
    push_cast
    field_simp [hRc, hzy]
  have hev_eq : HitInnerBeforeExit V g R y = HitOuterBeforeExit V gTilde R⁻¹ y := by
    ext f
    simp only [HitInnerBeforeExit, HitOuterBeforeExit, HitTargetIn, Set.mem_ofPred_eq]
    refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨z, ⟨hzU, hzlt⟩, hzeq⟩
      refine ⟨invMap z, ⟨hinv_UHP z hzU, ?_⟩, ?_⟩
      · dsimp only [invMap]
        rw [norm_div, norm_neg, norm_one, one_div]
        exact inv_strictAnti₀ (norm_pos_iff.mpr (hinv_ne0 z hzU)) hzlt
      · dsimp only [gTilde, Function.comp_apply]; rw [hinv_invol z hzU]; exact hzeq
    · rintro ⟨z, ⟨hzU, hzgt⟩, hzeq⟩
      refine ⟨invMap z, ⟨hinv_UHP z hzU, ?_⟩, hzeq⟩
      dsimp only [invMap]
      rw [norm_div, norm_neg, norm_one, one_div]
      exact inv_lt_of_inv_lt₀ hR hzgt
  rw [hev_eq, ← harg_eq]
  exact hbd

/-- Clean exponential decay corollary for BOTH outward and inward crossings from any point `y`
satisfying `|log ‖gInv y‖ - p| < 1 / 2` and `(gInv y).im / ‖gInv y‖ < 4 * 2^{-j}`! -/
lemma prob_hit_outer_exp_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {p q : ℤ} (hpq : p + 3 ≤ q) {j : ℕ} {y : ℂ} (hy : y ∈ V)
    (hlog : |Real.log ‖Function.invFunOn g UHP y‖ - (p : ℝ)| < 1 / 2)
    (hsin : (Function.invFunOn g UHP y).im / ‖Function.invFunOn g UHP y‖ < 4 * (2 : ℝ)⁻¹ ^ j) :
    (P.prod P) (HitOuterBeforeExit V g (Real.exp ((q : ℝ) - 1 / 2)) y) ≤
      ENNReal.ofReal (24 * (2 : ℝ)⁻¹ ^ j * Real.exp (-((q - p : ℤ) : ℝ))) := by
  obtain ⟨hbij_inv, _, _, _, _, _⟩ := holo_inv_differentiableOn isOpen_UHP hV hg hbij
  set z : ℂ := Function.invFunOn g UHP y
  have hzU : z ∈ UHP := hbij_inv.mapsTo hy
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h0 => by
    have him : 0 < z.im := hzU; rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him)
  set R : ℝ := Real.exp ((q : ℝ) - 1 / 2)
  have hR_pos : 0 < R := Real.exp_pos _
  have hnorm_lt : ‖z‖ < Real.exp ((p : ℝ) + 1 / 2) := by
    have h1 : Real.log ‖z‖ < (p : ℝ) + 1 / 2 := by linarith [(abs_lt.mp hlog).2]
    rwa [← Real.log_lt_iff_lt_exp hz_pos]
  have hdiv_lt : ‖z‖ / R < Real.exp (1 - ((q - p : ℤ) : ℝ)) := by
    dsimp only [R]
    rw [div_lt_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have hexp : 1 - ((q - p : ℤ) : ℝ) + ((q : ℝ) - 1 / 2) = (p : ℝ) + 1 / 2 := by push_cast; ring
    rwa [hexp]
  have hqp_ge3 : (3 : ℝ) ≤ ((q - p : ℤ) : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ q - p)
  have hdiv_le_half : ‖z / (R : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    have h1 : Real.exp (1 - ((q - p : ℤ) : ℝ)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
      have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h3
      linarith
    linarith
  have hz_lt_R : ‖z‖ < R := by
    have := hdiv_le_half
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, div_le_iff₀ hR_pos] at this
    linarith
  have hbd := prob_hit_outer_before_exit hB hV hVne hg hbij hR_pos hy hz_lt_R
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  have hdiv_im : 0 < (z / (R : ℂ)).im := by rw [Complex.div_ofReal_im]; exact div_pos hzU hR_pos
  have hh := hPlus_le_two_im hdiv_le_half hdiv_im
  rw [Complex.div_ofReal_im] at hh
  have hexp1 : Real.exp (1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hzim : z.im < 4 * (2 : ℝ)⁻¹ ^ j * ‖z‖ := (div_lt_iff₀ hz_pos).mp hsin
  calc hPlus (z / (R : ℂ))
      ≤ 2 * (z.im / R) := hh
    _ ≤ 2 * (4 * (2 : ℝ)⁻¹ ^ j * ‖z‖ / R) := by
        have := div_le_div_of_nonneg_right hzim.le hR_pos.le; linarith
    _ = 8 * (2 : ℝ)⁻¹ ^ j * (‖z‖ / R) := by ring
    _ ≤ 8 * (2 : ℝ)⁻¹ ^ j * Real.exp (1 - ((q - p : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_lt.le (by positivity)
    _ = 8 * (2 : ℝ)⁻¹ ^ j * (Real.exp 1 * Real.exp (-((q - p : ℤ) : ℝ))) := by
        rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ 24 * (2 : ℝ)⁻¹ ^ j * Real.exp (-((q - p : ℤ) : ℝ)) := by
        have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ j * Real.exp (-((q - p : ℤ) : ℝ)) := by positivity
        nlinarith

lemma prob_hit_inner_exp_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {p q : ℤ} (hpq : p + 3 ≤ q) {j : ℕ} {y : ℂ} (hy : y ∈ V)
    (hlog : |Real.log ‖Function.invFunOn g UHP y‖ - (q : ℝ)| < 1 / 2)
    (hsin : (Function.invFunOn g UHP y).im / ‖Function.invFunOn g UHP y‖ < 4 * (2 : ℝ)⁻¹ ^ j) :
    (P.prod P) (HitInnerBeforeExit V g (Real.exp ((p : ℝ) + 1 / 2)) y) ≤
      ENNReal.ofReal (24 * (2 : ℝ)⁻¹ ^ j * Real.exp (-((q - p : ℤ) : ℝ))) := by
  obtain ⟨hbij_inv, _, _, _, _, _⟩ := holo_inv_differentiableOn isOpen_UHP hV hg hbij
  set z : ℂ := Function.invFunOn g UHP y
  have hzU : z ∈ UHP := hbij_inv.mapsTo hy
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h0 => by
    have him : 0 < z.im := hzU; rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him)
  set R : ℝ := Real.exp ((p : ℝ) + 1 / 2)
  have hR_pos : 0 < R := Real.exp_pos _
  have hnorm_gt : Real.exp ((q : ℝ) - 1 / 2) < ‖z‖ := by
    have h1 : (q : ℝ) - 1 / 2 < Real.log ‖z‖ := by linarith [(abs_lt.mp hlog).1]
    rwa [← Real.lt_log_iff_exp_lt hz_pos]
  have hdiv_lt : R / ‖z‖ < Real.exp (1 - ((q - p : ℤ) : ℝ)) := by
    dsimp only [R]
    rw [div_lt_iff₀ hz_pos]
    have h1 : Real.exp ((p : ℝ) + 1 / 2) = Real.exp (1 - ((q - p : ℤ) : ℝ)) * Real.exp ((q : ℝ) - 1 / 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [h1]
    exact mul_lt_mul_of_pos_left hnorm_gt (Real.exp_pos _)
  have hqp_ge3 : (3 : ℝ) ≤ ((q - p : ℤ) : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ q - p)
  have hdiv_le_half : ‖-(R : ℂ) / z‖ ≤ 1 / 2 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    have h1 : Real.exp (1 - ((q - p : ℤ) : ℝ)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
      have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h3
      linarith
    linarith
  have hR_lt_z : R < ‖z‖ := by
    have := hdiv_le_half
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, div_le_iff₀ hz_pos] at this
    linarith
  have hbd := prob_hit_inner_before_exit hB hV hVne hg hbij hR_pos hy hR_lt_z
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  have him_eq : (-(R : ℂ) / z).im = R * z.im / ‖z‖ ^ 2 := by
    rw [Complex.div_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_eq_norm_sq]
    ring
  have him_pos : 0 < (-(R : ℂ) / z).im := by rw [him_eq]; have : 0 < z.im := hzU; positivity
  have hh := hPlus_le_two_im hdiv_le_half him_pos
  rw [him_eq] at hh
  have hexp1 : Real.exp (1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hzim : z.im < 4 * (2 : ℝ)⁻¹ ^ j * ‖z‖ := (div_lt_iff₀ hz_pos).mp hsin
  calc hPlus (-(R : ℂ) / z)
      ≤ 2 * (R * z.im / ‖z‖ ^ 2) := hh
    _ ≤ 2 * (R * (4 * (2 : ℝ)⁻¹ ^ j * ‖z‖) / ‖z‖ ^ 2) := by
        have h1 : R * z.im ≤ R * (4 * (2 : ℝ)⁻¹ ^ j * ‖z‖) := mul_le_mul_of_nonneg_left hzim.le hR_pos.le
        have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg ‖z‖)
        linarith
    _ = 8 * (2 : ℝ)⁻¹ ^ j * (R / ‖z‖) := by field_simp [hz_pos.ne']; ring
    _ ≤ 8 * (2 : ℝ)⁻¹ ^ j * Real.exp (1 - ((q - p : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_lt.le (by positivity)
    _ = 8 * (2 : ℝ)⁻¹ ^ j * (Real.exp 1 * Real.exp (-((q - p : ℤ) : ℝ))) := by
        rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ 24 * (2 : ℝ)⁻¹ ^ j * Real.exp (-((q - p : ℤ) : ℝ)) := by
        have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ j * Real.exp (-((q - p : ℤ) : ℝ)) := by positivity
        nlinarith

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsExit
