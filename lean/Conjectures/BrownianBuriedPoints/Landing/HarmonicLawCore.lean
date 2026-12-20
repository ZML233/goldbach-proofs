import Mathlib.Analysis.Complex.Poisson
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingHarmonicLaw

open MeasureTheory Set Topology Filter Metric Complex
open scoped ENNReal NNReal Real

noncomputable section

/-! ### 1. `C²` harmonic functions on open sets in `ℂ` and conformal pullback -/

/-- Coordinate embedding `ℝ × ℝ → ℂ`, `(x, y) ↦ x + y * I`. -/
def toC (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

/-- Real coordinate projection `ℂ → ℝ × ℝ`, `z ↦ (z.re, z.im)`. -/
def ofC (z : ℂ) : ℝ × ℝ := (z.re, z.im)

lemma toC_ofC (z : ℂ) : toC (ofC z) = z := Complex.re_add_im z
lemma toC_re_im (z : ℂ) : toC (z.re, z.im) = z := Complex.re_add_im z
lemma ofC_toC (p : ℝ × ℝ) : ofC (toC p) = p := by ext <;> simp [toC, ofC]
lemma continuous_toC : Continuous toC := by unfold toC; fun_prop
lemma continuous_ofC : Continuous ofC := by unfold ofC; fun_prop
lemma contDiff_toC : ContDiff ℝ 2 toC :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
lemma contDiff_ofC : ContDiff ℝ 2 ofC :=
  Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff

lemma hasDerivAt_holo_slice_x {f : ℂ → ℂ} {x y : ℝ} (hf : DifferentiableAt ℂ f (toC (x, y))) :
    HasDerivAt (fun x' : ℝ => f (toC (x', y))) (deriv f (toC (x, y))) x := by
  have h1 : HasDerivAt (fun w : ℂ => w + (y : ℂ) * Complex.I) 1 (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).add_const _
  have h0 : HasDerivAt (fun w : ℂ => f (w + (y : ℂ) * Complex.I)) (deriv f (toC (x, y))) (x : ℂ) := by
    simpa [Function.comp_def, toC] using hf.hasDerivAt.comp (x : ℂ) h1
  simpa [toC, Function.comp_def] using h0.comp_ofReal

lemma hasDerivAt_holo_slice_y {f : ℂ → ℂ} {x y : ℝ} (hf : DifferentiableAt ℂ f (toC (x, y))) :
    HasDerivAt (fun y' : ℝ => f (toC (x, y'))) (Complex.I * deriv f (toC (x, y))) y := by
  have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) + w * Complex.I) Complex.I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (x : ℂ)
  have h0 : HasDerivAt (fun w : ℂ => f ((x : ℂ) + w * Complex.I)) (deriv f (toC (x, y)) * Complex.I) (y : ℂ) :=
    hf.hasDerivAt.comp (y : ℂ) h1
  simpa [toC, Function.comp_def, mul_comm] using h0.comp_ofReal

/-- `u : ℂ → ℝ` is `C²` harmonic on an open set `V ⊆ ℂ` (matching `exitProb_contDiff_harmonic_of_local`). -/
def IsHarmonicOn (u : ℂ → ℝ) (V : Set ℂ) : Prop :=
  IsOpen V ∧
  ∀ z ∈ V,
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u (toC p)) (ofC z) ∧
    deriv (fun x : ℝ => deriv (fun x' : ℝ => u (toC (x', z.im))) x) z.re +
    deriv (fun y : ℝ => deriv (fun y' : ℝ => u (toC (z.re, y'))) y) z.im = 0

lemma isHarmonicOn_mono {u : ℂ → ℝ} {U V : Set ℂ} (hU : IsHarmonicOn u U)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsHarmonicOn u V :=
  ⟨hV, fun z hz => hU.2 z (hVU hz)⟩

lemma isHarmonicOn_continuousOn {u : ℂ → ℝ} {V : Set ℂ} (hu : IsHarmonicOn u V) :
    ContinuousOn u V := by
  intro z hz
  have hc := (hu.2 z hz).1.continuousAt.comp continuous_ofC.continuousAt
  have hfun : (fun w : ℂ => u (toC (ofC w))) = u := by ext w; rw [toC_ofC]
  rw [Function.comp_def, hfun] at hc
  exact hc.continuousWithinAt

lemma isHarmonicOn_const (c : ℝ) {V : Set ℂ} (hV : IsOpen V) : IsHarmonicOn (fun _ => c) V :=
  ⟨hV, fun _ _ => ⟨contDiffAt_const, by simp⟩⟩

lemma isHarmonicOn_add {u v : ℂ → ℝ} {V : Set ℂ}
    (hu : IsHarmonicOn u V) (hv : IsHarmonicOn v V) :
    IsHarmonicOn (fun z => u z + v z) V := by
  refine ⟨hu.1, fun z hz => ?_⟩
  have h1 := (hu.2 z hz).1
  have h2 := (hv.2 z hz).1
  refine ⟨h1.add h2, ?_⟩
  have hslice_x : ∀ w : ℝ × ℝ, w ∈ toC ⁻¹' V →
      DifferentiableAt ℝ (fun x' => u (toC (x', w.2))) w.1 ∧
      DifferentiableAt ℝ (fun x' => v (toC (x', w.2))) w.1 := fun w hw => by
    have hcu := (hu.2 (toC w) hw).1; rw [ofC_toC] at hcu
    have hcv := (hv.2 (toC w) hw).1; rw [ofC_toC] at hcv
    exact ⟨(hcu.comp w.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num),
      (hcv.comp w.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)⟩
  have hslice_y : ∀ w : ℝ × ℝ, w ∈ toC ⁻¹' V →
      DifferentiableAt ℝ (fun y' => u (toC (w.1, y'))) w.2 ∧
      DifferentiableAt ℝ (fun y' => v (toC (w.1, y'))) w.2 := fun w hw => by
    have hcu := (hu.2 (toC w) hw).1; rw [ofC_toC] at hcu
    have hcv := (hv.2 (toC w) hw).1; rw [ofC_toC] at hcv
    exact ⟨(hcu.comp w.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num),
      (hcv.comp w.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)⟩
  have hx_open : IsOpen ((fun x : ℝ => toC (x, z.im)) ⁻¹' V) :=
    hu.1.preimage (continuous_toC.comp (continuous_id.prodMk continuous_const))
  have hy_open : IsOpen ((fun y : ℝ => toC (z.re, y)) ⁻¹' V) :=
    hu.1.preimage (continuous_toC.comp (continuous_const.prodMk continuous_id))
  have hdx : (fun x : ℝ => deriv (fun x' : ℝ => u (toC (x', z.im)) + v (toC (x', z.im))) x) =ᶠ[𝓝 z.re]
      fun x : ℝ => deriv (fun x' : ℝ => u (toC (x', z.im))) x + deriv (fun x' : ℝ => v (toC (x', z.im))) x := by
    filter_upwards [hx_open.mem_nhds (by show toC (z.re, z.im) ∈ V; rwa [toC_re_im])] with x hx
    exact deriv_add (hslice_x (x, z.im) hx).1 (hslice_x (x, z.im) hx).2
  have hdy : (fun y : ℝ => deriv (fun y' : ℝ => u (toC (z.re, y')) + v (toC (z.re, y'))) y) =ᶠ[𝓝 z.im]
      fun y : ℝ => deriv (fun y' : ℝ => u (toC (z.re, y'))) y + deriv (fun y' : ℝ => v (toC (z.re, y'))) y := by
    filter_upwards [hy_open.mem_nhds (by show toC (z.re, z.im) ∈ V; rwa [toC_re_im])] with y hy
    exact deriv_add (hslice_y (z.re, y) hy).1 (hslice_y (z.re, y) hy).2
  have hd2_1d : ∀ f : ℝ → ℝ, ∀ x₀ : ℝ, ContDiffAt ℝ 2 f x₀ → DifferentiableAt ℝ (deriv f) x₀ := fun f x₀ hf => by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x₀ := hf.fderiv_right (m := 1) (by norm_num)
    have hfun : deriv f = fun x => fderiv ℝ f x 1 := by
      ext x; by_cases hd : DifferentiableAt ℝ f x
      · exact (hd.hasFDerivAt.hasDerivAt).deriv
      · rw [deriv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd]; simp
    rw [hfun]; exact (hfd.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hux_c2 : ContDiffAt ℝ 2 (fun x' => u (toC (x', z.im))) z.re :=
    ContDiffAt.comp (g := fun p => u (toC p)) z.re h1 (contDiffAt_id.prodMk contDiffAt_const)
  have hvx_c2 : ContDiffAt ℝ 2 (fun x' => v (toC (x', z.im))) z.re :=
    ContDiffAt.comp (g := fun p => v (toC p)) z.re h2 (contDiffAt_id.prodMk contDiffAt_const)
  have huy_c2 : ContDiffAt ℝ 2 (fun y' => u (toC (z.re, y'))) z.im :=
    ContDiffAt.comp (g := fun p => u (toC p)) z.im h1 (contDiffAt_const.prodMk contDiffAt_id)
  have hvy_c2 : ContDiffAt ℝ 2 (fun y' => v (toC (z.re, y'))) z.im :=
    ContDiffAt.comp (g := fun p => v (toC p)) z.im h2 (contDiffAt_const.prodMk contDiffAt_id)
  rw [hdx.deriv_eq, hdy.deriv_eq,
    deriv_fun_add (hd2_1d _ _ hux_c2) (hd2_1d _ _ hvx_c2),
    deriv_fun_add (hd2_1d _ _ huy_c2) (hd2_1d _ _ hvy_c2)]
  linarith [(hu.2 z hz).2, (hv.2 z hz).2]

lemma isHarmonicOn_const_mul (c : ℝ) {u : ℂ → ℝ} {V : Set ℂ} (hu : IsHarmonicOn u V) :
    IsHarmonicOn (fun z => c * u z) V := by
  refine ⟨hu.1, fun z hz => ⟨contDiffAt_const.mul (hu.2 z hz).1, ?_⟩⟩
  have hx : (fun x : ℝ => deriv (fun x' : ℝ => c * u (toC (x', z.im))) x) =
      fun x : ℝ => c * deriv (fun x' : ℝ => u (toC (x', z.im))) x := by ext x; exact deriv_const_mul_field c
  have hy : (fun y : ℝ => deriv (fun y' : ℝ => c * u (toC (z.re, y'))) y) =
      fun y : ℝ => c * deriv (fun y' : ℝ => u (toC (z.re, y'))) y := by ext y; exact deriv_const_mul_field c
  rw [hx, hy, deriv_const_mul_field, deriv_const_mul_field, ← mul_add, (hu.2 z hz).2, mul_zero]

lemma isHarmonicOn_sub {u v : ℂ → ℝ} {V : Set ℂ}
    (hu : IsHarmonicOn u V) (hv : IsHarmonicOn v V) :
    IsHarmonicOn (fun z => u z - v z) V := by
  have heq : (fun z => u z - v z) = fun z => u z + (-1) * v z := by ext z; ring
  rw [heq]; exact isHarmonicOn_add hu (isHarmonicOn_const_mul (-1) hv)

/-- Real part of any holomorphic function on open `V ⊆ ℂ` is `C²` harmonic on `V`. -/
lemma isHarmonicOn_re_of_holo {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) : IsHarmonicOn (fun z => (f z).re) V := by
  have hf_c2 : ContDiffOn ℂ 2 f V := (hf.contDiffOn hV).of_le le_top
  have hf1 : DifferentiableOn ℂ (deriv f) V := hf.deriv hV
  refine ⟨hV, fun z hz => ?_⟩
  have hc2_z : ContDiffAt ℝ 2 f (toC (ofC z)) := by
    rw [toC_ofC]; exact (hf_c2.contDiffAt (hV.mem_nhds hz)).restrict_scalars ℝ
  refine ⟨Complex.reCLM.contDiff.contDiffAt.comp (ofC z) (hc2_z.comp (ofC z) contDiff_toC.contDiffAt), ?_⟩
  have hx_open : IsOpen ((fun x : ℝ => toC (x, z.im)) ⁻¹' V) :=
    hV.preimage (continuous_toC.comp (continuous_id.prodMk continuous_const))
  have hy_open : IsOpen ((fun y : ℝ => toC (z.re, y)) ⁻¹' V) :=
    hV.preimage (continuous_toC.comp (continuous_const.prodMk continuous_id))
  have hdx1 : (fun x : ℝ => deriv (fun x' : ℝ => (f (toC (x', z.im))).re) x) =ᶠ[𝓝 z.re]
      fun x : ℝ => (deriv f (toC (x, z.im))).re := by
    filter_upwards [hx_open.mem_nhds (by show toC (z.re, z.im) ∈ V; rwa [toC_re_im])] with x hx
    have h1 := hasDerivAt_holo_slice_x (hf.differentiableAt (hV.mem_nhds hx))
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
    simpa [Function.comp_def] using h2.deriv
  have hdy1 : (fun y : ℝ => deriv (fun y' : ℝ => (f (toC (z.re, y'))).re) y) =ᶠ[𝓝 z.im]
      fun y : ℝ => -(deriv f (toC (z.re, y))).im := by
    filter_upwards [hy_open.mem_nhds (by show toC (z.re, z.im) ∈ V; rwa [toC_re_im])] with y hy
    have h1 := hasDerivAt_holo_slice_y (hf.differentiableAt (hV.mem_nhds hy))
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h1
    simpa [Function.comp_def, Complex.I_mul_re] using h2.deriv
  have hxx : deriv (fun x : ℝ => (deriv f (toC (x, z.im))).re) z.re = (deriv (deriv f) z).re := by
    have hf1_at : DifferentiableAt ℂ (deriv f) (toC (z.re, z.im)) := by
      rw [toC_re_im]; exact hf1.differentiableAt (hV.mem_nhds hz)
    have h1 := hasDerivAt_holo_slice_x hf1_at
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.re h1
    simpa [Function.comp_def, toC_re_im] using h2.deriv
  have hyy : deriv (fun y : ℝ => -(deriv f (toC (z.re, y))).im) z.im = -(deriv (deriv f) z).re := by
    have hf1_at : DifferentiableAt ℂ (deriv f) (toC (z.re, z.im)) := by
      rw [toC_re_im]; exact hf1.differentiableAt (hV.mem_nhds hz)
    have h1 := hasDerivAt_holo_slice_y hf1_at
    have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.im h1).neg
    simpa [Function.comp_def, toC_re_im, Complex.I_mul_im] using h2.deriv
  rw [hdx1.deriv_eq, hdy1.deriv_eq, hxx, hyy, add_neg_cancel]

/-- Imaginary part of any holomorphic function on open `V ⊆ ℂ` is `C²` harmonic on `V`. -/
lemma isHarmonicOn_im_of_holo {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) : IsHarmonicOn (fun z => (f z).im) V := by
  have heq : (fun z => (f z).im) = fun z => (-Complex.I * f z).re := by
    ext z; simp [Complex.mul_re]
  rw [heq]
  exact isHarmonicOn_re_of_holo hV ((differentiableOn_const (-Complex.I)).mul hf)

/-- `z ↦ Real.log ‖z - w₀‖` is `C²` harmonic on `{w₀}ᶜ`. -/
lemma isHarmonicOn_log_norm_sub (w₀ : ℂ) :
    IsHarmonicOn (fun z => Real.log ‖z - w₀‖) ({w₀}ᶜ) := by
  refine ⟨isOpen_compl_singleton, fun z hz => ?_⟩
  have hne : z - w₀ ≠ 0 := sub_ne_zero.mpr hz
  have hball_open : IsOpen (Metric.ball z (‖z - w₀‖ / 2)) := Metric.isOpen_ball
  let g : ℂ → ℂ := fun w => Complex.log ((w - w₀) / (z - w₀)) + (Real.log ‖z - w₀‖ : ℂ)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z (‖z - w₀‖ / 2)) := by
    intro w hw
    have hmem_slit : (w - w₀) / (z - w₀) ∈ Complex.slitPlane := by
      left
      have hdist : ‖(w - w₀) / (z - w₀) - 1‖ < 1 / 2 := by
        have hrew : (w - w₀) / (z - w₀) - 1 = (w - z) / (z - w₀) := by field_simp [hne]; ring
        rw [hrew, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hne)]
        have := Metric.mem_ball.mp hw; rw [dist_eq_norm] at this; linarith
      have hre := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hdist)).1
      simp only [Complex.sub_re, Complex.one_re] at hre; linarith
    have h1 : DifferentiableAt ℂ (fun u => (u - w₀) / (z - w₀)) w :=
      ((differentiableAt_id).sub_const w₀).div_const (z - w₀)
    exact ((Complex.differentiableAt_log hmem_slit).comp w h1 |>.add_const _).differentiableWithinAt
  have hg_re : ∀ w ∈ Metric.ball z (‖z - w₀‖ / 2), (g w).re = Real.log ‖w - w₀‖ := by
    intro w hw
    have hwnz : w - w₀ ≠ 0 := fun h0 => by
      have := Metric.mem_ball.mp hw; rw [dist_eq_norm] at this
      have h1 : ‖w - z‖ = ‖z - w₀‖ := by rw [sub_eq_zero.mp h0, norm_sub_rev]
      linarith [norm_pos_iff.mpr hne]
    simp only [g, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hwnz) (norm_ne_zero_iff.mpr hne)]
    ring
  have hharm := isHarmonicOn_re_of_holo hball_open hg_diff
  have hz_in : z ∈ Metric.ball z (‖z - w₀‖ / 2) := Metric.mem_ball_self (half_pos (norm_pos_iff.mpr hne))
  have hev : (fun p : ℝ × ℝ => Real.log ‖toC p - w₀‖) =ᶠ[𝓝 (ofC z)]
      fun p : ℝ × ℝ => (g (toC p)).re := by
    filter_upwards [(hball_open.preimage continuous_toC).mem_nhds (by simpa [toC_ofC] using hz_in)] with p hp
    exact (hg_re (toC p) hp).symm
  have hx_ev : (fun x : ℝ => deriv (fun x' : ℝ => Real.log ‖toC (x', z.im) - w₀‖) x) =ᶠ[𝓝 z.re]
      fun x : ℝ => deriv (fun x' : ℝ => (g (toC (x', z.im))).re) x := by
    have hopenx : IsOpen ((fun x : ℝ => toC (x, z.im)) ⁻¹' Metric.ball z (‖z - w₀‖ / 2)) :=
      hball_open.preimage (continuous_toC.comp (continuous_id.prodMk continuous_const))
    filter_upwards [hopenx.mem_nhds (by show toC (z.re, z.im) ∈ Metric.ball z (‖z - w₀‖ / 2); rwa [toC_re_im])] with x hx
    have hloc : (fun x' : ℝ => Real.log ‖toC (x', z.im) - w₀‖) =ᶠ[𝓝 x]
        fun x' : ℝ => (g (toC (x', z.im))).re := by
      filter_upwards [hopenx.mem_nhds hx] with x' hx'; exact (hg_re _ hx').symm
    exact hloc.deriv_eq
  have hy_ev : (fun y : ℝ => deriv (fun y' : ℝ => Real.log ‖toC (z.re, y') - w₀‖) y) =ᶠ[𝓝 z.im]
      fun y : ℝ => deriv (fun y' : ℝ => (g (toC (z.re, y'))).re) y := by
    have hopeny : IsOpen ((fun y : ℝ => toC (z.re, y)) ⁻¹' Metric.ball z (‖z - w₀‖ / 2)) :=
      hball_open.preimage (continuous_toC.comp (continuous_const.prodMk continuous_id))
    filter_upwards [hopeny.mem_nhds (by show toC (z.re, z.im) ∈ Metric.ball z (‖z - w₀‖ / 2); rwa [toC_re_im])] with y hy
    have hloc : (fun y' : ℝ => Real.log ‖toC (z.re, y') - w₀‖) =ᶠ[𝓝 y]
        fun y' : ℝ => (g (toC (z.re, y'))).re := by
      filter_upwards [hopeny.mem_nhds hy] with y' hy'; exact (hg_re _ hy').symm
    exact hloc.deriv_eq
  refine ⟨(hharm.2 z hz_in).1.congr_of_eventuallyEq hev, ?_⟩
  rw [hx_ev.deriv_eq, hy_ev.deriv_eq]
  exact (hharm.2 z hz_in).2

/-- Conformal invariance of `C²` harmonicity: if `u` is `C²` harmonic on `U` and `φ : V → U` is
holomorphic on open `V`, then `u ∘ φ` is `C²` harmonic on `V`. -/
lemma isHarmonicOn_comp_holo {u : ℂ → ℝ} {U V : Set ℂ} (hu : IsHarmonicOn u U)
    {φ : ℂ → ℂ} (hV : IsOpen V) (hφ : DifferentiableOn ℂ φ V) (hmaps : ∀ z ∈ V, φ z ∈ U) :
    IsHarmonicOn (fun z => u (φ z)) V := by
  have hφ_c2 : ContDiffOn ℂ 2 φ V := (hφ.contDiffOn hV).of_le le_top
  have hφ1 : DifferentiableOn ℂ (deriv φ) V := hφ.deriv hV
  refine ⟨hV, fun z₀ hz₀ => ?_⟩
  let uR : ℝ × ℝ → ℝ := fun p => u (toC p)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => ofC (φ (toC p))
  have hΦ_c2 : ContDiffAt ℝ 2 Φ (ofC z₀) := by
    have h1 : ContDiffAt ℝ 2 φ (toC (ofC z₀)) := by
      rw [toC_ofC]; exact (hφ_c2.contDiffAt (hV.mem_nhds hz₀)).restrict_scalars ℝ
    exact contDiff_ofC.contDiffAt.comp (ofC z₀) (h1.comp (ofC z₀) contDiff_toC.contDiffAt)
  have hΦ0 : Φ (ofC z₀) = ((φ z₀).re, (φ z₀).im) := by simp [Φ, ofC, toC_re_im]
  have huR_c2 : ContDiffAt ℝ 2 uR (Φ (ofC z₀)) := by
    rw [hΦ0]; exact (hu.2 (φ z₀) (hmaps z₀ hz₀)).1
  have hcomp_c2 : ContDiffAt ℝ 2 (fun p => u (φ (toC p))) (ofC z₀) := by
    have heq : (fun p => u (φ (toC p))) = fun p => uR (Φ p) := by ext p; simp [uR, Φ, toC_ofC]
    rw [heq]; exact huR_c2.comp (ofC z₀) hΦ_c2
  refine ⟨hcomp_c2, ?_⟩
  obtain ⟨s, hs_nhds, huR_on⟩ := huR_c2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have huR_ball : ContDiffOn ℝ 2 uR (Metric.ball (Φ (ofC z₀)) ρ) := huR_on.mono hball
  let vx : ℝ × ℝ → ℝ := fun q => fderiv ℝ uR q (1, 0)
  let vy : ℝ × ℝ → ℝ := fun q => fderiv ℝ uR q (0, 1)
  have huR_diff : ∀ q ∈ Metric.ball (Φ (ofC z₀)) ρ, DifferentiableAt ℝ uR q := fun q hq =>
    (huR_ball.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  have huR_fd1 : ContDiffAt ℝ 1 (fderiv ℝ uR) (Φ (ofC z₀)) := huR_c2.fderiv_right (m := 1) (by norm_num)
  have hvx_diff : DifferentiableAt ℝ vx (Φ (ofC z₀)) :=
    (huR_fd1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hvy_diff : DifferentiableAt ℝ vy (Φ (ofC z₀)) :=
    (huR_fd1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hx_open : IsOpen ((fun x : ℝ => toC (x, z₀.im)) ⁻¹' V) :=
    hV.preimage (continuous_toC.comp (continuous_id.prodMk continuous_const))
  have hy_open : IsOpen ((fun y : ℝ => toC (z₀.re, y)) ⁻¹' V) :=
    hV.preimage (continuous_toC.comp (continuous_const.prodMk continuous_id))
  -- Compute first derivatives in `x` and `y` near `(z₀.re, z₀.im)`
  have hdx_ev : (fun x : ℝ => deriv (fun x' : ℝ => u (φ (toC (x', z₀.im)))) x) =ᶠ[𝓝 z₀.re]
      fun x : ℝ => vx (Φ (x, z₀.im)) * (deriv φ (toC (x, z₀.im))).re +
        vy (Φ (x, z₀.im)) * (deriv φ (toC (x, z₀.im))).im := by
    have hcont_x : ContinuousAt (fun x : ℝ => Φ (x, z₀.im)) z₀.re :=
      ContinuousAt.comp (g := Φ) hΦ_c2.continuousAt (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hx_open.mem_nhds (by show toC (z₀.re, z₀.im) ∈ V; rwa [toC_re_im]),
      hcont_x.preimage_mem_nhds (Metric.ball_mem_nhds (Φ (ofC z₀)) hρ)] with x hxV hxB
    have hfv := (huR_diff _ hxB).hasFDerivAt
    have hφx : HasDerivAt (fun x' : ℝ => φ (toC (x', z₀.im))) (deriv φ (toC (x, z₀.im))) x :=
      hasDerivAt_holo_slice_x (hφ.differentiableAt (hV.mem_nhds hxV))
    have hγ : HasDerivAt (fun x' : ℝ => Φ (x', z₀.im))
        ((deriv φ (toC (x, z₀.im))).re, (deriv φ (toC (x, z₀.im))).im) x :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hφx).prodMk (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hφx)
    have hcomp := hfv.comp_hasDerivAt x hγ
    have hlin : fderiv ℝ uR (Φ (x, z₀.im)) ((deriv φ (toC (x, z₀.im))).re, (deriv φ (toC (x, z₀.im))).im) =
        vx (Φ (x, z₀.im)) * (deriv φ (toC (x, z₀.im))).re +
        vy (Φ (x, z₀.im)) * (deriv φ (toC (x, z₀.im))).im := by
      have hsp : ((deriv φ (toC (x, z₀.im))).re, (deriv φ (toC (x, z₀.im))).im) =
          (deriv φ (toC (x, z₀.im))).re • ((1 : ℝ), (0 : ℝ)) +
          (deriv φ (toC (x, z₀.im))).im • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp only [vx, vy]; ring
    have heq_f : (fun x' : ℝ => u (φ (toC (x', z₀.im)))) = fun x' => uR (Φ (x', z₀.im)) := by
      ext x'; simp [uR, Φ, toC_ofC]
    rw [heq_f, ← hlin]; exact hcomp.deriv
  have hdy_ev : (fun y : ℝ => deriv (fun y' : ℝ => u (φ (toC (z₀.re, y')))) y) =ᶠ[𝓝 z₀.im]
      fun y : ℝ => vx (Φ (z₀.re, y)) * (-(deriv φ (toC (z₀.re, y))).im) +
        vy (Φ (z₀.re, y)) * (deriv φ (toC (z₀.re, y))).re := by
    have hcont_y : ContinuousAt (fun y : ℝ => Φ (z₀.re, y)) z₀.im :=
      ContinuousAt.comp (g := Φ) hΦ_c2.continuousAt (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [hy_open.mem_nhds (by show toC (z₀.re, z₀.im) ∈ V; rwa [toC_re_im]),
      hcont_y.preimage_mem_nhds (Metric.ball_mem_nhds (Φ (ofC z₀)) hρ)] with y hyV hyB
    have hfv := (huR_diff _ hyB).hasFDerivAt
    have hφy : HasDerivAt (fun y' : ℝ => φ (toC (z₀.re, y'))) (Complex.I * deriv φ (toC (z₀.re, y))) y :=
      hasDerivAt_holo_slice_y (hφ.differentiableAt (hV.mem_nhds hyV))
    have hγ : HasDerivAt (fun y' : ℝ => Φ (z₀.re, y'))
        (-(deriv φ (toC (z₀.re, y))).im, (deriv φ (toC (z₀.re, y))).re) y := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hφy
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hφy
      simpa [Φ, ofC, Complex.I_mul_re, Complex.I_mul_im] using h1.prodMk h2
    have hcomp := hfv.comp_hasDerivAt y hγ
    have hlin : fderiv ℝ uR (Φ (z₀.re, y)) (-(deriv φ (toC (z₀.re, y))).im, (deriv φ (toC (z₀.re, y))).re) =
        vx (Φ (z₀.re, y)) * (-(deriv φ (toC (z₀.re, y))).im) +
        vy (Φ (z₀.re, y)) * (deriv φ (toC (z₀.re, y))).re := by
      have hsp : (-(deriv φ (toC (z₀.re, y))).im, (deriv φ (toC (z₀.re, y))).re) =
          (-(deriv φ (toC (z₀.re, y))).im) • ((1 : ℝ), (0 : ℝ)) +
          (deriv φ (toC (z₀.re, y))).re • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp only [vx, vy]; ring
    have heq_f : (fun y' : ℝ => u (φ (toC (z₀.re, y')))) = fun y' => uR (Φ (z₀.re, y')) := by
      ext y'; simp [uR, Φ, toC_ofC]
    rw [heq_f, ← hlin]; exact hcomp.deriv
  -- Differentiate both at `(z₀.re, z₀.im)` and cancel!
  set a : ℝ := (deriv φ z₀).re
  set b : ℝ := (deriv φ z₀).im
  set c : ℝ := (deriv (deriv φ) z₀).re
  set d : ℝ := (deriv (deriv φ) z₀).im
  have hγx0 : HasDerivAt (fun x' : ℝ => Φ (x', z₀.im)) (a, b) z₀.re := by
    have hφ_at : DifferentiableAt ℂ φ (toC (z₀.re, z₀.im)) := by
      rw [toC_re_im]; exact hφ.differentiableAt (hV.mem_nhds hz₀)
    have hφx : HasDerivAt (fun x' : ℝ => φ (toC (x', z₀.im))) (deriv φ z₀) z₀.re := by
      simpa [toC_re_im] using hasDerivAt_holo_slice_x hφ_at
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z₀.re hφx).prodMk (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z₀.re hφx)
  have hγy0 : HasDerivAt (fun y' : ℝ => Φ (z₀.re, y')) (-b, a) z₀.im := by
    have hφ_at : DifferentiableAt ℂ φ (toC (z₀.re, z₀.im)) := by
      rw [toC_re_im]; exact hφ.differentiableAt (hV.mem_nhds hz₀)
    have hφy : HasDerivAt (fun y' : ℝ => φ (toC (z₀.re, y'))) (Complex.I * deriv φ z₀) z₀.im := by
      simpa [toC_re_im] using hasDerivAt_holo_slice_y hφ_at
    have hprod := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z₀.im hφy).prodMk
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z₀.im hφy)
    simpa [Φ, ofC, a, b, Complex.I_mul_re, Complex.I_mul_im] using hprod
  have hdφx0 : HasDerivAt (fun x' : ℝ => deriv φ (toC (x', z₀.im))) (deriv (deriv φ) z₀) z₀.re := by
    have h1 : DifferentiableAt ℂ (deriv φ) (toC (z₀.re, z₀.im)) := by
      rw [toC_re_im]; exact hφ1.differentiableAt (hV.mem_nhds hz₀)
    simpa [toC_re_im] using hasDerivAt_holo_slice_x h1
  have hdφy0 : HasDerivAt (fun y' : ℝ => deriv φ (toC (z₀.re, y'))) (Complex.I * deriv (deriv φ) z₀) z₀.im := by
    have h1 : DifferentiableAt ℂ (deriv φ) (toC (z₀.re, z₀.im)) := by
      rw [toC_re_im]; exact hφ1.differentiableAt (hV.mem_nhds hz₀)
    simpa [toC_re_im] using hasDerivAt_holo_slice_y h1
  have hdx_val : HasDerivAt (fun x : ℝ => vx (Φ (x, z₀.im)) * (deriv φ (toC (x, z₀.im))).re +
      vy (Φ (x, z₀.im)) * (deriv φ (toC (x, z₀.im))).im)
      ((fderiv ℝ vx (Φ (ofC z₀)) (a, b) * a + vx (Φ (ofC z₀)) * c) +
       (fderiv ℝ vy (Φ (ofC z₀)) (a, b) * b + vy (Φ (ofC z₀)) * d)) z₀.re := by
    have h1 := (hvx_diff.hasFDerivAt.comp_hasDerivAt z₀.re hγx0).mul (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z₀.re hdφx0)
    have h2 := (hvy_diff.hasFDerivAt.comp_hasDerivAt z₀.re hγx0).mul (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z₀.re hdφx0)
    exact (h1.add h2).congr_deriv (by
      simp only [ofC, a, b, c, d, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, toC_re_im])
  have hdy_val : HasDerivAt (fun y : ℝ => vx (Φ (z₀.re, y)) * (-(deriv φ (toC (z₀.re, y))).im) +
      vy (Φ (z₀.re, y)) * (deriv φ (toC (z₀.re, y))).re)
      ((fderiv ℝ vx (Φ (ofC z₀)) (-b, a) * (-b) + vx (Φ (ofC z₀)) * (-c)) +
       (fderiv ℝ vy (Φ (ofC z₀)) (-b, a) * a + vy (Φ (ofC z₀)) * (-d))) z₀.im := by
    have h1 := (hvx_diff.hasFDerivAt.comp_hasDerivAt z₀.im hγy0).mul
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt z₀.im hdφy0).neg)
    have h2 := (hvy_diff.hasFDerivAt.comp_hasDerivAt z₀.im hγy0).mul
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z₀.im hdφy0)
    exact (h1.add h2).congr_deriv (by
      simp only [ofC, a, b, c, d, Function.comp_apply, Pi.neg_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, toC_re_im, Complex.I_mul_re, Complex.I_mul_im])
  -- Expand `fderiv ℝ vx` and `fderiv ℝ vy` in the standard basis `((1, 0), (0, 1))`
  have hlin_f : ∀ L : ℝ × ℝ →L[ℝ] ℝ, ∀ p q : ℝ, L (p, q) = p * L (1, 0) + q * L (0, 1) := fun L p q => by
    have hsp : (p, q) = p • ((1 : ℝ), (0 : ℝ)) + q • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hvxx_eq : fderiv ℝ vx (Φ (ofC z₀)) (1, 0) =
      deriv (fun x : ℝ => deriv (fun x' : ℝ => u (toC (x', (φ z₀).im))) x) (φ z₀).re := by
    have h1 : (fun x : ℝ => deriv (fun x' : ℝ => u (toC (x', (φ z₀).im))) x) =ᶠ[𝓝 (φ z₀).re]
        fun x : ℝ => vx (x, (φ z₀).im) := by
      have hopen : IsOpen ((fun x : ℝ => (x, (φ z₀).im)) ⁻¹' Metric.ball (Φ (ofC z₀)) ρ) :=
        Metric.isOpen_ball.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hopen.mem_nhds (by show ((φ z₀).re, (φ z₀).im) ∈ Metric.ball (Φ (ofC z₀)) ρ; rw [hΦ0]; exact Metric.mem_ball_self hρ)] with x hx
      have hcomp := (huR_diff _ hx).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x (φ z₀).im))
      exact hcomp.deriv
    have hvx_at : HasFDerivAt vx (fderiv ℝ vx (Φ (ofC z₀))) ((φ z₀).re, (φ z₀).im) := by
      rw [← hΦ0]; exact hvx_diff.hasFDerivAt
    have h2 := hvx_at.comp_hasDerivAt (φ z₀).re
      ((hasDerivAt_id (φ z₀).re).prodMk (hasDerivAt_const (φ z₀).re (φ z₀).im))
    rw [h1.deriv_eq]; exact h2.deriv.symm
  have hvyy_eq : fderiv ℝ vy (Φ (ofC z₀)) (0, 1) =
      deriv (fun y : ℝ => deriv (fun y' : ℝ => u (toC ((φ z₀).re, y'))) y) (φ z₀).im := by
    have h1 : (fun y : ℝ => deriv (fun y' : ℝ => u (toC ((φ z₀).re, y'))) y) =ᶠ[𝓝 (φ z₀).im]
        fun y : ℝ => vy ((φ z₀).re, y) := by
      have hopen : IsOpen ((fun y : ℝ => ((φ z₀).re, y)) ⁻¹' Metric.ball (Φ (ofC z₀)) ρ) :=
        Metric.isOpen_ball.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen.mem_nhds (by show ((φ z₀).re, (φ z₀).im) ∈ Metric.ball (Φ (ofC z₀)) ρ; rw [hΦ0]; exact Metric.mem_ball_self hρ)] with y hy
      have hcomp := (huR_diff _ hy).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y (φ z₀).re).prodMk (hasDerivAt_id y))
      exact hcomp.deriv
    have hvy_at : HasFDerivAt vy (fderiv ℝ vy (Φ (ofC z₀))) ((φ z₀).re, (φ z₀).im) := by
      rw [← hΦ0]; exact hvy_diff.hasFDerivAt
    have h2 := hvy_at.comp_hasDerivAt (φ z₀).im
      ((hasDerivAt_const (φ z₀).im (φ z₀).re).prodMk (hasDerivAt_id (φ z₀).im))
    rw [h1.deriv_eq]; exact h2.deriv.symm
  rw [hdx_ev.deriv_eq, hdy_ev.deriv_eq, hdx_val.deriv, hdy_val.deriv,
    hlin_f (fderiv ℝ vx (Φ (ofC z₀))) a b, hlin_f (fderiv ℝ vy (Φ (ofC z₀))) a b,
    hlin_f (fderiv ℝ vx (Φ (ofC z₀))) (-b) a, hlin_f (fderiv ℝ vy (Φ (ofC z₀))) (-b) a]
  have hharm0 : fderiv ℝ vx (Φ (ofC z₀)) (1, 0) + fderiv ℝ vy (Φ (ofC z₀)) (0, 1) = 0 := by
    rw [hvxx_eq, hvyy_eq]; exact (hu.2 (φ z₀) (hmaps z₀ hz₀)).2
  linear_combination (a ^ 2 + b ^ 2) * hharm0

/-! ### 2. `limsup` Maximum Principle for `C²` harmonic functions -/

/-- Second derivative test: if `f : ℝ → ℝ` is `C²` at `x₀` and has a local maximum at `x₀`,
then `deriv (deriv f) x₀ ≤ 0`. -/
lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f x₀) (hmax : IsLocalMax f x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hf'_c1 : ContDiffAt ℝ 1 (deriv f) x₀ := by
    have hfd := hf.fderiv_right (m := 1) (by norm_num)
    have heq : deriv f = fun x => fderiv ℝ f x 1 := by
      ext x; by_cases hd : DifferentiableAt ℝ f x
      · exact (hd.hasFDerivAt.hasDerivAt).deriv
      · rw [deriv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd]; simp
    rw [heq]; exact hfd.clm_apply contDiffAt_const
  have hd0 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  have hslope : Tendsto (fun h : ℝ => (deriv f (x₀ + h) - deriv f x₀) / h) (𝓝[>] 0)
      (𝓝 (deriv (deriv f) x₀)) := by
    have h1 := (hf'_c1.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h1
  have hev_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < deriv f (x₀ + h) := by
    have h1 := hslope.eventually (lt_mem_nhds hpos)
    filter_upwards [h1, self_mem_nhdsWithin] with h hh hpos_h
    rw [hd0, sub_zero, div_pos_iff_of_pos_right hpos_h] at hh
    exact hh
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨s, hs_nhds, hf_on⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.mp hs_nhds
  set δ : ℝ := min (min δ₁ δ₂) δ₃ / 2
  have hδ : 0 < δ := half_pos (lt_min (lt_min hδ₁ hδ₂) hδ₃)
  have hstrict : StrictMonoOn f (Set.Icc x₀ (x₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₀ (x₀ + δ)) ?_ ?_
    · refine ((hf_on.mono hball₃).continuousOn).mono fun x hx => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have : δ ≤ δ₃ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two; linarith [hx.2]
    · intro x hx
      rw [interior_Icc] at hx
      have hdist : dist (x - x₀) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hx.1)]
        have : δ ≤ δ₁ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
        linarith [hx.2]
      simpa [add_sub_cancel] using hball₁ ⟨Metric.mem_ball.mpr hdist, sub_pos.mpr hx.1⟩
  have hlt : f x₀ < f (x₀ + δ) := hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hle : f (x₀ + δ) ≤ f x₀ := hball₂ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    have : δ ≤ δ₂ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two; linarith)
  linarith

/-- **Maximum Principle (`limsup` boundary form):** If `u` is `C²` harmonic on a bounded open set
`W ⊆ ℂ` and `limsup_{z → q, z ∈ W} u z ≤ M` at every `q ∈ frontier W`, then `u z ≤ M` on `W`. -/
theorem max_principle_harmonic_limsup {W : Set ℂ} (hW_open : IsOpen W)
    (hW_bdd : Bornology.IsBounded W) {u : ℂ → ℝ} (hu : IsHarmonicOn u W) {M : ℝ}
    (hbdry : ∀ q ∈ frontier W, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ W, dist z q < δ → u z ≤ M + ε) :
    ∀ z ∈ W, u z ≤ M := by
  intro z₀ hz₀
  obtain ⟨R, hR⟩ := hW_bdd.subset_closedBall (0 : ℂ)
  set R₁ : ℝ := max R 1
  have hW_norm : ∀ z ∈ W, ‖z‖ ^ 2 ≤ R₁ ^ 2 := fun z hz => by
    have h1 := Metric.mem_closedBall.mp (hR hz); rw [dist_zero_right] at h1
    exact pow_le_pow_left₀ (norm_nonneg z) (h1.trans (le_max_left R 1)) 2
  -- For any `ε > 0`, show `u z₀ + ε * ‖z₀‖² ≤ M + ε * (R₁² + 1)`!
  suffices hε : ∀ ε : ℝ, 0 < ε → u z₀ ≤ M + ε * (R₁ ^ 2 + 2) by
    by_contra hgt; push Not at hgt
    set ε : ℝ := (u z₀ - M) / (2 * (R₁ ^ 2 + 2))
    have h1 := hε ε (div_pos (sub_pos.mpr hgt) (by positivity))
    have h2 : ε * (R₁ ^ 2 + 2) = (u z₀ - M) / 2 := by
      dsimp [ε]; field_simp [(show R₁ ^ 2 + 2 ≠ 0 by positivity)]
    linarith
  intro ε hε
  let v : ℂ → ℝ := fun z => u z + ε * ‖z‖ ^ 2
  -- Check `v` is bounded above on `W` (since `closure W` is compact and `v` is bounded near every `q ∈ frontier W` and continuous on `W`)
  have hv_bdd : BddAbove (v '' W) := by
    -- Cover compact `closure W` by open balls on which `v` is bounded above!
    have hloc_bdd : ∀ q ∈ closure W, ∃ r > 0, ∃ B : ℝ, ∀ z ∈ W ∩ Metric.ball q r, v z ≤ B := by
      intro q hq
      by_cases hqW : q ∈ W
      · obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hW_open q hqW
        have hcont_v : ContinuousOn v (Metric.closedBall q (r / 2)) :=
          ((isHarmonicOn_continuousOn hu).mono ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hbr)).add
            (continuousOn_const.mul (continuous_norm.continuousOn.pow 2))
        obtain ⟨B, hB⟩ := (isCompact_closedBall q (r / 2)).exists_bound_of_continuousOn hcont_v
        exact ⟨r / 2, half_pos hr, B, fun z hz =>
          (le_abs_self (v z)).trans (by simpa [Real.norm_eq_abs] using hB z (Metric.ball_subset_closedBall hz.2))⟩
      · have hqF : q ∈ frontier W := ⟨hq, by rwa [hW_open.interior_eq]⟩
        obtain ⟨δ, hδ, hδ_bd⟩ := hbdry q hqF 1 zero_lt_one
        refine ⟨δ, hδ, M + 1 + ε * R₁ ^ 2, fun z hz => ?_⟩
        have h1 := hδ_bd z hz.1 (Metric.mem_ball.mp hz.2)
        have h2 := hW_norm z hz.1
        dsimp only [v]; nlinarith
    choose r_fn hr_pos B_fn hB_fn using hloc_bdd
    have hcl_comp : IsCompact (closure W) :=
      (isCompact_closedBall (0 : ℂ) R₁).of_isClosed_subset isClosed_closure
        (closure_minimal (fun z hz => by
          have := Metric.mem_closedBall.mp (hR hz)
          exact Metric.mem_closedBall.mpr (this.trans (le_max_left R 1))) isClosed_closedBall)
    let Uq : {q // q ∈ closure W} → Set ℂ := fun q => Metric.ball q.1 (r_fn q.1 q.2)
    have hcov : closure W ⊆ ⋃ q : {q // q ∈ closure W}, Uq q := fun q hq =>
      Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr_pos q hq)⟩
    obtain ⟨s, hs⟩ := hcl_comp.elim_finite_subcover Uq (fun _ => Metric.isOpen_ball) hcov
    refine ⟨s.sup' (by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have := hs (subset_closure hz₀); simp [hempty] at this) (fun q => B_fn q.1 q.2), ?_⟩
    rintro _ ⟨z, hzW, rfl⟩
    rcases Set.mem_iUnion₂.mp (hs (subset_closure hzW)) with ⟨q, hqs, hzq⟩
    exact (hB_fn q.1 q.2 z ⟨hzW, hzq⟩).trans (Finset.le_sup' (fun q : {q // q ∈ closure W} => B_fn q.1 q.2) hqs)
  set S : ℝ := sSup (v '' W)
  have hS_ne : (v '' W).Nonempty := ⟨v z₀, z₀, hz₀, rfl⟩
  -- Pick sequence `z_n ∈ W` with `v (z_n) → S`; extract convergent subsequence `z_{φ n} → q ∈ closure W`!
  have hex_seq : ∀ n : ℕ, ∃ z ∈ W, S - 1 / ((n : ℝ) + 1) < v z := fun n => by
    have hlt : S - 1 / ((n : ℝ) + 1) < sSup (v '' W) := by
      dsimp only [S]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rcases exists_lt_of_lt_csSup hS_ne hlt with ⟨_, ⟨z, hzW, rfl⟩, hzgt⟩
    exact ⟨z, hzW, hzgt⟩
  choose zn hznW hzn_gt using hex_seq
  have hcl_comp : IsCompact (closure W) :=
    (isCompact_closedBall (0 : ℂ) R₁).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => by
        have := Metric.mem_closedBall.mp (hR hz)
        exact Metric.mem_closedBall.mpr (this.trans (le_max_left R 1))) isClosed_closedBall)
  obtain ⟨q, hq_cl, φ, hφ_mono, hφ_tend⟩ := hcl_comp.isSeqCompact (fun n => subset_closure (hznW n))
  have hv_tend : Tendsto (fun n => v (zn (φ n))) atTop (𝓝 S) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => S - 1 / ((φ n : ℝ) + 1))
      (h := fun _ => S) ?_ tendsto_const_nhds (fun n => (hzn_gt (φ n)).le)
      (fun n => le_csSup hv_bdd ⟨zn (φ n), hznW (φ n), rfl⟩)
    have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub (ht0.comp hφ_mono.tendsto_atTop)
  -- `q` CANNOT be in `W`, because `Δ v = 4 ε > 0` contradicts interior local max!
  have hq_notW : q ∉ W := by
    intro hqW
    have hv_cont_q : ContinuousAt v q :=
      ((isHarmonicOn_continuousOn hu).continuousAt (hW_open.mem_nhds hqW)).add
        (continuousAt_const.mul (continuous_norm.continuousAt.pow 2))
    have hvq_eq : v q = S := tendsto_nhds_unique (hv_cont_q.tendsto.comp hφ_tend) hv_tend
    have hmax_v : IsLocalMax v q := by
      filter_upwards [hW_open.mem_nhds hqW] with z hzW
      rw [hvq_eq]; exact le_csSup hv_bdd ⟨z, hzW, rfl⟩
    -- 1D restrictions in `x` and `y` have local max at `q.re` and `q.im`, so `v_{xx} ≤ 0` and `v_{yy} ≤ 0`!
    have hmax_x : IsLocalMax (fun x : ℝ => v (toC (x, q.im))) q.re := by
      have hcont : ContinuousAt (fun x : ℝ => toC (x, q.im)) q.re :=
        continuous_toC.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
      have hpre := hcont.preimage_mem_nhds (by rwa [toC_re_im])
      filter_upwards [hpre] with x hx
      simpa [toC_re_im] using hx
    have hmax_y : IsLocalMax (fun y : ℝ => v (toC (q.re, y))) q.im := by
      have hcont : ContinuousAt (fun y : ℝ => toC (q.re, y)) q.im :=
        continuous_toC.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hpre := hcont.preimage_mem_nhds (by rwa [toC_re_im])
      filter_upwards [hpre] with y hy
      simpa [toC_re_im] using hy
    have hv_c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => v (toC p)) (ofC q) := by
      have hnorm_eq : ∀ p : ℝ × ℝ, ‖toC p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := fun p => by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]
      have heq : (fun p : ℝ × ℝ => v (toC p)) = fun p => u (toC p) + ε * (p.1 ^ 2 + p.2 ^ 2) := by
        ext p; simp only [v, hnorm_eq p]
      rw [heq]; exact (hu.2 q hqW).1.add (contDiffAt_const.mul ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)))
    have hvxx_le : deriv (fun x : ℝ => deriv (fun x' : ℝ => v (toC (x', q.im))) x) q.re ≤ 0 :=
      deriv_deriv_nonpos_of_isLocalMax
        (ContDiffAt.comp (g := fun p => v (toC p)) q.re hv_c2 (contDiffAt_id.prodMk contDiffAt_const)) hmax_x
    have hvyy_le : deriv (fun y : ℝ => deriv (fun y' : ℝ => v (toC (q.re, y'))) y) q.im ≤ 0 :=
      deriv_deriv_nonpos_of_isLocalMax
        (ContDiffAt.comp (g := fun p => v (toC p)) q.im hv_c2 (contDiffAt_const.prodMk contDiffAt_id)) hmax_y
    -- Compute `v_{xx} + v_{yy} = u_{xx} + u_{yy} + 4 * ε = 4 * ε > 0`!
    have hlap_v : deriv (fun x : ℝ => deriv (fun x' : ℝ => v (toC (x', q.im))) x) q.re +
        deriv (fun y : ℝ => deriv (fun y' : ℝ => v (toC (q.re, y'))) y) q.im = 4 * ε := by
      have hnorm_x : ∀ x : ℝ, v (toC (x, q.im)) = u (toC (x, q.im)) + ε * (x ^ 2 + q.im ^ 2) := fun x => by
        dsimp only [v]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]
      have hnorm_y : ∀ y : ℝ, v (toC (q.re, y)) = u (toC (q.re, y)) + ε * (q.re ^ 2 + y ^ 2) := fun y => by
        dsimp only [v]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]
      have hx_open : IsOpen ((fun x : ℝ => toC (x, q.im)) ⁻¹' W) :=
        hW_open.preimage (continuous_toC.comp (continuous_id.prodMk continuous_const))
      have hy_open : IsOpen ((fun y : ℝ => toC (q.re, y)) ⁻¹' W) :=
        hW_open.preimage (continuous_toC.comp (continuous_const.prodMk continuous_id))
      have hdx : (fun x : ℝ => deriv (fun x' : ℝ => v (toC (x', q.im))) x) =ᶠ[𝓝 q.re]
          fun x : ℝ => deriv (fun x' : ℝ => u (toC (x', q.im))) x + 2 * ε * x := by
        filter_upwards [hx_open.mem_nhds (by show toC (q.re, q.im) ∈ W; rwa [toC_re_im])] with x hx
        have hfun : (fun x' : ℝ => v (toC (x', q.im))) = fun x' => u (toC (x', q.im)) + ε * (x' ^ 2 + q.im ^ 2) :=
          funext hnorm_x
        rw [hfun]
        have hu_d : DifferentiableAt ℝ (fun x' => u (toC (x', q.im))) x := by
          have h1 := (hu.2 (toC (x, q.im)) hx).1; rw [ofC_toC] at h1
          exact (ContDiffAt.comp (g := fun p => u (toC p)) x h1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
        have hp_d : HasDerivAt (fun x' : ℝ => ε * (x' ^ 2 + q.im ^ 2)) (2 * ε * x) x := by
          have h1 : HasDerivAt (fun x' : ℝ => x' ^ 2 + q.im ^ 2) (2 * x) x := by
            simpa [pow_one] using ((hasDerivAt_id x).pow 2).add_const (q.im ^ 2)
          simpa [mul_comm, mul_assoc, mul_left_comm] using h1.const_mul ε
        exact (hu_d.hasDerivAt.add hp_d).deriv
      have hdy : (fun y : ℝ => deriv (fun y' : ℝ => v (toC (q.re, y'))) y) =ᶠ[𝓝 q.im]
          fun y : ℝ => deriv (fun y' : ℝ => u (toC (q.re, y'))) y + 2 * ε * y := by
        filter_upwards [hy_open.mem_nhds (by show toC (q.re, q.im) ∈ W; rwa [toC_re_im])] with y hy
        have hfun : (fun y' : ℝ => v (toC (q.re, y'))) = fun y' => u (toC (q.re, y')) + ε * (q.re ^ 2 + y' ^ 2) :=
          funext hnorm_y
        rw [hfun]
        have hu_d : DifferentiableAt ℝ (fun y' => u (toC (q.re, y'))) y := by
          have h1 := (hu.2 (toC (q.re, y)) hy).1; rw [ofC_toC] at h1
          exact (ContDiffAt.comp (g := fun p => u (toC p)) y h1 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
        have hp_d : HasDerivAt (fun y' : ℝ => ε * (q.re ^ 2 + y' ^ 2)) (2 * ε * y) y := by
          have h1 : HasDerivAt (fun y' : ℝ => q.re ^ 2 + y' ^ 2) (2 * y) y := by
            simpa [pow_one] using ((hasDerivAt_id y).pow 2).const_add (q.re ^ 2)
          simpa [mul_comm, mul_assoc, mul_left_comm] using h1.const_mul ε
        exact (hu_d.hasDerivAt.add hp_d).deriv
      have hd2_1d : ∀ f : ℝ → ℝ, ∀ x₀ : ℝ, ContDiffAt ℝ 2 f x₀ → DifferentiableAt ℝ (deriv f) x₀ := fun f x₀ hf => by
        have hfd := hf.fderiv_right (m := 1) (by norm_num)
        have heq : deriv f = fun x => fderiv ℝ f x 1 := by
          ext x; by_cases hd : DifferentiableAt ℝ f x
          · exact (hd.hasFDerivAt.hasDerivAt).deriv
          · rw [deriv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd]; simp
        rw [heq]; exact (hfd.clm_apply contDiffAt_const).differentiableAt (by norm_num)
      have hux_d : DifferentiableAt ℝ (deriv (fun x' => u (toC (x', q.im)))) q.re :=
        hd2_1d _ _ (ContDiffAt.comp (g := fun p => u (toC p)) q.re (hu.2 q hqW).1 (contDiffAt_id.prodMk contDiffAt_const))
      have huy_d : DifferentiableAt ℝ (deriv (fun y' => u (toC (q.re, y')))) q.im :=
        hd2_1d _ _ (ContDiffAt.comp (g := fun p => u (toC p)) q.im (hu.2 q hqW).1 (contDiffAt_const.prodMk contDiffAt_id))
      have hlin_x : HasDerivAt (fun x : ℝ => 2 * ε * x) (2 * ε) q.re := by
        simpa using (hasDerivAt_id q.re).const_mul (2 * ε)
      have hlin_y : HasDerivAt (fun y : ℝ => 2 * ε * y) (2 * ε) q.im := by
        simpa using (hasDerivAt_id q.im).const_mul (2 * ε)
      rw [hdx.deriv_eq, hdy.deriv_eq, deriv_fun_add hux_d hlin_x.differentiableAt, hlin_x.deriv,
        deriv_fun_add huy_d hlin_y.differentiableAt, hlin_y.deriv]
      linarith [(hu.2 q hqW).2]
    linarith
  -- Therefore `q ∈ frontier W`, so `S ≤ M + ε + ε * R₁²`!
  have hqF : q ∈ frontier W := ⟨hq_cl, by rwa [hW_open.interior_eq]⟩
  obtain ⟨δ, hδ, hδ_bd⟩ := hbdry q hqF ε hε
  have hS_le : S ≤ M + ε + ε * R₁ ^ 2 := by
    refine le_of_tendsto hv_tend ?_
    filter_upwards [hφ_tend.eventually (Metric.ball_mem_nhds q hδ)] with n hn
    have h1 := hδ_bd (zn (φ n)) (hznW (φ n)) (Metric.mem_ball.mp hn)
    have h2 := hW_norm (zn (φ n)) (hznW (φ n))
    dsimp only [v]; nlinarith
  have hvz₀_le : v z₀ ≤ S := le_csSup hv_bdd ⟨z₀, hz₀, rfl⟩
  dsimp only [v] at hvz₀_le
  nlinarith [sq_nonneg ‖z₀‖]

/-! ### 3. Disk Mean Value Property (with or without a removable puncture) -/

set_option maxHeartbeats 4000000 in
/-- Boundary continuity of the Poisson integral of a continuous function on `sphere 0 r`. -/
lemma poissonIntegral_tendsto_sphere {h : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hh_cont : ContinuousOn h (Metric.sphere 0 r)) {q : ℂ} (hq : q ∈ Metric.sphere (0 : ℂ) r) :
    Tendsto (fun w => Real.circleAverage (poissonKernel 0 w • h) 0 r)
      (𝓝[Metric.ball 0 r] q) (𝓝 (h q)) := by
  have hci_h : CircleIntegrable h 0 r := hh_cont.circleIntegrable hr.le
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hh_cont
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_q := hh_cont q hq
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousWithinAt_iff.mp hcont_q (ε / 3) (by positivity)
  set η : ℝ := min (δ / 2) (ε * δ ^ 2 / (48 * r * M))
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds q hη_pos] with w hwq hwb
  have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hwb
  have hcont_pk : ContinuousOn (poissonKernel 0 w) (Metric.sphere 0 r) := by
    have heq_pk : Set.EqOn (poissonKernel 0 w) (fun z => (r ^ 2 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2) (Metric.sphere 0 r) := by
      intro z hz
      have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      simp [poissonKernel_def, hz_norm]
    refine (ContinuousOn.div continuousOn_const ((continuousOn_id.sub continuousOn_const).norm.pow 2)
      fun z hz h0 => ?_).congr heq_pk
    have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hzw : z = w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    subst hzw; linarith
  have hci_pk : CircleIntegrable (poissonKernel 0 w) 0 r := hcont_pk.circleIntegrable hr.le
  have hpk_pos : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, 0 ≤ poissonKernel 0 w z := fun z hz => by
    rw [abs_of_pos hr] at hz
    have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [poissonKernel_def]
    simp only [sub_zero, hz_norm]
    exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
  have hpk_one : Real.circleAverage (poissonKernel 0 w) 0 r = 1 := by
    have h1 := (diffContOnCl_const (c := (1 : ℂ)) (s := Metric.ball (0 : ℂ) r)).circleAverage_poissonKernel_smul hwb
    have hre : Complex.reCLM (Real.circleAverage (fun z => poissonKernel 0 w z • (1 : ℂ)) 0 r) = 1 := by
      change (Real.circleAverage (poissonKernel 0 w • fun _ => (1 : ℂ)) 0 r).re = 1
      rw [h1]; rfl
    have hci_pk1 : CircleIntegrable (fun z => poissonKernel 0 w z • (1 : ℂ)) 0 r :=
      (hcont_pk.smul continuousOn_const).circleIntegrable hr.le
    rw [← Complex.reCLM.circleAverage_comp_comm hci_pk1] at hre
    simpa [Function.comp_def, Complex.real_smul] using hre
  have hci1 : CircleIntegrable (poissonKernel 0 w • h) 0 r := (hcont_pk.smul hh_cont).circleIntegrable hr.le
  have hci2 : CircleIntegrable (fun z => poissonKernel 0 w z * h q) 0 r :=
    (hcont_pk.mul continuousOn_const).circleIntegrable hr.le
  have hdiff_eq : Real.circleAverage (poissonKernel 0 w • h) 0 r - h q =
      Real.circleAverage (fun z => poissonKernel 0 w z * (h z - h q)) 0 r := by
    have hconst : h q = Real.circleAverage (fun z => poissonKernel 0 w z * h q) 0 r := by
      have : (fun z => poissonKernel 0 w z * h q) = h q • poissonKernel 0 w := by
        ext z; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [this, Real.circleAverage_smul, hpk_one, smul_eq_mul, mul_one]
    conv_lhs => rw [hconst]
    rw [← Real.circleAverage_sub hci1 hci2]
    congr 1; ext z; simp [smul_eq_mul, mul_sub]
  have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) |r|,
      |poissonKernel 0 w z * (h z - h q)| ≤ (ε / 3) * poissonKernel 0 w z + ε / 3 := by
    intro z hz
    rw [abs_of_pos hr] at hz
    have hpk_nn : 0 ≤ poissonKernel 0 w z := hpk_pos z (by rwa [abs_of_pos hr])
    rw [abs_mul, abs_of_nonneg hpk_nn]
    by_cases hclose : dist z q < δ
    · have h1 : |h z - h q| < ε / 3 := by simpa [Real.dist_eq] using hδ_spec hz hclose
      have h2 : poissonKernel 0 w z * |h z - h q| ≤ poissonKernel 0 w z * (ε / 3) :=
        mul_le_mul_of_nonneg_left h1.le hpk_nn
      linarith
    · push Not at hclose
      have hzw_lb : δ / 2 ≤ ‖z - w‖ := by
        have hwq' : dist w q < δ / 2 := (Metric.mem_ball.mp hwq).trans_le (min_le_left _ _)
        have htri := dist_triangle z w q
        rw [dist_eq_norm, dist_eq_norm] at htri; linarith [dist_eq_norm z q]
      have hrw_ub : r ^ 2 - ‖w‖ ^ 2 ≤ 2 * r * η := by
        have hwq' : ‖q - w‖ < η := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hwq
        have hq_norm : ‖q‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hq
        have h1 : r - ‖w‖ ≤ ‖q - w‖ := by rw [← hq_norm]; exact norm_sub_norm_le q w
        have h2 : r - ‖w‖ ≤ η := h1.trans hwq'.le
        have h3 : r + ‖w‖ ≤ 2 * r := by linarith
        nlinarith [sub_nonneg.mpr hw_lt.le]
      have hpk_le : poissonKernel 0 w z ≤ 2 * r * η / (δ / 2) ^ 2 := by
        have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        rw [poissonKernel_def]; simp only [sub_zero, hz_norm]
        exact (div_le_div_of_nonneg_right hrw_ub (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
      have hhq_bd : |h z - h q| ≤ 2 * M := by
        have h1 : |h z| ≤ M := (show |h z| ≤ M₀ by simpa [Real.norm_eq_abs] using hM₀ z hz).trans (le_max_left _ _)
        have h2 : |h q| ≤ M := (show |h q| ≤ M₀ by simpa [Real.norm_eq_abs] using hM₀ q hq).trans (le_max_left _ _)
        have h3 := abs_sub_le (h z) 0 (h q)
        simp only [sub_zero, zero_sub, abs_neg] at h3
        linarith
      have hη_le : η ≤ ε * δ ^ 2 / (48 * r * M) := min_le_right _ _
      have hprod_le : 2 * r * η / (δ / 2) ^ 2 * (2 * M) ≤ ε / 3 := by
        have h1 : 2 * r * η / (δ / 2) ^ 2 * (2 * M) = (16 * r * M / δ ^ 2) * η := by
          field_simp [hδ.ne']; ring
        rw [h1]
        calc (16 * r * M / δ ^ 2) * η ≤ (16 * r * M / δ ^ 2) * (ε * δ ^ 2 / (48 * r * M)) :=
              mul_le_mul_of_nonneg_left hη_le (by positivity)
          _ = ε / 3 := by field_simp [hδ.ne', hr.ne', hM_pos.ne']; ring
      have hmul : poissonKernel 0 w z * |h z - h q| ≤ 2 * r * η / (δ / 2) ^ 2 * (2 * M) :=
        mul_le_mul hpk_le hhq_bd (abs_nonneg _) (by positivity)
      linarith [mul_nonneg (show 0 ≤ ε / 3 by positivity) hpk_nn]
  have hci_diff : CircleIntegrable (fun z => poissonKernel 0 w z * (h z - h q)) 0 r :=
    (hcont_pk.mul (hh_cont.sub continuousOn_const)).circleIntegrable hr.le
  have hci_smul : CircleIntegrable ((ε / 3) • poissonKernel 0 w) 0 r :=
    (continuousOn_const.smul hcont_pk).circleIntegrable hr.le
  have hci_ub : CircleIntegrable (fun z => (ε / 3) * poissonKernel 0 w z + ε / 3) 0 r :=
    hci_smul.add (circleIntegrable_const _ _ _)
  have hub_val : Real.circleAverage (fun z => (ε / 3) * poissonKernel 0 w z + ε / 3) 0 r = 2 * ε / 3 := by
    change Real.circleAverage (((ε / 3) • poissonKernel 0 w) + fun _ => ε / 3) 0 r = 2 * ε / 3
    rw [Real.circleAverage_add hci_smul (circleIntegrable_const _ _ _),
      Real.circleAverage_smul, hpk_one, Real.circleAverage_const, smul_eq_mul]
    ring
  have hupper : Real.circleAverage (fun z => poissonKernel 0 w z * (h z - h q)) 0 r ≤ 2 * ε / 3 := by
    rw [← hub_val]
    exact Real.circleAverage_mono hci_diff hci_ub fun z hz => (abs_le.mp (hpt z hz)).2
  have hlower : -(2 * ε / 3) ≤ Real.circleAverage (fun z => poissonKernel 0 w z * (h z - h q)) 0 r := by
    have hci_lb : CircleIntegrable ((-1 : ℝ) • fun z => (ε / 3) * poissonKernel 0 w z + ε / 3) 0 r :=
      hci_ub.smul (-1 : ℝ)
    have hle := Real.circleAverage_mono hci_lb hci_diff fun z hz => by
      have := (abs_le.mp (hpt z hz)).1; simpa [Pi.smul_apply, smul_eq_mul] using this
    rw [Real.circleAverage_smul, hub_val, smul_eq_mul] at hle
    linarith
  rw [Real.dist_eq, hdiff_eq, abs_lt]
  constructor <;> linarith

/-- **Removable-singularity circular MVP on the unit disk:**
If `h : ℂ → ℝ` is bounded and `C²` harmonic on `ball 0 1 \ {w₀}` (with `w₀ ∈ ball 0 1, w₀ ≠ 0`),
then for every `r ∈ (‖w₀‖, 1)`, `h 0 = (2π)⁻¹ ∫₀^{2π} h(r e^{iθ}) dθ`. -/
theorem disk_mvp_of_punctured_harmonic {h : ℂ → ℝ} {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1)
    (hw₀_ne : w₀ ≠ 0) (hh : IsHarmonicOn h (Metric.ball 0 1 \ {w₀}))
    {B : ℝ} (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {w₀}, |h w| ≤ B)
    {r : ℝ} (hr1 : ‖w₀‖ < r) (hr2 : r < 1) :
    h 0 = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), h ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
  have hr_pos : 0 < r := (norm_pos_iff.mpr hw₀_ne).trans hr1
  have hsph_sub : Metric.sphere (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 \ {w₀} := fun z hz => by
    have hzn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    refine ⟨by simpa [Metric.mem_ball, dist_zero_right, hzn] using hr2, fun heq => by subst heq; linarith⟩
  have hh_cont_sph : ContinuousOn h (Metric.sphere 0 r) := (isHarmonicOn_continuousOn hh).mono hsph_sub
  let P : ℂ → ℝ := fun w => Real.circleAverage (poissonKernel 0 w • h) 0 r
  have hP_harm : IsHarmonicOn P (Metric.ball 0 r) := by
    let H : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (h ζ : ℂ)) 0 r
    have hci_hc : CircleIntegrable (fun ζ => (h ζ : ℂ)) 0 r :=
      (Complex.continuous_ofReal.comp_continuousOn hh_cont_sph).circleIntegrable hr_pos.le
    have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 r) := by
      have h1 := differentiableOn_circleAverage_herglotzRieszKernel_smul hci_hc
      have hsub : Metric.ball (0 : ℂ) r ⊆ (Metric.sphere (0 : ℂ) |r|)ᶜ := fun w hw hsph => by
        rw [abs_of_pos hr_pos] at hsph
        linarith [Metric.mem_ball.mp hw, Metric.mem_sphere.mp hsph]
      exact h1.mono hsub
    have hP_eq : Set.EqOn P (fun w => (H w).re) (Metric.ball 0 r) := by
      intro w hw
      have hw_ns : w ∉ Metric.sphere (0 : ℂ) |r| := fun hsph => by
        rw [abs_of_pos hr_pos] at hsph; linarith [Metric.mem_ball.mp hw, Metric.mem_sphere.mp hsph]
      have heq := re_circleAverage_herglotzRieszKernel_smul (hh_cont_sph.circleIntegrable hr_pos.le) hw_ns
      dsimp only [P, H]
      rw [heq]
      congr 1; ext ζ; simp [poissonKernel_eq_re_herglotzRieszKernel]
    have hH_re := isHarmonicOn_re_of_holo Metric.isOpen_ball hH_diff
    -- Transfer `IsHarmonicOn` along `Set.EqOn` on open `ball 0 r`
    refine ⟨Metric.isOpen_ball, fun z hz => ?_⟩
    have hev : (fun p : ℝ × ℝ => P (toC p)) =ᶠ[𝓝 (ofC z)] fun p : ℝ × ℝ => (H (toC p)).re := by
      filter_upwards [(Metric.isOpen_ball.preimage continuous_toC).mem_nhds (by show toC (ofC z) ∈ Metric.ball 0 r; rwa [toC_ofC])] with p hp
      exact hP_eq hp
    have hx_ev : (fun x : ℝ => deriv (fun x' : ℝ => P (toC (x', z.im))) x) =ᶠ[𝓝 z.re]
        fun x : ℝ => deriv (fun x' : ℝ => (H (toC (x', z.im))).re) x := by
      have hop : IsOpen ((fun x : ℝ => toC (x, z.im)) ⁻¹' Metric.ball (0 : ℂ) r) :=
        Metric.isOpen_ball.preimage (continuous_toC.comp (continuous_id.prodMk continuous_const))
      filter_upwards [hop.mem_nhds (by show toC (z.re, z.im) ∈ Metric.ball 0 r; rwa [toC_re_im])] with x hx
      exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hop.mem_nhds hx) fun x' hx' => hP_eq hx')
    have hy_ev : (fun y : ℝ => deriv (fun y' : ℝ => P (toC (z.re, y'))) y) =ᶠ[𝓝 z.im]
        fun y : ℝ => deriv (fun y' : ℝ => (H (toC (z.re, y'))).re) y := by
      have hop : IsOpen ((fun y : ℝ => toC (z.re, y)) ⁻¹' Metric.ball (0 : ℂ) r) :=
        Metric.isOpen_ball.preimage (continuous_toC.comp (continuous_const.prodMk continuous_id))
      filter_upwards [hop.mem_nhds (by show toC (z.re, z.im) ∈ Metric.ball 0 r; rwa [toC_re_im])] with y hy
      exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hop.mem_nhds hy) fun y' hy' => hP_eq hy')
    refine ⟨(hH_re.2 z hz).1.congr_of_eventuallyEq hev, ?_⟩
    rw [hx_ev.deriv_eq, hy_ev.deriv_eq]
    exact (hH_re.2 z hz).2
  -- Show `h 0 = P 0` via `max_principle_harmonic_limsup` on `W := ball 0 r \ {w₀}` for `± (h - P) + δ * log (‖w - w₀‖ / 2)`!
  set W : Set ℂ := Metric.ball (0 : ℂ) r \ {w₀}
  have hW_open : IsOpen W := Metric.isOpen_ball.sdiff isClosed_singleton
  have hW_bdd : Bornology.IsBounded W := Metric.isBounded_ball.subset Set.sdiff_subset
  have hW_sub_dom : W ⊆ Metric.ball (0 : ℂ) 1 \ {w₀} := Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hr2.le)
  have h0_W : (0 : ℂ) ∈ W := ⟨Metric.mem_ball_self hr_pos, hw₀_ne.symm⟩
  have hP_bd : ∀ w ∈ Metric.ball (0 : ℂ) r, |P w| ≤ max B 0 := by
    intro w hw
    have h1 : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, |h z| ≤ max B 0 := fun z hz => by
      rw [abs_of_pos hr_pos] at hz; exact (hbd z (hsph_sub hz)).trans (le_max_left _ _)
    have hpk_nn : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, 0 ≤ poissonKernel 0 w z := fun z hz => by
      rw [abs_of_pos hr_pos] at hz
      have hzn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hwn : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [poissonKernel_def]; simp only [sub_zero, hzn]; exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
    have hcont_pk : ContinuousOn (poissonKernel 0 w) (Metric.sphere 0 r) := by
      have heq_pk : Set.EqOn (poissonKernel 0 w) (fun z => (r ^ 2 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2) (Metric.sphere 0 r) := by
        intro z hz; have hzn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        simp [poissonKernel_def, hzn]
      refine (ContinuousOn.div continuousOn_const ((continuousOn_id.sub continuousOn_const).norm.pow 2)
        fun z hz h0 => ?_).congr heq_pk
      have hzn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hwn : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hzw : z = w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)); subst hzw; linarith
    have hpk_one : Real.circleAverage (poissonKernel 0 w) 0 r = 1 := by
      have h1' := (diffContOnCl_const (c := (1 : ℂ)) (s := Metric.ball (0 : ℂ) r)).circleAverage_poissonKernel_smul hw
      have hre : Complex.reCLM (Real.circleAverage (fun z => poissonKernel 0 w z • (1 : ℂ)) 0 r) = 1 := by
        change (Real.circleAverage (poissonKernel 0 w • fun _ => (1 : ℂ)) 0 r).re = 1
        rw [h1']; rfl
      have hci_pk1 : CircleIntegrable (fun z => poissonKernel 0 w z • (1 : ℂ)) 0 r :=
        (hcont_pk.smul continuousOn_const).circleIntegrable hr_pos.le
      rw [← Complex.reCLM.circleAverage_comp_comm hci_pk1] at hre
      simpa [Function.comp_def, Complex.real_smul] using hre
    have hci_pkh : CircleIntegrable (poissonKernel 0 w • h) 0 r := (hcont_pk.smul hh_cont_sph).circleIntegrable hr_pos.le
    rw [abs_le]
    constructor
    · have hci_lo : CircleIntegrable ((-max B 0) • poissonKernel 0 w) 0 r :=
        (continuousOn_const.smul hcont_pk).circleIntegrable hr_pos.le
      have hle := Real.circleAverage_mono hci_lo hci_pkh fun z hz => by
        have h2 := (abs_le.mp (h1 z hz)).1
        simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using mul_le_mul_of_nonneg_left h2 (hpk_nn z hz)
      rw [Real.circleAverage_smul, hpk_one, smul_eq_mul, mul_one] at hle; exact hle
    · have hci_hi : CircleIntegrable ((max B 0) • poissonKernel 0 w) 0 r :=
        (continuousOn_const.smul hcont_pk).circleIntegrable hr_pos.le
      have hle := Real.circleAverage_mono hci_pkh hci_hi fun z hz => by
        have h2 := (abs_le.mp (h1 z hz)).2
        simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using mul_le_mul_of_nonneg_left h2 (hpk_nn z hz)
      rw [Real.circleAverage_smul, hpk_one] at hle
      simpa [P, smul_eq_mul, mul_one] using hle
  have hcmp : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → sgn * (h 0 - P 0) ≤ 0 := by
    intro sgn hsgn
    suffices hδ : ∀ δ : ℝ, 0 < δ → sgn * (h 0 - P 0) + δ * (Real.log ‖(0 : ℂ) - w₀‖ - Real.log 2) ≤ 0 by
      by_contra hgt; push Not at hgt
      have hlog_neg : Real.log ‖(0 : ℂ) - w₀‖ - Real.log 2 < 0 := by
        have h1 : ‖(0 : ℂ) - w₀‖ < 2 := by
          rw [zero_sub, norm_neg]
          have : ‖w₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₀
          linarith
        exact sub_neg.mpr (Real.log_lt_log (norm_pos_iff.mpr (by simpa using hw₀_ne)) h1)
      set δ : ℝ := (sgn * (h 0 - P 0)) / (2 * (Real.log 2 - Real.log ‖(0 : ℂ) - w₀‖))
      have h1 := hδ δ (div_pos hgt (by linarith))
      have hne_d : Real.log 2 - Real.log ‖(0 : ℂ) - w₀‖ ≠ 0 := by linarith
      have h2 : δ * (Real.log ‖(0 : ℂ) - w₀‖ - Real.log 2) = -(sgn * (h 0 - P 0)) / 2 := by
        dsimp only [δ]
        have hneg : Real.log ‖(0 : ℂ) - w₀‖ - Real.log 2 = -(Real.log 2 - Real.log ‖(0 : ℂ) - w₀‖) := by ring
        rw [hneg]; field_simp [hne_d]
      linarith
    intro δ hδ
    let F : ℂ → ℝ := fun w => sgn * (h w - P w) + δ * (Real.log ‖w - w₀‖ - Real.log 2)
    have hF_harm : IsHarmonicOn F W :=
      isHarmonicOn_add
        (isHarmonicOn_const_mul sgn (isHarmonicOn_sub
          (isHarmonicOn_mono hh hW_open hW_sub_dom) (isHarmonicOn_mono hP_harm hW_open Set.sdiff_subset)))
        (isHarmonicOn_const_mul δ (isHarmonicOn_sub
          (isHarmonicOn_mono (isHarmonicOn_log_norm_sub w₀) hW_open (fun _ hz => hz.2))
          (isHarmonicOn_const _ hW_open)))
    refine max_principle_harmonic_limsup hW_open hW_bdd hF_harm (M := 0) ?_ 0 h0_W
    intro q hq ε hε
    have hq_cl : q ∈ Metric.closedBall (0 : ℂ) r :=
      closure_minimal (Set.sdiff_subset.trans Metric.ball_subset_closedBall) isClosed_closedBall hq.1
    by_cases hqw₀ : q = w₀
    · set M_tot : ℝ := 2 * max B 0 + 1
      set ρ : ℝ := min (1 : ℝ) (2 * Real.exp (-M_tot / δ))
      refine ⟨ρ, lt_min zero_lt_one (by positivity), fun z hzW hdz => ?_⟩
      have h1 : sgn * (h z - P z) ≤ 2 * max B 0 := by
        have ha : |h z| ≤ max B 0 := (hbd z (hW_sub_dom hzW)).trans (le_max_left _ _)
        have hb : |P z| ≤ max B 0 := hP_bd z hzW.1
        rcases hsgn with rfl | rfl <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hb).2]
      have hzw_pos : 0 < ‖z - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzW.2)
      have hzw_lt : ‖z - w₀‖ < 2 * Real.exp (-M_tot / δ) := by
        rw [hqw₀, dist_eq_norm] at hdz; exact hdz.trans_le (min_le_right _ _)
      have hlog_le : Real.log ‖z - w₀‖ - Real.log 2 ≤ -M_tot / δ := by
        rw [← Real.log_div hzw_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        have hlt : ‖z - w₀‖ / 2 < Real.exp (-M_tot / δ) := (div_lt_iff₀ (by norm_num)).mpr (by linarith)
        exact (Real.log_lt_log (by positivity) hlt).le.trans (by rw [Real.log_exp])
      have h2 : δ * (Real.log ‖z - w₀‖ - Real.log 2) ≤ -M_tot := by
        have := mul_le_mul_of_nonneg_left hlog_le hδ.le
        have hrew : δ * (-M_tot / δ) = -M_tot := by field_simp [hδ.ne']
        linarith
      dsimp only [F, M_tot] at h2 ⊢; linarith
    · -- `q ∈ sphere 0 r`!
      have hq_sph : q ∈ Metric.sphere (0 : ℂ) r := by
        rw [Metric.mem_sphere]
        refine le_antisymm (Metric.mem_closedBall.mp hq_cl) ?_
        by_contra hlt; push Not at hlt
        exact hq.2 (hW_open.interior_eq.symm ▸ ⟨Metric.mem_ball.mpr hlt, hqw₀⟩)
      have hh_cont_q : ContinuousAt h q :=
        (isHarmonicOn_continuousOn hh).continuousAt (hh.1.mem_nhds (hsph_sub hq_sph))
      have hP_tend_q := poissonIntegral_tendsto_sphere hr_pos hh_cont_sph hq_sph
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hh_cont_q (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_nhdsWithin_iff.mp
        (Metric.tendsto_nhds.mp hP_tend_q (ε / 2) (half_pos hε))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hzW hdz => ?_⟩
      have ha : |h z - h q| < ε / 2 := by simpa [Real.dist_eq] using h1 (hdz.trans_le (min_le_left _ _))
      have hb : |P z - h q| < ε / 2 := by
        simpa [P, Real.dist_eq] using h2 ⟨Metric.mem_ball.mpr (hdz.trans_le (min_le_right _ _)), hzW.1⟩
      have hzw_le2 : ‖z - w₀‖ ≤ 2 := by
        have hz1 : ‖z‖ < 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hzW.1 : ‖z‖ < r).trans hr2
        have hw1 : ‖w₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₀
        have htri : ‖z - w₀‖ ≤ ‖z‖ + ‖w₀‖ := norm_sub_le z w₀
        linarith
      have hlog_nonpos : Real.log ‖z - w₀‖ - Real.log 2 ≤ 0 :=
        sub_nonpos.mpr (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hzW.2)) hzw_le2)
      have hdiff_lt : sgn * (h z - P z) ≤ ε := by
        rcases hsgn with rfl | rfl <;> linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2, (abs_lt.mp hb).1, (abs_lt.mp hb).2]
      dsimp only [F]; nlinarith
  have h0_eq : h 0 = P 0 := by
    have h1 := hcmp 1 (Or.inl rfl)
    have h2 := hcmp (-1) (Or.inr rfl)
    linarith
  rw [h0_eq]
  dsimp only [P]
  rw [Real.circleAverage_def, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp (Complex.I * θ) := by
    simp [circleMap, mul_comm Complex.I]
  have hpk0 : poissonKernel 0 0 ((r : ℂ) * Complex.exp (Complex.I * θ)) = 1 := by
    rw [poissonKernel_def]
    have hzn : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp only [sub_zero, norm_zero, sq, zero_mul, sub_zero, hzn]
    exact div_self (mul_ne_zero hr_pos.ne' hr_pos.ne')
  change poissonKernel 0 0 (circleMap 0 r θ) * h (circleMap 0 r θ) = h ((r : ℂ) * Complex.exp (Complex.I * θ))
  rw [hcm, hpk0, one_mul]

/-- Same circular MVP without any puncture (simply pick an auxiliary `w₀ = (r/2)` in `ball 0 r`!). -/
theorem disk_mvp_of_harmonic {h : ℂ → ℝ} (hh : IsHarmonicOn h (Metric.ball 0 1))
    {r : ℝ} (hr1 : 0 < r) (hr2 : r < 1) :
    h 0 = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), h ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
  set w₀ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw₀_norm : ‖w₀‖ = r / 2 := by
    dsimp [w₀]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr1)]
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hw₀_norm]; linarith
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw₀_norm; linarith
  have hcb_sub : Metric.closedBall (0 : ℂ) ((r + 1) / 2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ((r + 1) / 2)).exists_bound_of_continuousOn
    ((isHarmonicOn_continuousOn hh).mono hcb_sub)
  set s : ℝ := (r + 1) / 2
  have hs_pos : 0 < s := by positivity
  have hs_lt1 : s < 1 := by dsimp [s]; linarith
  have hr_lt_s : r < s := by dsimp [s]; linarith
  let h_sc : ℂ → ℝ := fun w => h ((s : ℂ) * w)
  have hh_sc : IsHarmonicOn h_sc (Metric.ball 0 1) :=
    isHarmonicOn_comp_holo hh Metric.isOpen_ball (differentiableOn_id.const_mul (s : ℂ)) fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]; nlinarith
  have hbd_sc : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {w₀}, |h_sc w| ≤ max B 0 := fun w hw => by
    have hmem : (s : ℂ) * w ∈ Metric.closedBall (0 : ℂ) s := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_pos]
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw.1
      nlinarith
    have h1 := hB _ hmem; rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hrs_lt1 : r / s < 1 := (div_lt_one hs_pos).mpr hr_lt_s
  have hw₀_lt_rs : ‖w₀‖ < r / s := by
    rw [hw₀_norm, lt_div_iff₀ hs_pos]; nlinarith
  have hmvp := disk_mvp_of_punctured_harmonic hw₀_ball hw₀_ne
    (isHarmonicOn_mono hh_sc (Metric.isOpen_ball.sdiff isClosed_singleton) Set.sdiff_subset)
    hbd_sc hw₀_lt_rs hrs_lt1
  have hs_mul : (s : ℂ) * ((r / s : ℝ) : ℂ) = (r : ℂ) := by
    push_cast; field_simp [hs_pos.ne']
  have h0_eq : h_sc 0 = h 0 := by simp [h_sc]
  rw [← h0_eq, hmvp]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [h_sc, ← mul_assoc, hs_mul]


end

end Conjectures.BrownianBuriedPoints.LandingHarmonicLaw
