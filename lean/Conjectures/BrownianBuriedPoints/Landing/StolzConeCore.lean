import Conjectures.BrownianBuriedPoints.Landing.Defs
import Conjectures.BrownianBuriedPoints.Landing.MakarovRadial
import Mathlib.Analysis.Real.Pi.Bounds
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingStolzCone

open Complex Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open Conjectures.BrownianBuriedPoints.LandingMakarovMGF
open scoped Real

noncomputable section

/-! ### 1. Cayley transform from the upper half-plane `uhp` onto `ball 0 1` -/

/-- Upper half-plane `{z : ℂ | 0 < z.im}`. -/
def uhp : Set ℂ := {z : ℂ | 0 < z.im}

lemma isOpen_uhp : IsOpen uhp := isOpen_lt continuous_const Complex.continuous_im

/-- Cayley map `uhp → ball 0 1` mapping `I ↦ 0`, `0 ↦ exp(I * θ)`, and `I * 2⁻ʲ ↦ dyadR j * exp(I * θ)`. -/
def cayley (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I - z) / (Complex.I + z)

/-- Inverse Cayley map `ball 0 1 → uhp`. -/
def cayleyInv (θ : ℝ) (w : ℂ) : ℂ :=
  Complex.I * (1 - Complex.exp (-Complex.I * (θ : ℂ)) * w) /
    (1 + Complex.exp (-Complex.I * (θ : ℂ)) * w)

lemma cayley_denom_ne_zero {z : ℂ} (hz : z ∈ uhp) : Complex.I + z ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
  have : 0 < z.im := hz
  linarith

lemma cayley_norm_denom_ge_one {z : ℂ} (hz : z ∈ uhp) : 1 ≤ ‖Complex.I + z‖ := by
  have him : 1 ≤ (Complex.I + z).im := by
    simp only [Complex.add_im, Complex.I_im]; have : 0 < z.im := hz; linarith
  exact him.trans (Complex.im_le_norm _)

lemma cayley_one_sub_norm_sq (θ : ℝ) {z : ℂ} (hz : z ∈ uhp) :
    1 - ‖cayley θ z‖ ^ 2 = 4 * z.im / ‖Complex.I + z‖ ^ 2 := by
  have hden : Complex.I + z ≠ 0 := cayley_denom_ne_zero hz
  have hnd : ‖Complex.I + z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  have hnorm_eq : ‖cayley θ z‖ = ‖Complex.I - z‖ / ‖Complex.I + z‖ := by
    unfold cayley
    rw [norm_div, norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm_eq, div_pow]
  have hsq1 : ‖Complex.I + z‖ ^ 2 = z.re ^ 2 + (1 + z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq2 : ‖Complex.I - z‖ ^ 2 = z.re ^ 2 + (1 - z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  field_simp [hnd]
  rw [hsq1, hsq2]; ring

lemma cayley_mem_ball (θ : ℝ) {z : ℂ} (hz : z ∈ uhp) : cayley θ z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have h1 := cayley_one_sub_norm_sq θ hz
  have hpos : 0 < 1 - ‖cayley θ z‖ ^ 2 := by
    rw [h1]; exact div_pos (by have : 0 < z.im := hz; positivity) (sq_pos_of_pos (norm_pos_iff.mpr (cayley_denom_ne_zero hz)))
  nlinarith [norm_nonneg (cayley θ z)]

lemma cayley_hasDerivAt (θ : ℝ) {z : ℂ} (hz : z ∈ uhp) :
    HasDerivAt (cayley θ) (Complex.exp (Complex.I * (θ : ℂ)) * (-2 * Complex.I) / (Complex.I + z) ^ 2) z := by
  have hden : Complex.I + z ≠ 0 := cayley_denom_ne_zero hz
  have hnum : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I - w))
      (Complex.exp (Complex.I * (θ : ℂ)) * (-1)) z :=
    ((hasDerivAt_const z Complex.I).sub (hasDerivAt_id z)).const_mul _ |>.congr_deriv (by ring)
  have hbot : HasDerivAt (fun w : ℂ => Complex.I + w) 1 z := by
    simpa using (hasDerivAt_id z).const_add Complex.I
  exact (hnum.div hbot hden).congr_deriv (by ring)

lemma cayley_differentiableOn (θ : ℝ) : DifferentiableOn ℂ (cayley θ) uhp :=
  fun _ hz => (cayley_hasDerivAt θ hz).differentiableAt.differentiableWithinAt

lemma cayley_norm_deriv (θ : ℝ) {z : ℂ} (hz : z ∈ uhp) :
    ‖deriv (cayley θ) z‖ = 2 / ‖Complex.I + z‖ ^ 2 := by
  rw [(cayley_hasDerivAt θ hz).deriv, norm_div, norm_mul, norm_pow,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]

/-- Exact hyperbolic distortion identity for `cayley θ`:
`‖(cayley θ)' z‖ / (1 - ‖cayley θ z‖²) = 1 / (2 * z.im)` identically on `uhp`! -/
lemma cayley_hyperbolic_ratio (θ : ℝ) {z : ℂ} (hz : z ∈ uhp) :
    ‖deriv (cayley θ) z‖ / (1 - ‖cayley θ z‖ ^ 2) = 1 / (2 * z.im) := by
  rw [cayley_norm_deriv θ hz, cayley_one_sub_norm_sq θ hz]
  have him : z.im ≠ 0 := (show 0 < z.im from hz).ne'
  have hnd : ‖Complex.I + z‖ ≠ 0 := norm_ne_zero_iff.mpr (cayley_denom_ne_zero hz)
  field_simp [him, hnd]; ring

lemma cayley_vertical (θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    cayley θ (Complex.I * (ρ : ℂ)) = (((1 - ρ) / (1 + ρ) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  unfold cayley
  have h1 : Complex.I - Complex.I * (ρ : ℂ) = Complex.I * ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
  have h2 : Complex.I + Complex.I * (ρ : ℂ) = Complex.I * ((1 + ρ : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2]
  have hne : ((1 + ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  push_cast
  field_simp [Complex.I_ne_zero, hne]

lemma cayley_vertical_dyad (θ : ℝ) (j : ℕ) :
    cayley θ (Complex.I * (((2 : ℝ)⁻¹ ^ j : ℝ) : ℂ)) =
      (dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [cayley_vertical θ (by positivity)]; rfl

lemma cayley_bijOn (θ : ℝ) : Set.BijOn (cayley θ) uhp (Metric.ball 0 1) := by
  have hexp_mul : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp_mul' : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    rw [mul_comm]; exact hexp_mul
  refine ⟨fun _ hz => cayley_mem_ball θ hz, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := cayley_denom_ne_zero hz₁
    have h2 := cayley_denom_ne_zero hz₂
    unfold cayley at heq
    have hcancel : (Complex.I - z₁) / (Complex.I + z₁) = (Complex.I - z₂) / (Complex.I + z₂) := by
      have h := congrArg (Complex.exp (-Complex.I * (θ : ℂ)) * ·) heq
      simpa [mul_div_assoc, ← mul_assoc, hexp_mul] using h
    rw [div_eq_div_iff h1 h2] at hcancel
    have hdiff : 2 * Complex.I * (z₂ - z₁) = 0 := by linear_combination hcancel
    have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)).symm
  · intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    set u : ℂ := Complex.exp (-Complex.I * (θ : ℂ)) * w
    have hu1 : ‖u‖ < 1 := by
      dsimp [u]
      rw [norm_mul, show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hw1
    have h1pu : 1 + u ≠ 0 := by
      intro h0
      have : u = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hu1; linarith
    have hz_uhp : cayleyInv θ w ∈ uhp := by
      change 0 < (Complex.I * (1 - u) / (1 + u)).im
      rw [Complex.div_im, ← sub_div]
      have hnum : (Complex.I * (1 - u)).im * (1 + u).re - (Complex.I * (1 - u)).re * (1 + u).im =
          1 - ‖u‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      rw [hnum]
      exact div_pos (by nlinarith [norm_nonneg u]) (Complex.normSq_pos.mpr h1pu)
    refine ⟨cayleyInv θ w, hz_uhp, ?_⟩
    unfold cayley cayleyInv
    have hI : Complex.I + Complex.I * (1 - u) / (1 + u) = 2 * Complex.I / (1 + u) := by
      field_simp [h1pu]; ring
    have hIm : Complex.I - Complex.I * (1 - u) / (1 + u) = 2 * Complex.I * u / (1 + u) := by
      field_simp [h1pu]; ring
    rw [show Complex.exp (-Complex.I * (θ : ℂ)) * w = u from rfl, hI, hIm]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hquot : (2 * Complex.I * u / (1 + u)) / (2 * Complex.I / (1 + u)) = u := by
      field_simp [h1pu, h2I]
    rw [mul_div_assoc, hquot]
    dsimp [u]; rw [← mul_assoc, hexp_mul', one_mul]

lemma cayley_inv_left (θ : ℝ) {z : ℂ} (hz : z ∈ uhp) : cayleyInv θ (cayley θ z) = z := by
  have hden := cayley_denom_ne_zero hz
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold cayleyInv cayley
  have hu : Complex.exp (-Complex.I * (θ : ℂ)) *
      (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I - z) / (Complex.I + z)) =
      (Complex.I - z) / (Complex.I + z) := by
    rw [mul_div_assoc, ← mul_assoc, hexp, one_mul]
  rw [hu]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [hden, h2I]; ring

lemma cayley_norm_tendsto_one_of_real (θ : ℝ) {q : ℂ} (hq : q.im = 0) :
    Tendsto (fun z : ℂ => ‖cayley θ z‖) (𝓝[uhp] q) (𝓝 1) := by
  have hden : Complex.I + q ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [hq] at this
  have hcont : ContinuousAt (fun z : ℂ => ‖cayley θ z‖) q :=
    ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_const.add continuousAt_id) hden).norm
  have hq_norm : ‖cayley θ q‖ = 1 := by
    unfold cayley
    rw [norm_div, norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsq : ‖Complex.I - q‖ ^ 2 = ‖Complex.I + q‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; simp [hq]
    have heq : ‖Complex.I - q‖ = ‖Complex.I + q‖ := by
      nlinarith [norm_nonneg (Complex.I - q), norm_nonneg (Complex.I + q)]
    rw [heq, div_self (norm_ne_zero_iff.mpr hden)]
  rw [← hq_norm]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### 2. Polar UHP coordinates, wide Stolz cone `stolzCone`, and Bloch arc/radial distortion -/

/-- Polar parametrization of `uhp`: `uhpPolar ρ φ_ang = I * ρ * exp(I * φ_ang)`. -/
def uhpPolar (ρ φ_ang : ℝ) : ℂ :=
  Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * (φ_ang : ℂ))

lemma uhpPolar_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (φ_ang : ℝ) : ‖uhpPolar ρ φ_ang‖ = ρ := by
  unfold uhpPolar
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hρ, mul_comm Complex.I (φ_ang : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

lemma uhpPolar_im (ρ φ_ang : ℝ) : (uhpPolar ρ φ_ang).im = ρ * Real.cos φ_ang := by
  unfold uhpPolar
  rw [mul_comm Complex.I (φ_ang : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma uhpPolar_zero (ρ : ℝ) : uhpPolar ρ 0 = Complex.I * (ρ : ℂ) := by
  simp [uhpPolar]

lemma uhpPolar_mem_uhp {ρ φ_ang : ℝ} (hρ : 0 < ρ) (hφ : |φ_ang| < Real.pi / 2) :
    uhpPolar ρ φ_ang ∈ uhp := by
  change 0 < (uhpPolar ρ φ_ang).im
  rw [uhpPolar_im]
  exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hφ).1], (abs_lt.mp hφ).2⟩)

private lemma hasDerivAt_holo_uhpPolar {g : ℂ → ℂ} {θ ρ t : ℝ}
    (hup : uhpPolar ρ t ∈ uhp) (hg : DifferentiableAt ℂ g (cayley θ (uhpPolar ρ t))) :
    HasDerivAt (fun s : ℝ => g (cayley θ (uhpPolar ρ s)))
      (deriv g (cayley θ (uhpPolar ρ t)) * (deriv (cayley θ) (uhpPolar ρ t) * (Complex.I * uhpPolar ρ t))) t := by
  let P : ℂ → ℂ := fun w => Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * w)
  let F : ℂ → ℂ := fun w => cayley θ (P w)
  have hd1 : HasDerivAt P (Complex.I * P (t : ℂ)) (t : ℂ) := by
    have h0 : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul Complex.I
    exact ((h0.cexp).const_mul (Complex.I * (ρ : ℂ))).congr_deriv (by dsimp [P]; ring)
  have hc : HasDerivAt (cayley θ) (deriv (cayley θ) (P (t : ℂ))) (P (t : ℂ)) := by
    have h := cayley_hasDerivAt θ hup; rwa [← h.deriv] at h
  have hd2 : HasDerivAt F (deriv (cayley θ) (P (t : ℂ)) * (Complex.I * P (t : ℂ))) (t : ℂ) :=
    HasDerivAt.comp (t : ℂ) hc hd1
  have hdg : HasDerivAt g (deriv g (F (t : ℂ))) (F (t : ℂ)) := hg.hasDerivAt
  have hd3 : HasDerivAt (fun w : ℂ => g (F w))
      (deriv g (F (t : ℂ)) * (deriv (cayley θ) (P (t : ℂ)) * (Complex.I * P (t : ℂ)))) (t : ℂ) :=
    HasDerivAt.comp (t : ℂ) hdg hd2
  exact hd3.comp_ofReal

private lemma hasDerivAt_holo_vertical {g : ℂ → ℂ} {θ t : ℝ}
    (hup : Complex.I * (t : ℂ) ∈ uhp) (hg : DifferentiableAt ℂ g (cayley θ (Complex.I * (t : ℂ)))) :
    HasDerivAt (fun s : ℝ => g (cayley θ (Complex.I * (s : ℂ))))
      (deriv g (cayley θ (Complex.I * (t : ℂ))) * (deriv (cayley θ) (Complex.I * (t : ℂ)) * Complex.I)) t := by
  let P : ℂ → ℂ := fun w => Complex.I * w
  let F : ℂ → ℂ := fun w => cayley θ (P w)
  have hd1 : HasDerivAt P Complex.I (t : ℂ) := by
    simpa [P] using (hasDerivAt_id (t : ℂ)).const_mul Complex.I
  have hc : HasDerivAt (cayley θ) (deriv (cayley θ) (P (t : ℂ))) (P (t : ℂ)) := by
    have h := cayley_hasDerivAt θ hup; rwa [← h.deriv] at h
  have hd2 : HasDerivAt F (deriv (cayley θ) (P (t : ℂ)) * Complex.I) (t : ℂ) :=
    HasDerivAt.comp (t : ℂ) hc hd1
  have hdg : HasDerivAt g (deriv g (F (t : ℂ))) (F (t : ℂ)) := hg.hasDerivAt
  have hd3 : HasDerivAt (fun w : ℂ => g (F w))
      (deriv g (F (t : ℂ)) * (deriv (cayley θ) (P (t : ℂ)) * Complex.I)) (t : ℂ) :=
    HasDerivAt.comp (t : ℂ) hdg hd2
  exact hd3.comp_ofReal

lemma hasDerivAt_re_mul_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (u : ℂ) :
    HasDerivAt (fun s : ℝ => (u * f s).re) (u * f').re t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h1 : Tendsto (fun h : ℝ => u * (h⁻¹ • (f (t + h) - f t))) (𝓝[≠] 0) (𝓝 (u * f')) :=
    hf.const_mul u
  have h2 := Complex.continuous_re.continuousAt.tendsto.comp h1
  refine h2.congr fun h => ?_
  simp only [Function.comp_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
  rw [← mul_assoc, mul_comm u ((h : ℂ)⁻¹), mul_assoc, mul_sub, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.sub_re]

/-- Pure-real MVT norm bound for `ℝ → ℂ` (avoids `Module ℝ ℂ` diamonds). -/
lemma complex_mvt_norm_le {f f' : ℝ → ℂ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc a b, ‖f' t‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set w : ℂ := f b - f a
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact mul_nonneg hC (sub_nonneg.mpr hab)
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set u : ℂ := starRingEnd ℂ w / (‖w‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwn_pos,
      div_self hwn_pos.ne']
  have huw_re : (u * w).re = ‖w‖ := by
    have hmul : u * w = (‖w‖ : ℂ) := by
      dsimp [u]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hwn_pos.ne')]
    rw [hmul, Complex.ofReal_re]
  let g : ℝ → ℝ := fun s => (u * f s).re
  have hg_der : ∀ t ∈ Set.Icc a b, HasDerivAt g (u * f' t).re t := fun t ht =>
    hasDerivAt_re_mul_of_hasDerivAt (hf t ht) u
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht => (hg_der t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => (u * f' t).re) hlt hg_cont
    (fun t ht => hg_der t ⟨ht.1.le, ht.2.le⟩)
  have hgb_ga : g b - g a = ‖w‖ := by
    dsimp [g]; rw [← Complex.sub_re, ← mul_sub]; exact huw_re
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  have hnorm_eq : ‖w‖ = (u * f' ξ).re * (b - a) := by
    rw [← hgb_ga]; exact ((eq_div_iff hba_pos.ne').mp hslope).symm
  have hre_le : (u * f' ξ).re ≤ C :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, hu_norm, one_mul]; exact hbd ξ ⟨hξ.1.le, hξ.2.le⟩)
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_right hre_le hba_pos.le

/-- Pure-real FTC norm bound for `ℝ → ℂ` (avoids `Module ℝ ℂ` Bochner-integral diamonds). -/
lemma complex_ftc_norm_le {f f' : ℝ → ℂ} {a b : ℝ} {B : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hB_int : IntervalIntegrable B MeasureTheory.volume a b)
    (hbd : ∀ t ∈ Set.Icc a b, ‖f' t‖ ≤ B t) :
    ‖f b - f a‖ ≤ ∫ t in a..b, B t := by
  set w : ℂ := f b - f a
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    exact intervalIntegral.integral_nonneg hab fun t ht => (norm_nonneg (f' t)).trans (hbd t ht)
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set u : ℂ := starRingEnd ℂ w / (‖w‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwn_pos,
      div_self hwn_pos.ne']
  have huw_re : (u * w).re = ‖w‖ := by
    have hmul : u * w = (‖w‖ : ℂ) := by
      dsimp [u]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hwn_pos.ne')]
    rw [hmul, Complex.ofReal_re]
  let g : ℝ → ℝ := fun s => (u * f s).re
  let g' : ℝ → ℝ := fun s => (u * f' s).re
  have hg'_cont : ContinuousOn g' (Set.Icc a b) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hf'_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_re_mul_of_hasDerivAt (hf t (Set.uIcc_of_le hab ▸ ht)) u)
    (hg'_cont.intervalIntegrable_of_Icc hab)
  have hgb_ga : g b - g a = ‖w‖ := by
    dsimp [g]; rw [← Complex.sub_re, ← mul_sub]; exact huw_re
  rw [← hgb_ga, ← hftc]
  exact intervalIntegral.integral_mono_on hab (hg'_cont.intervalIntegrable_of_Icc hab) hB_int fun t ht =>
    (Complex.re_le_norm _).trans (by rw [norm_mul, hu_norm, one_mul]; exact hbd t ht)

lemma neg_I_mul_mem_slitPlane {z : ℂ} (hz : z ∈ uhp) : -Complex.I * z ∈ Complex.slitPlane := by
  left; simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]; exact hz

lemma arg_neg_I_mul_lt {z : ℂ} (hz : z ∈ uhp) : |Complex.arg (-Complex.I * z)| < Real.pi / 2 := by
  rw [Complex.abs_arg_lt_pi_div_two_iff]
  left
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  exact hz

lemma cos_arg_neg_I_mul {z : ℂ} (hz : z ∈ uhp) :
    Real.cos (Complex.arg (-Complex.I * z)) = z.im / ‖z‖ := by
  have hne : -Complex.I * z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith [show 0 < z.im from hz]
  rw [Complex.cos_arg hne]
  simp

lemma uhpPolar_eq_self {z : ℂ} (_hz : z ∈ uhp) :
    uhpPolar ‖z‖ (Complex.arg (-Complex.I * z)) = z := by
  unfold uhpPolar
  have hnorm : ‖-Complex.I * z‖ = ‖z‖ := by simp
  have h1 := Complex.norm_mul_exp_arg_mul_I (-Complex.I * z)
  rw [hnorm, mul_comm (Complex.arg (-Complex.I * z) : ℂ) Complex.I] at h1
  calc Complex.I * (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg (-Complex.I * z) : ℂ))
      = Complex.I * ((‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg (-Complex.I * z) : ℂ))) := by ring
    _ = Complex.I * (-Complex.I * z) := by rw [h1]
    _ = z := by rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Wide Stolz cone in `uhp`: radial band `(2^{-j₁}, 2^{-j₂})` and angle `|φ_ang| < π/2 - ε`. -/
def stolzCone (j₂ j₁ : ℕ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | (2 : ℝ)⁻¹ ^ j₁ < ‖z‖ ∧ ‖z‖ < (2 : ℝ)⁻¹ ^ j₂ ∧ Real.sin ε * ‖z‖ < z.im}

lemma isOpen_stolzCone (j₂ j₁ : ℕ) (ε : ℝ) : IsOpen (stolzCone j₂ j₁ ε) :=
  (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_norm) Complex.continuous_im))

lemma isBounded_stolzCone (j₂ j₁ : ℕ) (ε : ℝ) : Bornology.IsBounded (stolzCone j₂ j₁ ε) :=
  Metric.isBounded_ball.subset fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]; exact hz.2.1

lemma closure_stolzCone_subset (j₂ j₁ : ℕ) (ε : ℝ) :
    closure (stolzCone j₂ j₁ ε) ⊆
      {z : ℂ | (2 : ℝ)⁻¹ ^ j₁ ≤ ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ)⁻¹ ^ j₂ ∧ Real.sin ε * ‖z‖ ≤ z.im} := by
  refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) ?_
  exact (isClosed_le continuous_const continuous_norm).inter
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (continuous_const.mul continuous_norm) Complex.continuous_im))

lemma closure_stolzCone_subset_uhp (j₂ j₁ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 2) :
    closure (stolzCone j₂ j₁ ε) ⊆ uhp := by
  intro z hz
  have h := closure_stolzCone_subset j₂ j₁ ε hz
  have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hpos : 0 < (2 : ℝ)⁻¹ ^ j₁ := by positivity
  change 0 < z.im
  nlinarith [h.1, h.2.2]

lemma abs_arg_le_of_sin_mul_norm_le {z : ℂ} (hz : z ∈ uhp) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < Real.pi / 2) (hsin : Real.sin ε * ‖z‖ ≤ z.im) :
    |Complex.arg (-Complex.I * z)| ≤ Real.pi / 2 - ε := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h0 => by rw [h0] at hz; simp [uhp] at hz)
  have hcos : Real.cos (Real.pi / 2 - ε) ≤ Real.cos |Complex.arg (-Complex.I * z)| := by
    rw [Real.cos_pi_div_two_sub, Real.cos_abs, cos_arg_neg_I_mul hz]
    exact (le_div_iff₀ hz_pos).mpr hsin
  by_contra hgt; push Not at hgt
  have hlt := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
    ⟨abs_nonneg _, (arg_neg_I_mul_lt hz).le.trans (by linarith [Real.pi_pos])⟩ hgt
  linarith

/-- Bloch arc distortion bound along `t ↦ cayley θ (uhpPolar ρ t)` for `|φ_ang| ≤ π/2 - ε`. -/
lemma arc_distortion_bound {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn φ (Metric.ball 0 1)) (θ : ℝ) {ρ ε φ_ang : ℝ} (hρ : 0 < ρ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hφ_bd : |φ_ang| ≤ Real.pi / 2 - ε) :
    |Real.log (‖deriv φ (cayley θ (uhpPolar ρ φ_ang))‖ /
      ‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖)| ≤ 6 * Real.log (Real.pi / ε) := by
  obtain ⟨g, hg_diff, _, hg_re, hg_bloch, _⟩ := exists_log_deriv_bloch hφ hinj
  have hε_pi : ε < Real.pi / 2 := by linarith [Real.pi_gt_three]
  let γ : ℝ → ℂ := fun t => cayley θ (uhpPolar ρ t)
  have hγ_mem : ∀ t : ℝ, |t| ≤ Real.pi / 2 - ε → γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht =>
    cayley_mem_ball θ (uhpPolar_mem_uhp hρ (ht.trans_lt (by linarith)))
  have hnorm_deriv : ∀ t : ℝ, |t| ≤ Real.pi / 2 - ε →
      ‖deriv g (γ t) * (deriv (cayley θ) (uhpPolar ρ t) * (Complex.I * uhpPolar ρ t))‖ ≤
        (3 * Real.pi / 2) / (Real.pi / 2 - |t|) := by
    intro t ht
    have hup : uhpPolar ρ t ∈ uhp := uhpPolar_mem_uhp hρ (ht.trans_lt (by linarith))
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    have hcos_lb : (2 / Real.pi) * (Real.pi / 2 - |t|) ≤ Real.cos t := by
      rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
      exact Real.mul_le_sin (by linarith) (by linarith [abs_nonneg t])
    have hbl := hg_bloch _ (hγ_mem t ht)
    have hhyp := cayley_hyperbolic_ratio θ hup
    rw [uhpPolar_im] at hhyp
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, uhpPolar_norm hρ.le]
    have h1m_pos : 0 < 1 - ‖γ t‖ ^ 2 := by
      have := cayley_one_sub_norm_sq θ hup
      have him : 0 < (uhpPolar ρ t).im := hup
      change 0 < 1 - ‖cayley θ (uhpPolar ρ t)‖ ^ 2
      rw [this]; exact div_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (cayley_denom_ne_zero hup)))
    have hstep1 : ‖deriv g (γ t)‖ * (‖deriv (cayley θ) (uhpPolar ρ t)‖ * ρ) ≤
        6 / (1 - ‖γ t‖ ^ 2) * (‖deriv (cayley θ) (uhpPolar ρ t)‖ * ρ) :=
      mul_le_mul_of_nonneg_right hbl (by positivity)
    have hstep2 : 6 / (1 - ‖γ t‖ ^ 2) * (‖deriv (cayley θ) (uhpPolar ρ t)‖ * ρ) =
        3 / Real.cos t := by
      have hrew : 6 / (1 - ‖γ t‖ ^ 2) * (‖deriv (cayley θ) (uhpPolar ρ t)‖ * ρ) =
          6 * ρ * (‖deriv (cayley θ) (uhpPolar ρ t)‖ / (1 - ‖cayley θ (uhpPolar ρ t)‖ ^ 2)) := by
        dsimp [γ]; ring
      rw [hrew, hhyp]; field_simp [hρ.ne', hcos_pos.ne']; ring
    have hstep3 : 3 / Real.cos t ≤ (3 * Real.pi / 2) / (Real.pi / 2 - |t|) := by
      calc 3 / Real.cos t ≤ 3 / ((2 / Real.pi) * (Real.pi / 2 - |t|)) :=
            div_le_div_of_nonneg_left (by norm_num)
              (mul_pos (div_pos two_pos Real.pi_pos) (by linarith)) hcos_lb
        _ = (3 * Real.pi / 2) / (Real.pi / 2 - |t|) := by
            field_simp [Real.pi_pos.ne', (show Real.pi / 2 - |t| ≠ 0 by linarith)]
    linarith
  -- Integrate along `[0, |φ_ang|]` using `s ↦ g (γ (sgn * s))`!
  set a : ℝ := |φ_ang|
  have ha_nn : 0 ≤ a := abs_nonneg φ_ang
  have ha_le : a ≤ Real.pi / 2 - ε := hφ_bd
  set sgn : ℝ := if 0 ≤ φ_ang then 1 else -1
  have hsgn_mul : sgn * a = φ_ang := by
    dsimp [sgn, a]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  have hsgn_abs : ∀ s : ℝ, 0 ≤ s → |sgn * s| = s := fun s hs => by
    dsimp [sgn]; split_ifs <;> simp [abs_of_nonneg hs]
  let G : ℝ → ℂ := fun s => g (γ (sgn * s))
  let G' : ℝ → ℂ := fun s =>
    (deriv g (γ (sgn * s)) * (deriv (cayley θ) (uhpPolar ρ (sgn * s)) * (Complex.I * uhpPolar ρ (sgn * s)))) * (sgn : ℂ)
  have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) a, HasDerivAt G (G' s) s := fun s hs => by
    have hmem : |sgn * s| ≤ Real.pi / 2 - ε := by rw [hsgn_abs s hs.1]; exact hs.2.trans ha_le
    have hup : uhpPolar ρ (sgn * s) ∈ uhp := uhpPolar_mem_uhp hρ (hmem.trans_lt (by linarith))
    let P : ℂ → ℂ := fun w => Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * ((sgn : ℂ) * w))
    let F : ℂ → ℂ := fun w => cayley θ (P w)
    have hP_eq : P (s : ℂ) = uhpPolar ρ (sgn * s) := by dsimp [P]; unfold uhpPolar; push_cast; ring
    have hd0 : HasDerivAt (fun w : ℂ => Complex.I * ((sgn : ℂ) * w)) (Complex.I * (sgn : ℂ)) (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).const_mul (sgn : ℂ)).const_mul Complex.I
    have hd1 : HasDerivAt P (Complex.I * P (s : ℂ) * (sgn : ℂ)) (s : ℂ) :=
      ((hd0.cexp).const_mul (Complex.I * (ρ : ℂ))).congr_deriv (by dsimp [P]; ring)
    have hc : HasDerivAt (cayley θ) (deriv (cayley θ) (P (s : ℂ))) (P (s : ℂ)) := by
      have h := cayley_hasDerivAt θ hup; rw [← h.deriv] at h; rwa [← hP_eq] at h
    have hd2 : HasDerivAt F (deriv (cayley θ) (P (s : ℂ)) * (Complex.I * P (s : ℂ) * (sgn : ℂ))) (s : ℂ) :=
      HasDerivAt.comp (s : ℂ) hc hd1
    have hdg : HasDerivAt g (deriv g (F (s : ℂ))) (F (s : ℂ)) := by
      have h := (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hγ_mem (sgn * s) hmem))).hasDerivAt
      dsimp only [γ] at h; rw [← hP_eq] at h; exact h
    have hd3 : HasDerivAt (fun w : ℂ => g (F w))
        (deriv g (F (s : ℂ)) * (deriv (cayley θ) (P (s : ℂ)) * (Complex.I * P (s : ℂ) * (sgn : ℂ)))) (s : ℂ) :=
      HasDerivAt.comp (s : ℂ) hdg hd2
    have hfun_eq : (fun u : ℝ => g (F (u : ℂ))) = G := by
      ext u; simp only [G, F, P, γ, uhpPolar, Complex.ofReal_mul]
    have hd4 : HasDerivAt G _ s := hfun_eq ▸ hd3.comp_ofReal
    exact hd4.congr_deriv (by dsimp [G', F, γ]; rw [hP_eq]; ring)
  have hG'_norm : ∀ s ∈ Set.Icc (0 : ℝ) a, ‖G' s‖ ≤ (3 * Real.pi / 2) / (Real.pi / 2 - s) := fun s hs => by
    have hmem : |sgn * s| ≤ Real.pi / 2 - ε := by rw [hsgn_abs s hs.1]; exact hs.2.trans ha_le
    dsimp [G']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show |sgn| = 1 by dsimp [sgn]; split_ifs <;> norm_num, mul_one]
    simpa [hsgn_abs s hs.1] using hnorm_deriv (sgn * s) hmem
  -- FTC: `‖G a - G 0‖ ≤ ∫_0^a (3π/2)/(π/2 - s) ds = (3π/2) log((π/2)/(π/2 - a)) ≤ 6 log(π/ε)`
  have hG'_cont : ContinuousOn G' (Set.Icc 0 a) := by
    have hup_c : ContinuousOn (fun s : ℝ => uhpPolar ρ (sgn * s)) (Set.Icc 0 a) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))).continuousOn
    have hγ_c : ContinuousOn (fun s : ℝ => γ (sgn * s)) (Set.Icc 0 a) :=
      (cayley_differentiableOn θ).continuousOn.comp hup_c fun s hs =>
        uhpPolar_mem_uhp hρ (by rw [hsgn_abs s hs.1]; linarith [hs.2])
    have hdg_c : ContinuousOn (fun s : ℝ => deriv g (γ (sgn * s))) (Set.Icc 0 a) :=
      (hg_diff.deriv Metric.isOpen_ball).continuousOn.comp hγ_c fun s hs =>
        hγ_mem (sgn * s) (by rw [hsgn_abs s hs.1]; exact hs.2.trans ha_le)
    have hdc_c : ContinuousOn (fun s : ℝ => deriv (cayley θ) (uhpPolar ρ (sgn * s))) (Set.Icc 0 a) :=
      ((cayley_differentiableOn θ).deriv isOpen_uhp).continuousOn.comp hup_c fun s hs =>
        uhpPolar_mem_uhp hρ (by rw [hsgn_abs s hs.1]; linarith [hs.2])
    exact (hdg_c.mul (hdc_c.mul (continuousOn_const.mul hup_c))).mul continuousOn_const
  have hcont_ub : ContinuousOn (fun s : ℝ => (3 * Real.pi / 2) / (Real.pi / 2 - s)) (Set.Icc 0 a) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun s hs =>
      ne_of_gt (sub_pos.mpr (lt_of_le_of_lt (hs.2.trans ha_le) (sub_lt_self _ hε0)))
  have hint_ub : ∫ s in (0 : ℝ)..a, (3 * Real.pi / 2) / (Real.pi / 2 - s) =
      (3 * Real.pi / 2) * Real.log ((Real.pi / 2) / (Real.pi / 2 - a)) := by
    let F : ℝ → ℝ := fun s => -(3 * Real.pi / 2) * Real.log (Real.pi / 2 - s)
    have hF_der : ∀ s ∈ Set.uIcc (0 : ℝ) a, HasDerivAt F ((3 * Real.pi / 2) / (Real.pi / 2 - s)) s := by
      intro s hs
      rw [Set.uIcc_of_le ha_nn] at hs
      have hne : Real.pi / 2 - s ≠ 0 := by linarith only [hs.2, ha_le, hε0]
      have hd1 : HasDerivAt (fun u : ℝ => Real.pi / 2 - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (Real.pi / 2)
      exact ((hd1.log hne).const_mul (-(3 * Real.pi / 2))).congr_deriv (by field_simp [hne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_der (hcont_ub.intervalIntegrable_of_Icc ha_nn)]
    have hld : Real.log ((Real.pi / 2) / (Real.pi / 2 - a)) =
        Real.log (Real.pi / 2) - Real.log (Real.pi / 2 - a) :=
      Real.log_div (by positivity) (by linarith only [ha_le, hε0])
    dsimp [F]; rw [sub_zero, hld]; ring
  have hnorm_G : ‖G a - G 0‖ ≤ 6 * Real.log (Real.pi / ε) := by
    have h12 : ‖G a - G 0‖ ≤ ∫ s in (0 : ℝ)..a, (3 * Real.pi / 2) / (Real.pi / 2 - s) :=
      complex_ftc_norm_le ha_nn hG_deriv hG'_cont (hcont_ub.intervalIntegrable_of_Icc ha_nn) hG'_norm
    rw [hint_ub] at h12
    have hlog_le : Real.log ((Real.pi / 2) / (Real.pi / 2 - a)) ≤ Real.log (Real.pi / ε) := by
      refine Real.log_le_log (div_pos (by positivity) (by linarith)) ?_
      calc (Real.pi / 2) / (Real.pi / 2 - a) ≤ (Real.pi / 2) / ε :=
            div_le_div_of_nonneg_left (by positivity) hε0 (by linarith)
        _ ≤ Real.pi / ε := div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hε0.le
    have hlog_nn : 0 ≤ Real.log (Real.pi / ε) :=
      Real.log_nonneg ((one_le_div hε0).mpr (by linarith [Real.pi_gt_three]))
    have hpi4 : 3 * Real.pi / 2 ≤ 6 := by linarith [Real.pi_lt_four]
    calc ‖G a - G 0‖ ≤ (3 * Real.pi / 2) * Real.log ((Real.pi / 2) / (Real.pi / 2 - a)) := h12
      _ ≤ 6 * Real.log (Real.pi / ε) := by
          have h3 : (3 * Real.pi / 2) * Real.log ((Real.pi / 2) / (Real.pi / 2 - a)) ≤
              (3 * Real.pi / 2) * Real.log (Real.pi / ε) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
          nlinarith
  have hmem_a : cayley θ (uhpPolar ρ φ_ang) ∈ Metric.ball (0 : ℂ) 1 := hγ_mem φ_ang hφ_bd
  have hmem_0 : cayley θ (Complex.I * (ρ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [← uhpPolar_zero]; exact hγ_mem 0 (by simp; linarith)
  have hne1 : ‖deriv φ (cayley θ (uhpPolar ρ φ_ang))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj hmem_a)
  have hne0 : ‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj hmem_0)
  have hre_eq : Real.log (‖deriv φ (cayley θ (uhpPolar ρ φ_ang))‖ /
      ‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖) = (G a - G 0).re := by
    rw [Real.log_div hne1 hne0, ← hg_re _ hmem_a, ← hg_re _ hmem_0]
    simp [G, γ, hsgn_mul, uhpPolar_zero]
  rw [hre_eq]
  exact (Complex.abs_re_le_norm _).trans hnorm_G

/-- Bloch radial distortion bound on a dyadic block `ρ ∈ [2^{-(j+1)}, 2^{-j}]`. -/
lemma radial_block_distortion_bound {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn φ (Metric.ball 0 1)) (θ : ℝ) (j : ℕ) {ρ : ℝ}
    (hρ1 : (2 : ℝ)⁻¹ ^ (j + 1) ≤ ρ) (hρ2 : ρ ≤ (2 : ℝ)⁻¹ ^ j) :
    |Real.log (‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖ /
      ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)| ≤ 3 := by
  obtain ⟨g, hg_diff, _, hg_re, hg_bloch, _⟩ := exists_log_deriv_bloch hφ hinj
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ1
  let γ : ℝ → ℂ := fun t => cayley θ (Complex.I * (t : ℂ))
  have hup : ∀ t : ℝ, 0 < t → Complex.I * (t : ℂ) ∈ uhp := fun t ht => by
    change 0 < (Complex.I * (t : ℂ)).im; simpa using ht
  have hG_deriv : ∀ t ∈ Set.Icc ρ ((2 : ℝ)⁻¹ ^ j),
      HasDerivAt (fun s : ℝ => g (γ s))
        (deriv g (γ t) * (deriv (cayley θ) (Complex.I * (t : ℂ)) * Complex.I)) t := fun t ht =>
    hasDerivAt_holo_vertical (hup t (hρ_pos.trans_le ht.1))
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (cayley_mem_ball θ (hup t (hρ_pos.trans_le ht.1)))))
  have hbd : ∀ t ∈ Set.Icc ρ ((2 : ℝ)⁻¹ ^ j),
      ‖deriv g (γ t) * (deriv (cayley θ) (Complex.I * (t : ℂ)) * Complex.I)‖ ≤ 3 / (2 : ℝ)⁻¹ ^ (j + 1) := by
    intro t ht
    have ht_pos : 0 < t := hρ_pos.trans_le ht.1
    have hbl := hg_bloch _ (cayley_mem_ball θ (hup t ht_pos))
    have hhyp := cayley_hyperbolic_ratio θ (hup t ht_pos)
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add] at hhyp
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
    calc ‖deriv g (γ t)‖ * ‖deriv (cayley θ) (Complex.I * (t : ℂ))‖
        ≤ 6 / (1 - ‖γ t‖ ^ 2) * ‖deriv (cayley θ) (Complex.I * (t : ℂ))‖ :=
          mul_le_mul_of_nonneg_right hbl (norm_nonneg _)
      _ = 6 * (‖deriv (cayley θ) (Complex.I * (t : ℂ))‖ / (1 - ‖cayley θ (Complex.I * (t : ℂ))‖ ^ 2)) := by
          dsimp [γ]; ring
      _ = 6 * (1 / (2 * t)) := by rw [hhyp]
      _ = 3 / t := by field_simp [ht_pos.ne']; ring
      _ ≤ 3 / (2 : ℝ)⁻¹ ^ (j + 1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (hρ1.trans ht.1)
  have hmvt := complex_mvt_norm_le hρ2 (by positivity) hG_deriv hbd
  rw [norm_sub_rev] at hmvt
  have hlen : (2 : ℝ)⁻¹ ^ j - ρ ≤ (2 : ℝ)⁻¹ ^ (j + 1) := by
    have : (2 : ℝ)⁻¹ ^ j = 2 * (2 : ℝ)⁻¹ ^ (j + 1) := by rw [pow_succ]; ring
    linarith
  have hle3 : ‖g (γ ρ) - g (γ ((2 : ℝ)⁻¹ ^ j))‖ ≤ 3 := by
    calc ‖g (γ ρ) - g (γ ((2 : ℝ)⁻¹ ^ j))‖
        ≤ 3 / (2 : ℝ)⁻¹ ^ (j + 1) * ((2 : ℝ)⁻¹ ^ j - ρ) := hmvt
      _ ≤ 3 / (2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ (j + 1) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 3 := div_mul_cancel₀ 3 (by positivity)
  have hmem_ρ : γ ρ ∈ Metric.ball (0 : ℂ) 1 := cayley_mem_ball θ (hup ρ hρ_pos)
  have hmem_j : γ ((2 : ℝ)⁻¹ ^ j) ∈ Metric.ball (0 : ℂ) 1 := cayley_mem_ball θ (hup _ (by positivity))
  have hne1 : ‖deriv φ (γ ρ)‖ ≠ 0 := norm_ne_zero_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj hmem_ρ)
  have hne2 : ‖deriv φ (γ ((2 : ℝ)⁻¹ ^ j))‖ ≠ 0 := norm_ne_zero_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj hmem_j)
  have hre_eq : Real.log (‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖ /
      ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) =
      (g (γ ρ) - g (γ ((2 : ℝ)⁻¹ ^ j))).re := by
    rw [← cayley_vertical_dyad θ j]
    change Real.log (‖deriv φ (γ ρ)‖ / ‖deriv φ (γ ((2 : ℝ)⁻¹ ^ j))‖) = _
    rw [Real.log_div hne1 hne2, ← hg_re _ hmem_ρ, ← hg_re _ hmem_j]; rfl
  rw [hre_eq]
  exact (Complex.abs_re_le_norm _).trans hle3

/-! ### 3. Dyadic Euclidean scale `dyadScale` and Stolz slice radius bounds -/

/-- Natural Euclidean scale at dyadic level `j` along ray `θ`: `‖φ'(dyadR j * e^{iθ})‖ * 2⁻ʲ`. -/
def dyadScale (φ : ℂ → ℂ) (θ : ℝ) (j : ℕ) : ℝ :=
  ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ * (2 : ℝ)⁻¹ ^ j

lemma dyadScale_pos {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn φ (Metric.ball 0 1)) (θ : ℝ) (j : ℕ) :
    0 < dyadScale φ θ j := by
  unfold dyadScale
  have hmem : (dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (dyadR_nonneg j), mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact dyadR_lt_one j
  exact mul_pos (norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj hmem)) (by positivity)

/-- Auxiliary elementary bound: for all `j, n : ℕ`,
`200 * √((n + 1) * log (j + n + 2)) ≤ (1 / 4) * (n + 1) + 80000 * log (j + 2) + 2 * 10 ^ 13`. -/
private lemma makarov_tail_exp_bound (j n : ℕ) :
    200 * Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log ((j + n : ℝ) + 2)) ≤
      (1 / 4 : ℝ) * ((n : ℝ) + 1) + 80000 * Real.log ((j : ℝ) + 2) + 2 * (10 : ℝ) ^ 13 := by
  have hj2 : (1 : ℝ) < (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_split : Real.log ((j + n : ℝ) + 2) ≤ Real.log ((j : ℝ) + 2) + Real.log ((n : ℝ) + 1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n])
  have hlogj_nn : 0 ≤ Real.log ((j : ℝ) + 2) := Real.log_nonneg hj2.le
  have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg hn1
  have hsqrt_add : Real.sqrt (((n : ℝ) + 1) * Real.log ((j + n : ℝ) + 2)) ≤
      Real.sqrt (((n : ℝ) + 1) * Real.log ((j : ℝ) + 2)) + Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by
    have h1 : ((n : ℝ) + 1) * Real.log ((j + n : ℝ) + 2) ≤
        ((n : ℝ) + 1) * Real.log ((j : ℝ) + 2) + ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left hlog_split (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1); linarith
    refine (Real.sqrt_le_sqrt h1).trans ?_
    have hsq : (Real.sqrt (((n : ℝ) + 1) * Real.log ((j : ℝ) + 2)) +
        Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) ^ 2 ≥
        ((n : ℝ) + 1) * Real.log ((j : ℝ) + 2) + ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith [mul_nonneg (Real.sqrt_nonneg (((n : ℝ) + 1) * Real.log ((j : ℝ) + 2)))
        (Real.sqrt_nonneg (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)))]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  -- Term 1: `200 * √((n + 1) * log (j + 2)) ≤ (1 / 8) * (n + 1) + 80000 * log (j + 2)` (AM-GM!)
  have hterm1 : 200 * Real.sqrt (((n : ℝ) + 1) * Real.log ((j : ℝ) + 2)) ≤
      (1 / 8 : ℝ) * ((n : ℝ) + 1) + 80000 * Real.log ((j : ℝ) + 2) := by
    have hsq : (200 * Real.sqrt (((n : ℝ) + 1) * Real.log ((j : ℝ) + 2))) ^ 2 ≤
        ((1 / 8 : ℝ) * ((n : ℝ) + 1) + 80000 * Real.log ((j : ℝ) + 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hnonneg : 0 ≤ ((1 / 8 : ℝ) * ((n : ℝ) + 1) - 80000 * Real.log ((j : ℝ) + 2)) ^ 2 := sq_nonneg _
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  -- Term 2: `200 * √((n + 1) * log (n + 1)) ≤ (1 / 8) * (n + 1) + 2 * 10 ^ 13` via `s = (n + 1)^{1/4}`!
  have hterm2 : 200 * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ≤
      (1 / 8 : ℝ) * ((n : ℝ) + 1) + 2 * (10 : ℝ) ^ 13 := by
    set s : ℝ := Real.sqrt (Real.sqrt ((n : ℝ) + 1))
    have hs_ge1 : 1 ≤ s := by
      have h1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt hn1
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Real.sqrt ((n : ℝ) + 1)) := Real.sqrt_le_sqrt h1
    have hs_nn : 0 ≤ s := by linarith
    have hs4 : s ^ 4 = (n : ℝ) + 1 := by
      dsimp [s]
      calc (Real.sqrt (Real.sqrt ((n : ℝ) + 1))) ^ 4
          = ((Real.sqrt (Real.sqrt ((n : ℝ) + 1))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt ((n : ℝ) + 1)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 4 * s := by
      rw [← hs4, Real.log_pow]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
      push_cast; linarith
    have hsq_le : 200 * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ≤ 400 * s ^ 3 := by
      have h1 : (200 * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) ^ 2 ≤ (400 * s ^ 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h2 : ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≤ 4 * s ^ 5 := by
          calc ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)
              = s ^ 4 * Real.log ((n : ℝ) + 1) := by rw [hs4]
            _ ≤ s ^ 4 * (4 * s) := mul_le_mul_of_nonneg_left hlog_le (pow_nonneg hs_nn 4)
            _ = 4 * s ^ 5 := by ring
        have h3 : s ^ 5 ≤ s ^ 6 := by
          rw [show s ^ 6 = s ^ 5 * s by ring]
          exact le_mul_of_one_le_right (pow_nonneg hs_nn 5) hs_ge1
        have h4 : (400 * s ^ 3) ^ 2 = 160000 * s ^ 6 := by ring
        linarith
      exact le_of_sq_le_sq h1 (by positivity)
    by_cases hs_big : 3200 ≤ s
    · have h4 : 400 * s ^ 3 ≤ (1 / 8 : ℝ) * s ^ 4 := by
        rw [show (1 / 8 : ℝ) * s ^ 4 = ((1 / 8 : ℝ) * s) * s ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hs_nn 3)
      rw [hs4] at h4; linarith [show (0 : ℝ) ≤ 2 * (10 : ℝ) ^ 13 by positivity]
    · push Not at hs_big
      have h3 : s ^ 3 ≤ 3200 ^ 3 := pow_le_pow_left₀ hs_nn hs_big.le 3
      have hnum : 400 * (3200 : ℝ) ^ 3 ≤ 2 * (10 : ℝ) ^ 13 := by norm_num
      linarith [show (0 : ℝ) ≤ (1 / 8 : ℝ) * ((n : ℝ) + 1) by positivity]
  have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith

/-- **Stolz slice Euclidean radius bounds:**
For any univalent `φ : ball 0 1 → U` (`BijOn`), `MakarovGoodAt φ K θ`, `p = radialLimit φ θ`,
`0 < ε ≤ 1`, `K ≤ j`, and any `z ∈ uhp` with `2^{-(j+1)} ≤ ‖z‖ ≤ 2^{-j}` and `sin ε * ‖z‖ ≤ z.im`:
- Lower: `(exp (-3) / 4) * (ε / π)^7 * dyadScale φ θ j ≤ ‖φ (cayley θ z) - p‖`
- Upper: `‖φ (cayley θ z) - p‖ ≤ exp (80000 * log (j + 2) + 3 * 10 ^ 13) * (π / ε)^6 * dyadScale φ θ j`. -/
theorem stolz_slice_radius_bounds {U : Set ℂ} (hU_open : IsOpen U)
    {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hψ : DifferentiableOn ℂ ψ U)
    (hbij : Set.BijOn φ (Metric.ball 0 1) U)
    (hleft : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w)
    {K : ℕ} {θ : ℝ} (hmak : MakarovGoodAt φ K θ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {j : ℕ} (hjK : K ≤ j)
    {z : ℂ} (hz_uhp : z ∈ uhp)
    (hz_lo : (2 : ℝ)⁻¹ ^ (j + 1) ≤ ‖z‖) (hz_hi : ‖z‖ ≤ (2 : ℝ)⁻¹ ^ j)
    (hz_ang : Real.sin ε * ‖z‖ ≤ z.im) :
    Real.exp (-3) / 4 * (ε / Real.pi) ^ 7 * dyadScale φ θ j ≤ ‖φ (cayley θ z) - radialLimit φ θ‖ ∧
    ‖φ (cayley θ z) - radialLimit φ θ‖ ≤
      Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) * (Real.pi / ε) ^ 6 * dyadScale φ θ j := by
  have hε_pi : ε < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hrad := makarovGoodAt_tendsto_radialLimit hU_open hφ hψ hbij hleft hmak
  set p : ℂ := radialLimit φ θ
  have hp_notU : p ∉ U := fun hpU => hrad.2.1.2 (hU_open.interior_eq.symm ▸ hpU)
  set ρ : ℝ := ‖z‖
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hz_lo
  have hρ_le1 : ρ ≤ 1 := hz_hi.trans (pow_le_one₀ (by positivity) (by norm_num))
  set φ_ang : ℝ := Complex.arg (-Complex.I * z)
  have hφ_bd : |φ_ang| ≤ Real.pi / 2 - ε := abs_arg_le_of_sin_mul_norm_le hz_uhp hε0 hε_pi hz_ang
  have hz_polar : uhpPolar ρ φ_ang = z := uhpPolar_eq_self hz_uhp
  -- Combine arc + radial distortion:
  have harc := arc_distortion_bound hφ hbij.injOn θ hρ_pos hε0 hε1 hφ_bd
  have hrad_d := radial_block_distortion_bound hφ hbij.injOn θ j hz_lo hz_hi
  rw [hz_polar] at harc
  have hmem_z : cayley θ z ∈ Metric.ball (0 : ℂ) 1 := cayley_mem_ball θ hz_uhp
  have hmem_ρ : cayley θ (Complex.I * (ρ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 :=
    cayley_mem_ball θ (by change 0 < (Complex.I * (ρ : ℂ)).im; simpa using hρ_pos)
  have hmem_j : (dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [← cayley_vertical_dyad θ j]
    refine cayley_mem_ball θ ?_
    change 0 < (Complex.I * (((2 : ℝ)⁻¹ ^ j : ℝ) : ℂ)).im
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp
  have hdz_pos : 0 < ‖deriv φ (cayley θ z)‖ :=
    norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hmem_z)
  have hdρ_pos : 0 < ‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖ :=
    norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hmem_ρ)
  have hdj_pos : 0 < ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ :=
    norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hmem_j)
  have hlog_tot : |Real.log (‖deriv φ (cayley θ z)‖ /
      ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)| ≤ 3 + 6 * Real.log (Real.pi / ε) := by
    have hsplit : Real.log (‖deriv φ (cayley θ z)‖ /
        ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) =
        Real.log (‖deriv φ (cayley θ z)‖ / ‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖) +
        Real.log (‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖ /
          ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) := by
      rw [Real.log_div hdz_pos.ne' hdj_pos.ne', Real.log_div hdz_pos.ne' hdρ_pos.ne',
        Real.log_div hdρ_pos.ne' hdj_pos.ne']; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have hpi_eps_pow : Real.exp (6 * Real.log (Real.pi / ε)) = (Real.pi / ε) ^ 6 := by
    rw [show (6 : ℝ) * Real.log (Real.pi / ε) = ((6 : ℕ) : ℝ) * Real.log (Real.pi / ε) by norm_num,
      ← Real.log_pow, Real.exp_log (pow_pos (div_pos Real.pi_pos hε0) 6)]
  have hderiv_lb : Real.exp (-3) * (ε / Real.pi) ^ 6 *
      ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ ‖deriv φ (cayley θ z)‖ := by
    have h1 : -(3 + 6 * Real.log (Real.pi / ε)) ≤
        Real.log (‖deriv φ (cayley θ z)‖ / ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :=
      (abs_le.mp hlog_tot).1
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (div_pos hdz_pos hdj_pos), neg_add, Real.exp_add,
      show Real.exp (-(6 * Real.log (Real.pi / ε))) = (ε / Real.pi) ^ 6 by
        rw [Real.exp_neg, hpi_eps_pow, ← inv_pow, inv_div]] at h2
    exact (le_div_iff₀ hdj_pos).mp h2
  constructor
  · -- LOWER BOUND via `koebe_infDist_lower`!
    have himg : φ '' Metric.ball (0 : ℂ) 1 = U := hbij.image_eq
    have hp_compl : p ∈ (φ '' Metric.ball (0 : ℂ) 1)ᶜ := by rwa [himg]
    have hkb := (koebe_infDist_lower hφ hbij.injOn ⟨p, hp_compl⟩ hmem_z).trans
      (Metric.infDist_le_dist_of_mem hp_compl)
    rw [dist_eq_norm] at hkb
    have hden_le2 : ‖Complex.I + z‖ ≤ 2 := by
      calc ‖Complex.I + z‖ ≤ ‖Complex.I‖ + ‖z‖ := norm_add_le _ _
        _ = 1 + ρ := by rw [Complex.norm_I]
        _ ≤ 2 := by linarith
    have h1m_lb : (ε / Real.pi) * (2 : ℝ)⁻¹ ^ j ≤ 1 - ‖cayley θ z‖ ^ 2 := by
      rw [cayley_one_sub_norm_sq θ hz_uhp]
      have hsin_lb : (2 / Real.pi) * ε ≤ Real.sin ε := Real.mul_le_sin hε0.le hε_pi.le
      have him_lb : (ε / Real.pi) * (2 : ℝ)⁻¹ ^ j ≤ z.im := by
        have hsin_nn : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith [Real.pi_pos])
        have h1 : (2 / Real.pi) * ε * (2 : ℝ)⁻¹ ^ (j + 1) ≤ Real.sin ε * ρ :=
          mul_le_mul hsin_lb hz_lo (by positivity) hsin_nn
        have h2 : (2 / Real.pi) * ε * (2 : ℝ)⁻¹ ^ (j + 1) = (ε / Real.pi) * (2 : ℝ)⁻¹ ^ j := by
          rw [pow_succ]; ring
        linarith
      calc (ε / Real.pi) * (2 : ℝ)⁻¹ ^ j = 4 * ((ε / Real.pi) * (2 : ℝ)⁻¹ ^ j) / 4 := by ring
        _ ≤ 4 * z.im / 4 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ 4 * z.im / ‖Complex.I + z‖ ^ 2 :=
            div_le_div_of_nonneg_left (by have : 0 < z.im := hz_uhp; positivity)
              (sq_pos_of_pos (norm_pos_iff.mpr (cayley_denom_ne_zero hz_uhp)))
              ((pow_le_pow_left₀ (norm_nonneg _) hden_le2 2).trans (by norm_num))
    calc Real.exp (-3) / 4 * (ε / Real.pi) ^ 7 * dyadScale φ θ j
        = (1 / 4) * ((ε / Real.pi) * (2 : ℝ)⁻¹ ^ j) *
            (Real.exp (-3) * (ε / Real.pi) ^ 6 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) := by
          unfold dyadScale; ring
      _ ≤ (1 / 4) * (1 - ‖cayley θ z‖ ^ 2) * ‖deriv φ (cayley θ z)‖ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1m_lb (by norm_num)) hderiv_lb
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg hε0.le Real.pi_pos.le) 6)) hdj_pos.le)
            (mul_nonneg (by norm_num) (le_trans (mul_nonneg (div_nonneg hε0.le Real.pi_pos.le) (by positivity)) h1m_lb))
      _ ≤ ‖φ (cayley θ z) - p‖ := hkb
  · -- UPPER BOUND: arc piece + radial piece + tail `‖φ(dyadR j e^{iθ}) - p‖`!
    -- Step A: Arc piece `‖φ (cayley θ z) - φ (cayley θ (I * ρ))‖ ≤ π * exp 3 * (π/ε)^6 * dyadScale φ θ j`
    have harc_piece : ‖φ (cayley θ z) - φ (cayley θ (Complex.I * (ρ : ℂ)))‖ ≤
        Real.pi * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j := by
      have hderiv_ub_all : ∀ t : ℝ, |t| ≤ Real.pi / 2 - ε →
          ‖deriv φ (cayley θ (uhpPolar ρ t))‖ ≤
            Real.exp 3 * (Real.pi / ε) ^ 6 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
        intro t ht
        have ha := arc_distortion_bound hφ hbij.injOn θ hρ_pos hε0 hε1 ht
        have hm_t := cayley_mem_ball θ (uhpPolar_mem_uhp hρ_pos (ht.trans_lt (by linarith)))
        have hdt_pos : 0 < ‖deriv φ (cayley θ (uhpPolar ρ t))‖ :=
          norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hm_t)
        have hsum : Real.log (‖deriv φ (cayley θ (uhpPolar ρ t))‖ /
            ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) ≤ 3 + 6 * Real.log (Real.pi / ε) := by
          rw [Real.log_div hdt_pos.ne' hdj_pos.ne']
          have h1 := (abs_le.mp ha).2; rw [Real.log_div hdt_pos.ne' hdρ_pos.ne'] at h1
          have h2 := (abs_le.mp hrad_d).2; rw [Real.log_div hdρ_pos.ne' hdj_pos.ne'] at h2
          linarith
        have h3 := Real.exp_le_exp.mpr hsum
        rw [Real.exp_log (div_pos hdt_pos hdj_pos), Real.exp_add, hpi_eps_pow] at h3
        exact (div_le_iff₀ hdj_pos).mp h3
      have harc_der : ∀ t : ℝ, |t| ≤ Real.pi / 2 - ε →
          HasDerivAt (fun s : ℝ => φ (cayley θ (uhpPolar ρ s)))
            (deriv φ (cayley θ (uhpPolar ρ t)) *
              (deriv (cayley θ) (uhpPolar ρ t) * (Complex.I * uhpPolar ρ t))) t := fun t ht => by
        have hup : uhpPolar ρ t ∈ uhp := uhpPolar_mem_uhp hρ_pos (ht.trans_lt (by linarith))
        exact hasDerivAt_holo_uhpPolar hup
          (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds (cayley_mem_ball θ hup)))
      have harc_bd : ∀ t : ℝ, |t| ≤ Real.pi / 2 - ε →
          ‖deriv φ (cayley θ (uhpPolar ρ t)) *
              (deriv (cayley θ) (uhpPolar ρ t) * (Complex.I * uhpPolar ρ t))‖ ≤
            2 * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j := fun t ht => by
        have hup : uhpPolar ρ t ∈ uhp := uhpPolar_mem_uhp hρ_pos (ht.trans_lt (by linarith))
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, uhpPolar_norm hρ_pos.le,
          cayley_norm_deriv θ hup]
        have hden_ge1 : 1 ≤ ‖Complex.I + uhpPolar ρ t‖ ^ 2 := one_le_pow₀ (cayley_norm_denom_ge_one hup)
        have hc_le2 : 2 / ‖Complex.I + uhpPolar ρ t‖ ^ 2 ≤ 2 := div_le_self (by norm_num) hden_ge1
        have h1 := hderiv_ub_all t ht
        calc ‖deriv φ (cayley θ (uhpPolar ρ t))‖ * (2 / ‖Complex.I + uhpPolar ρ t‖ ^ 2 * ρ)
            ≤ (Real.exp 3 * (Real.pi / ε) ^ 6 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) *
                (2 * (2 : ℝ)⁻¹ ^ j) :=
              mul_le_mul h1 (mul_le_mul hc_le2 hz_hi hρ_pos.le (by norm_num)) (by positivity) (by positivity)
          _ = 2 * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j := by unfold dyadScale; ring
      have hC_nn : 0 ≤ 2 * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 3).le)
          (pow_nonneg (div_nonneg Real.pi_pos.le hε0.le) 6)) (dyadScale_pos hφ hbij.injOn θ j).le
      have hmvt : ‖φ (cayley θ z) - φ (cayley θ (Complex.I * (ρ : ℂ)))‖ ≤
          2 * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j * |φ_ang| := by
        rw [← hz_polar, ← uhpPolar_zero]
        let f_arc : ℝ → ℂ := fun s => φ (cayley θ (uhpPolar ρ s))
        let f'_arc : ℝ → ℂ := fun t => deriv φ (cayley θ (uhpPolar ρ t)) *
          (deriv (cayley θ) (uhpPolar ρ t) * (Complex.I * uhpPolar ρ t))
        rcases le_total 0 φ_ang with h0 | h0
        · have hsub : ∀ t ∈ Set.Icc (0 : ℝ) φ_ang, |t| ≤ Real.pi / 2 - ε := fun t ht =>
            abs_le.mpr ⟨by linarith only [ht.1, hε_pi], by linarith only [ht.2, (abs_le.mp hφ_bd).2]⟩
          have h1 := complex_mvt_norm_le (f := f_arc) (f' := f'_arc) h0 hC_nn
            (fun t ht => harc_der t (hsub t ht))
            (fun t ht => harc_bd t (hsub t ht))
          dsimp only [f_arc] at h1
          rw [sub_zero] at h1
          rwa [abs_of_nonneg h0]
        · have hsub : ∀ t ∈ Set.Icc φ_ang (0 : ℝ), |t| ≤ Real.pi / 2 - ε := fun t ht =>
            abs_le.mpr ⟨by linarith only [ht.1, (abs_le.mp hφ_bd).1], by linarith only [ht.2, hε_pi]⟩
          have h1 := complex_mvt_norm_le (f := f_arc) (f' := f'_arc) h0 hC_nn
            (fun t ht => harc_der t (hsub t ht))
            (fun t ht => harc_bd t (hsub t ht))
          dsimp only [f_arc] at h1
          rw [norm_sub_rev, zero_sub] at h1
          rwa [abs_of_nonpos h0]
      calc ‖φ (cayley θ z) - φ (cayley θ (Complex.I * (ρ : ℂ)))‖
          ≤ 2 * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j * |φ_ang| := hmvt
        _ ≤ 2 * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_left (hφ_bd.trans (by linarith only [hε0])) hC_nn
        _ = Real.pi * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j := by ring
    -- Step B: Radial piece on `[ρ, 2^{-j}]`: `‖φ(cayley θ (I * ρ)) - φ(dyadR j e^{iθ})‖ ≤ 2 * exp 3 * dyadScale φ θ j`
    have hrad_piece : ‖φ (cayley θ (Complex.I * (ρ : ℂ))) -
        φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ 2 * Real.exp 3 * dyadScale φ θ j := by
      have hup_t : ∀ t : ℝ, 0 < t → Complex.I * (t : ℂ) ∈ uhp := fun t ht => by
        change 0 < (Complex.I * (t : ℂ)).im; simpa using ht
      have hmvt := complex_mvt_norm_le hz_hi (by positivity)
        (f := fun t : ℝ => φ (cayley θ (Complex.I * (t : ℂ))))
        (f' := fun t : ℝ => deriv φ (cayley θ (Complex.I * (t : ℂ))) *
          (deriv (cayley θ) (Complex.I * (t : ℂ)) * Complex.I))
        (C := 2 * Real.exp 3 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
        (fun t ht =>
          hasDerivAt_holo_vertical (hup_t t (hρ_pos.trans_le ht.1))
            (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds (cayley_mem_ball θ (hup_t t (hρ_pos.trans_le ht.1))))))
        (fun t ht => by
          have ht_pos : 0 < t := hρ_pos.trans_le ht.1
          have hrb := radial_block_distortion_bound hφ hbij.injOn θ j (hz_lo.trans ht.1) ht.2
          have hmt := cayley_mem_ball θ (hup_t t ht_pos)
          have hdt_pos : 0 < ‖deriv φ (cayley θ (Complex.I * (t : ℂ)))‖ :=
            norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hmt)
          have h1 := Real.exp_le_exp.mpr (abs_le.mp hrb).2
          rw [Real.exp_log (div_pos hdt_pos hdj_pos)] at h1
          have hdt_le : ‖deriv φ (cayley θ (Complex.I * (t : ℂ)))‖ ≤
              Real.exp 3 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ :=
            (div_le_iff₀ hdj_pos).mp h1
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, cayley_norm_deriv θ (hup_t t ht_pos)]
          have hc_le2 : 2 / ‖Complex.I + Complex.I * (t : ℂ)‖ ^ 2 ≤ 2 :=
            div_le_self (by norm_num) (one_le_pow₀ (cayley_norm_denom_ge_one (hup_t t ht_pos)))
          calc ‖deriv φ (cayley θ (Complex.I * (t : ℂ)))‖ * (2 / ‖Complex.I + Complex.I * (t : ℂ)‖ ^ 2)
              ≤ (Real.exp 3 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) * 2 :=
                mul_le_mul hdt_le hc_le2 (by positivity) (by positivity)
            _ = 2 * Real.exp 3 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by ring)
      rw [cayley_vertical_dyad θ j, norm_sub_rev] at hmvt
      calc ‖φ (cayley θ (Complex.I * (ρ : ℂ))) - φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖
          ≤ 2 * Real.exp 3 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ * ((2 : ℝ)⁻¹ ^ j - ρ) := hmvt
        _ ≤ 2 * Real.exp 3 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ * (2 : ℝ)⁻¹ ^ j :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Real.exp 3 * dyadScale φ θ j := by unfold dyadScale; ring
    -- Step C: Tail piece `‖φ(dyadR j e^{iθ}) - p‖` by telescoping blocks `[dyadR (j+n), dyadR (j+n+1)]`!
    let E_tail : ℝ := Real.exp (80000 * Real.log ((j : ℝ) + 2) + 2 * (10 : ℝ) ^ 13)
    have hstep_m : ∀ n : ℕ,
        ‖φ ((dyadR (j + n + 1) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
          2 * Real.exp 4 * E_tail * dyadScale φ θ j * (3 / 4 : ℝ) ^ n := by
      intro n
      have hup_t : ∀ t : ℝ, 0 < t → Complex.I * (t : ℂ) ∈ uhp := fun t ht => by
        change 0 < (Complex.I * (t : ℂ)).im; simpa using ht
      have hm_step : ‖φ ((dyadR (j + n + 1) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
          2 * Real.exp 3 * dyadScale φ θ (j + n) := by
        have hdj_n_pos : 0 < ‖deriv φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
          have hm : (dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [← cayley_vertical_dyad θ (j + n)]; exact cayley_mem_ball θ (hup_t _ (by positivity))
          exact norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hm)
        have hle_pow : (2 : ℝ)⁻¹ ^ (j + n + 1) ≤ (2 : ℝ)⁻¹ ^ (j + n) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ _)
        have hmvt := complex_mvt_norm_le hle_pow (by positivity)
          (f := fun t : ℝ => φ (cayley θ (Complex.I * (t : ℂ))))
          (f' := fun t : ℝ => deriv φ (cayley θ (Complex.I * (t : ℂ))) *
            (deriv (cayley θ) (Complex.I * (t : ℂ)) * Complex.I))
          (C := 2 * Real.exp 3 * ‖deriv φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
          (fun t ht =>
            hasDerivAt_holo_vertical (hup_t t (lt_of_lt_of_le (by positivity) ht.1))
              (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds (cayley_mem_ball θ (hup_t t (lt_of_lt_of_le (by positivity) ht.1))))))
          (fun t ht => by
            have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
            have hrb := radial_block_distortion_bound hφ hbij.injOn θ (j + n) ht.1 ht.2
            have hmt := cayley_mem_ball θ (hup_t t ht_pos)
            have hdt_pos : 0 < ‖deriv φ (cayley θ (Complex.I * (t : ℂ)))‖ :=
              norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hmt)
            have h1 := Real.exp_le_exp.mpr (abs_le.mp hrb).2
            rw [Real.exp_log (div_pos hdt_pos hdj_n_pos)] at h1
            have hdt_le := (div_le_iff₀ hdj_n_pos).mp h1
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, cayley_norm_deriv θ (hup_t t ht_pos)]
            have hc_le2 : 2 / ‖Complex.I + Complex.I * (t : ℂ)‖ ^ 2 ≤ 2 :=
              div_le_self (by norm_num) (one_le_pow₀ (cayley_norm_denom_ge_one (hup_t t ht_pos)))
            calc ‖deriv φ (cayley θ (Complex.I * (t : ℂ)))‖ * (2 / ‖Complex.I + Complex.I * (t : ℂ)‖ ^ 2)
                ≤ (Real.exp 3 * ‖deriv φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) * 2 :=
                  mul_le_mul hdt_le hc_le2 (by positivity) (by positivity)
              _ = 2 * Real.exp 3 * ‖deriv φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by ring)
        rw [cayley_vertical_dyad θ (j + n + 1), cayley_vertical_dyad θ (j + n), norm_sub_rev] at hmvt
        calc _ ≤ 2 * Real.exp 3 * ‖deriv φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ *
              ((2 : ℝ)⁻¹ ^ (j + n) - (2 : ℝ)⁻¹ ^ (j + n + 1)) := hmvt
          _ ≤ 2 * Real.exp 3 * ‖deriv φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ *
              (2 : ℝ)⁻¹ ^ (j + n) := mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + n + 1) by positivity]) (by positivity)
          _ = 2 * Real.exp 3 * dyadScale φ θ (j + n) := by unfold dyadScale; ring
      -- Bound `dyadScale φ θ (j + n) ≤ Real.exp 1 * E_tail * dyadScale φ θ j * (3 / 4)^n`!
      have hscale_n : dyadScale φ θ (j + n) ≤ Real.exp 1 * E_tail * dyadScale φ θ j * (3 / 4 : ℝ) ^ n := by
        by_cases hn0 : n = 0
        · subst hn0; simp only [Nat.add_zero, pow_zero, mul_one]
          have h1 : 1 ≤ Real.exp 1 * E_tail := by
            have hE : 1 ≤ E_tail := Real.one_le_exp
              (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]))) (by positivity))
            have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
            exact one_le_mul_of_one_le_of_one_le he1 hE
          have hds := dyadScale_pos hφ hbij.injOn θ j
          exact le_mul_of_one_le_left hds.le h1
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hm_bd := hmak (j + n) (by omega) j (by omega)
          have hlog_bd : Real.log (‖deriv φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
              ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) ≤
              (1 / 4 : ℝ) * ((n : ℝ) + 1) + 80000 * Real.log ((j : ℝ) + 2) + 2 * (10 : ℝ) ^ 13 := by
            have h1 := (abs_le.mp hm_bd).2
            rw [Nat.add_sub_cancel_left] at h1
            have h2 := makarov_tail_exp_bound j n
            push_cast at h1 h2 ⊢; linarith
          have hdj_n_pos : 0 < ‖deriv φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
            have hm : (dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
              rw [← cayley_vertical_dyad θ (j + n)]; exact cayley_mem_ball θ (hup_t _ (by positivity))
            exact norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hm)
          have hexp := Real.exp_le_exp.mpr hlog_bd
          rw [Real.exp_log (div_pos hdj_n_pos hdj_pos)] at hexp
          have hd_le := (div_le_iff₀ hdj_pos).mp hexp
          have hexp_split : Real.exp ((1 / 4 : ℝ) * ((n : ℝ) + 1) + 80000 * Real.log ((j : ℝ) + 2) + 2 * (10 : ℝ) ^ 13) =
              Real.exp (1 / 4) * E_tail * (Real.exp (1 / 4)) ^ n := by
            dsimp [E_tail]
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [hexp_split] at hd_le
          have he14_le : Real.exp (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ≤ 3 / 4 := by
            have he1 : Real.exp 1 ≤ 2.8 := by
              have h1 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20)) := by linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
              rw [Real.exp_neg] at h1
              have h2a : (19 / 20 : ℝ) * Real.exp (1 / 20) ≤ 1 := by
                have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 20)).le
                rwa [inv_mul_cancel₀ (Real.exp_pos (1 / 20)).ne'] at this
              have h2 : Real.exp (1 / 20) ≤ 20 / 19 := by linarith
              have h3 : Real.exp 1 ≤ (20 / 19 : ℝ) ^ 20 := by
                rw [show (1 : ℝ) = ((20 : ℕ) : ℝ) * (1 / 20) by norm_num, Real.exp_nat_mul]
                exact pow_le_pow_left₀ (Real.exp_pos _).le h2 20
              exact h3.trans (by norm_num)
            have hpow4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            have h15 : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
              by_contra hgt; push Not at hgt
              have h4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
              have hnum : (3 / 2 : ℝ) ^ 4 > 2.8 := by norm_num
              linarith
            linarith
          have he14_le1 : Real.exp (1 / 4 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
          unfold dyadScale
          rw [pow_add]
          calc ‖deriv φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ * ((2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ n)
              ≤ (Real.exp (1 / 4) * E_tail * Real.exp (1 / 4) ^ n *
                  ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) * ((2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ n) :=
                mul_le_mul_of_nonneg_right hd_le (by positivity)
            _ = Real.exp (1 / 4) * E_tail *
                  (‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ * (2 : ℝ)⁻¹ ^ j) *
                  (Real.exp (1 / 4) * (2 : ℝ)⁻¹) ^ n := by rw [mul_pow]; ring
            _ ≤ Real.exp 1 * E_tail *
                  (‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ * (2 : ℝ)⁻¹ ^ j) * (3 / 4 : ℝ) ^ n := by
                have hpow := pow_le_pow_left₀ (by positivity) he14_le n
                exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he14_le1 (by positivity)) (by positivity))
                  hpow (by positivity) (by positivity)
      calc _ ≤ 2 * Real.exp 3 * dyadScale φ θ (j + n) := hm_step
        _ ≤ 2 * Real.exp 3 * (Real.exp 1 * E_tail * dyadScale φ θ j * (3 / 4 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hscale_n (by positivity)
        _ = 2 * Real.exp 4 * E_tail * dyadScale φ θ j * (3 / 4 : ℝ) ^ n := by
            rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.exp_add]; ring
    have htail_piece : ‖φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - p‖ ≤
        8 * Real.exp 4 * E_tail * dyadScale φ θ j := by
      have hpart : ∀ N : ℕ, ‖φ ((dyadR (j + N) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
          8 * Real.exp 4 * E_tail * dyadScale φ θ j := by
        intro N
        have hsum : ‖φ ((dyadR (j + N) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
            φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
            ∑ n ∈ Finset.range N, 2 * Real.exp 4 * E_tail * dyadScale φ θ j * (3 / 4 : ℝ) ^ n := by
          induction N with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ]
            have htri : ‖φ ((dyadR (j + (n + 1)) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
                φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
                ‖φ ((dyadR (j + n + 1) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
                  φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ +
                ‖φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
                  φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
              have h := norm_add_le
                (φ ((dyadR (j + n + 1) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
                  φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
                (φ ((dyadR (j + n) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
                  φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
              rw [sub_add_sub_cancel] at h
              simpa [Nat.add_assoc] using h
            linarith [hstep_m n]
        have hgeom : ∑ n ∈ Finset.range N, (3 / 4 : ℝ) ^ n ≤ 4 := by
          have h1 : ∀ M : ℕ, ∑ n ∈ Finset.range M, (3 / 4 : ℝ) ^ n = 4 * (1 - (3 / 4 : ℝ) ^ M) := by
            intro M; induction M with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
          rw [h1 N]; linarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) N]
        rw [← Finset.mul_sum] at hsum
        have hcoef_nn : 0 ≤ 2 * Real.exp 4 * E_tail * dyadScale φ θ j :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 4).le) (Real.exp_pos _).le)
            (dyadScale_pos hφ hbij.injOn θ j).le
        calc _ ≤ (2 * Real.exp 4 * E_tail * dyadScale φ θ j) * 4 :=
              hsum.trans (mul_le_mul_of_nonneg_left hgeom hcoef_nn)
          _ = 8 * Real.exp 4 * E_tail * dyadScale φ θ j := by ring
      have hdyad_tend : Tendsto (fun N : ℕ => dyadR (j + N)) atTop (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun N => dyadR_lt_one (j + N)⟩
        have h0 : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ (j + N)) atTop (𝓝 0) := by
          simpa [Function.comp_def, Nat.add_comm] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).comp
              (tendsto_add_atTop_nat j)
        have h1 : Tendsto (fun N : ℕ => (1 - (2 : ℝ)⁻¹ ^ (j + N)) / (1 + (2 : ℝ)⁻¹ ^ (j + N))) atTop
            (𝓝 ((1 - 0) / (1 + 0))) := (tendsto_const_nhds.sub h0).div (tendsto_const_nhds.add h0) (by norm_num)
        simpa [dyadR] using h1
      have ht_seq : Tendsto (fun N : ℕ => ‖φ ((dyadR (j + N) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) atTop
          (𝓝 ‖p - φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :=
        ((hrad.1.comp hdyad_tend).sub tendsto_const_nhds).norm
      rw [norm_sub_rev]
      exact le_of_tendsto ht_seq (Filter.Eventually.of_forall hpart)
    -- Combine arc + radial + tail pieces!
    have htri : ‖φ (cayley θ z) - p‖ ≤
        ‖φ (cayley θ z) - φ (cayley θ (Complex.I * (ρ : ℂ)))‖ +
        ‖φ (cayley θ (Complex.I * (ρ : ℂ))) - φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ +
        ‖φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - p‖ := by
      have h1 := norm_add_le
        (φ (cayley θ z) - φ (cayley θ (Complex.I * (ρ : ℂ))))
        (φ (cayley θ (Complex.I * (ρ : ℂ))) - p)
      rw [sub_add_sub_cancel] at h1
      have h2 := norm_add_le
        (φ (cayley θ (Complex.I * (ρ : ℂ))) - φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - p)
      rw [sub_add_sub_cancel] at h2
      linarith
    have hpi_eps_ge1 : 1 ≤ (Real.pi / ε) ^ 6 :=
      one_le_pow₀ ((one_le_div hε0).mpr (by linarith [Real.pi_gt_three]))
    have hE_ge1 : 1 ≤ E_tail := Real.one_le_exp
      (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]))) (by positivity))
    have hds_nn : 0 ≤ dyadScale φ θ j := (dyadScale_pos hφ hbij.injOn θ j).le
    have hcoef : (Real.pi * Real.exp 3 + 2 * Real.exp 3 + 8 * Real.exp 4) * E_tail ≤
        Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) := by
      have hsum_le : Real.pi * Real.exp 3 + 2 * Real.exp 3 + 8 * Real.exp 4 ≤ Real.exp ((10 : ℝ) ^ 13) := by
        have he1 : Real.exp 1 ≤ 3 := by
          have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
          rw [Real.exp_neg] at h1
          have h2a : (9 / 10 : ℝ) * Real.exp (1 / 10) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 10)).le
            rwa [inv_mul_cancel₀ (Real.exp_pos (1 / 10)).ne'] at this
          have h2 : Real.exp (1 / 10) ≤ 10 / 9 := by linarith
          have h3 : Real.exp 1 ≤ (10 / 9 : ℝ) ^ 10 := by
            rw [show (1 : ℝ) = ((10 : ℕ) : ℝ) * (1 / 10) by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_pos _).le h2 10
          exact h3.trans (by norm_num)
        have he3 : Real.exp 3 ≤ 27 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 3).trans (by norm_num)
        have he4 : Real.exp 4 ≤ 81 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 4).trans (by norm_num)
        have hlin : (10 : ℝ) ^ 13 + 1 ≤ Real.exp ((10 : ℝ) ^ 13) := Real.add_one_le_exp _
        have hpi_e3 : Real.pi * Real.exp 3 ≤ 4 * 27 :=
          mul_le_mul Real.pi_lt_four.le he3 (Real.exp_pos 3).le (by norm_num)
        linarith only [hpi_e3, he3, he4, hlin]
      calc (Real.pi * Real.exp 3 + 2 * Real.exp 3 + 8 * Real.exp 4) * E_tail
          ≤ Real.exp ((10 : ℝ) ^ 13) * E_tail := mul_le_mul_of_nonneg_right hsum_le (by positivity)
        _ = Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) := by
            dsimp [E_tail]; rw [← Real.exp_add]; congr 1; ring
    have hsum3 : ‖φ (cayley θ z) - p‖ ≤
        ((Real.pi * Real.exp 3 + 2 * Real.exp 3 + 8 * Real.exp 4) * E_tail) *
          (Real.pi / ε) ^ 6 * dyadScale φ θ j := by
      have h1 : Real.pi * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j ≤
          Real.pi * Real.exp 3 * E_tail * (Real.pi / ε) ^ 6 * dyadScale φ θ j := by
        have hnn : 0 ≤ Real.pi * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j :=
          mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le)
            (pow_nonneg (div_nonneg Real.pi_pos.le hε0.le) 6)) hds_nn
        calc _ = 1 * (Real.pi * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j) := (one_mul _).symm
          _ ≤ E_tail * (Real.pi * Real.exp 3 * (Real.pi / ε) ^ 6 * dyadScale φ θ j) :=
              mul_le_mul_of_nonneg_right hE_ge1 hnn
          _ = _ := by ring
      have h2 : 2 * Real.exp 3 * dyadScale φ θ j ≤
          2 * Real.exp 3 * E_tail * (Real.pi / ε) ^ 6 * dyadScale φ θ j := by
        have hprod : 1 ≤ E_tail * (Real.pi / ε) ^ 6 := one_le_mul_of_one_le_of_one_le hE_ge1 hpi_eps_ge1
        have hnn : 0 ≤ 2 * Real.exp 3 * dyadScale φ θ j :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hds_nn
        calc _ = 1 * (2 * Real.exp 3 * dyadScale φ θ j) := (one_mul _).symm
          _ ≤ (E_tail * (Real.pi / ε) ^ 6) * (2 * Real.exp 3 * dyadScale φ θ j) :=
              mul_le_mul_of_nonneg_right hprod hnn
          _ = _ := by ring
      have h3 : 8 * Real.exp 4 * E_tail * dyadScale φ θ j ≤
          8 * Real.exp 4 * E_tail * (Real.pi / ε) ^ 6 * dyadScale φ θ j := by
        have hnn : 0 ≤ 8 * Real.exp 4 * E_tail * dyadScale φ θ j :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Real.exp_pos _).le) hds_nn
        calc _ = 1 * (8 * Real.exp 4 * E_tail * dyadScale φ θ j) := (one_mul _).symm
          _ ≤ (Real.pi / ε) ^ 6 * (8 * Real.exp 4 * E_tail * dyadScale φ θ j) :=
              mul_le_mul_of_nonneg_right hpi_eps_ge1 hnn
          _ = _ := by ring
      linarith
    exact hsum3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) hds_nn)

/-! ### 4. Wide-cone lower harmonic function `stolzLowerHarm` -/


end

end Conjectures.BrownianBuriedPoints.LandingStolzCone
