import Conjectures.BrownianBuriedPoints.Landing.RiemannMap
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingMakarovMGF

open Complex Set Topology Filter Metric MeasureTheory intervalIntegral
open Conjectures.BrownianBuriedPoints.LandingCauchyHomology
open Conjectures.BrownianBuriedPoints.LandingRiemannMap
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open scoped ENNReal Real

noncomputable section

/-! ### 1. Holomorphic log-derivative `g = log φ'` and Bloch bounds -/

/-- Any univalent holomorphic map `φ` on `ball 0 1` admits a holomorphic log-derivative
`g` on `ball 0 1` with `exp (g z) = deriv φ z`, `‖deriv g z‖ ≤ 6 / (1 - ‖z‖^2)`, and
`‖deriv (deriv g) z‖ ≤ 24 / (1 - ‖z‖)^2`. -/
lemma exists_log_deriv_bloch {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn φ (Metric.ball 0 1)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (g z) = deriv φ z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (g z).re = Real.log ‖deriv φ z‖) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ 6 / (1 - ‖z‖ ^ 2)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv (deriv g) z‖ ≤ 24 / (1 - ‖z‖) ^ 2) := by
  have hU_conn : IsConnected (Metric.ball (0 : ℂ) 1) :=
    ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball 0 1).isPreconnected⟩
  have hUc_conn : IsConnected (Metric.ball (0 : ℂ) 1)ᶜ := isConnected_compl_ball 0 zero_lt_one
  have hunb : ∀ w ∈ (Metric.ball (0 : ℂ) 1)ᶜ,
      ¬ Bornology.IsBounded (connectedComponentIn (Metric.ball (0 : ℂ) 1)ᶜ w) := by
    intro w hw hbdd
    have heq : connectedComponentIn (Metric.ball (0 : ℂ) 1)ᶜ w = (Metric.ball (0 : ℂ) 1)ᶜ :=
      Set.Subset.antisymm (connectedComponentIn_subset _ _)
        (hUc_conn.isPreconnected.subset_connectedComponentIn hw subset_rfl)
    rw [heq] at hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
    set z : ℂ := ((max R 1 + 1 : ℝ) : ℂ)
    have hpos_m : 0 < max R 1 + 1 := by linarith [le_max_right R 1]
    have hzn : ‖z‖ = max R 1 + 1 := by
      dsimp only [z]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_m]
    have hz_out : z ∈ (Metric.ball (0 : ℂ) 1)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, hzn]
      linarith [le_max_right R 1]
    have hle := Metric.mem_closedBall.mp (hR hz_out)
    rw [dist_zero_right, hzn] at hle
    linarith [le_max_left R 1]
  have hd_diff : DifferentiableOn ℂ (deriv φ) (Metric.ball 0 1) := hφ.deriv Metric.isOpen_ball
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv φ z ≠ 0 := fun z hz =>
    holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj hz
  obtain ⟨g, hg_diff, hg_exp⟩ := exists_holo_log Metric.isOpen_ball hU_conn hunb hd_diff hd_ne
  have hg_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, (g z).re = Real.log ‖deriv φ z‖ := fun z hz => by
    rw [← hg_exp z hz, Complex.norm_exp, Real.log_exp]
  have hg_deriv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = deriv (deriv φ) z / deriv φ z := by
    intro z hz
    have h1 : HasDerivAt (fun w => Complex.exp (g w)) (Complex.exp (g z) * deriv g z) z :=
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
    have hloc : (fun w => Complex.exp (g w)) =ᶠ[𝓝 z] deriv φ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hg_exp
    have heq : Complex.exp (g z) * deriv g z = deriv (deriv φ) z := by
      rw [← h1.deriv, hloc.deriv_eq]
    rw [hg_exp z hz] at heq
    exact eq_div_of_mul_eq (hd_ne z hz) (by rw [mul_comm]; exact heq)
  have hg_bloch : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ 6 / (1 - ‖z‖ ^ 2) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hkb := koebe_second_deriv_bound hφ hinj hz
    rw [← hg_deriv_eq z hz] at hkb
    have htri : ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv g z‖ ≤
        ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv g z - 2 * starRingEnd ℂ z‖ + ‖2 * starRingEnd ℂ z‖ := by
      have h := norm_add_le (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv g z - 2 * starRingEnd ℂ z) (2 * starRingEnd ℂ z)
      rwa [sub_add_cancel] at h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      norm_mul, Complex.norm_ofNat, RCLike.norm_conj] at htri
    have h6 : (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ≤ 6 := by linarith
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have hg_d2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv (deriv g) z‖ ≤ 24 / (1 - ‖z‖) ^ 2 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    set r : ℝ := (1 - ‖z‖) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hz1)
    have hcb_sub : Metric.closedBall z r ⊆ Metric.ball (0 : ℂ) 1 := fun w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        have h := norm_add_le (w - z) z; rwa [sub_add_cancel] at h
      dsimp [r] at hw; linarith
    have hdc : DiffContOnCl ℂ (deriv g) (Metric.ball z r) :=
      ((hg_diff.deriv Metric.isOpen_ball).mono hcb_sub).diffContOnCl_ball subset_rfl
    have hbd_sph : ∀ w ∈ Metric.sphere z r, ‖deriv g w‖ ≤ 12 / (1 - ‖z‖) := fun w hw => by
      have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := hcb_sub (Metric.sphere_subset_closedBall hw)
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      have h1mw : (1 - ‖z‖) / 2 ≤ 1 - ‖w‖ := by
        have hws : ‖w - z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
        have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
          have h := norm_add_le (w - z) z; rwa [sub_add_cancel] at h
        dsimp [r] at hws; linarith
      have hsq_ge : (1 - ‖z‖) / 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      calc ‖deriv g w‖ ≤ 6 / (1 - ‖w‖ ^ 2) := hg_bloch w hw_ball
        _ ≤ 6 / ((1 - ‖z‖) / 2) := div_le_div_of_nonneg_left (by norm_num) (half_pos (sub_pos.mpr hz1)) hsq_ge
        _ = 12 / (1 - ‖z‖) := by rw [div_div_eq_mul_div]; ring
    have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc hbd_sph
    have hrew : 12 / (1 - ‖z‖) / r = 24 / (1 - ‖z‖) ^ 2 := by
      dsimp [r]; field_simp [(sub_pos.mpr hz1).ne']; ring
    linarith
  exact ⟨g, hg_diff, hg_exp, hg_re, hg_bloch, hg_d2⟩

/-! ### 2. Makarov MGF ODE & Gronwall bound -/

/-- Polar Green identity for a holomorphic function `h` on a neighborhood of `closedBall 0 1`:
if `M(ρ) = (2π)⁻¹ ∫₀^{2π} exp(α Re h(ρ e^{iθ})) dθ`, then
`(ρ M'(ρ))' = (α² ρ / (2π)) ∫₀^{2π} ‖h'(ρ e^{iθ})‖² exp(α Re h(ρ e^{iθ})) dθ`. -/
lemma polar_mgf_ode {h : ℂ → ℂ} {R_dom : ℝ} (hR_gt : 1 < R_dom)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R_dom)) (α : ℝ) :
    let M : ℝ → ℝ := fun ρ =>
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (α * (h ((ρ : ℂ) * Complex.exp (Complex.I * θ))).re)
    let M' : ℝ → ℝ := fun ρ =>
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        α * (deriv h ((ρ : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)).re *
          Real.exp (α * (h ((ρ : ℂ) * Complex.exp (Complex.I * θ))).re)
    (∀ ρ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt M (M' ρ) ρ) ∧
    (∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => t * M' t)
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          α ^ 2 * ρ * ‖deriv h ((ρ : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 *
            Real.exp (α * (h ((ρ : ℂ) * Complex.exp (Complex.I * θ))).re)) ρ) := by
  intro M M'
  set δ_dom : ℝ := (R_dom - 1) / 2
  have hδ_pos : 0 < δ_dom := half_pos (sub_pos.mpr hR_gt)
  have hball_in : ∀ t ∈ Set.Ioo (-δ_dom) (1 + δ_dom), ∀ θ : ℝ,
      (t : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.ball (0 : ℂ) R_dom := by
    intro t ht θ
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have habs : |t| < 1 + δ_dom := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    dsimp [δ_dom] at habs; linarith
  have hh1 : DifferentiableOn ℂ (deriv h) (Metric.ball 0 R_dom) := hh.deriv Metric.isOpen_ball
  have hh2 : DifferentiableOn ℂ (deriv (deriv h)) (Metric.ball 0 R_dom) := hh1.deriv Metric.isOpen_ball
  -- Helper: `HasDerivAt` of `t ↦ (t : ℂ) * exp(I * θ)`
  have hdz_t : ∀ (t θ : ℝ), HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.exp (Complex.I * θ))
      (Complex.exp (Complex.I * θ)) t := fun t θ => by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (Complex.exp (Complex.I * θ))
  -- Helper: `HasDerivAt` of `θ ↦ (t : ℂ) * exp(I * θ)`
  have hdz_θ : ∀ (t θ : ℝ), HasDerivAt (fun s : ℝ => (t : ℂ) * Complex.exp (Complex.I * s))
      ((t : ℂ) * (Complex.exp (Complex.I * θ) * Complex.I)) θ := fun t θ => by
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) (Complex.I * 1) θ :=
      Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
        (Complex.exp (Complex.I * θ) * Complex.I) θ := by
      simpa [mul_one] using h1.cexp
    exact h2.const_mul (t : ℂ)
  -- Uniform bounds on `h`, `h'`, `h''` on compact `closedBall 0 (1 + δ_dom)`
  have hcb_sub : Metric.closedBall (0 : ℂ) (1 + δ_dom) ⊆ Metric.ball (0 : ℂ) R_dom :=
    Metric.closedBall_subset_ball (by dsimp [δ_dom]; linarith)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) (1 + δ_dom)).exists_bound_of_continuousOn
    (hh.continuousOn.mono hcb_sub)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) (1 + δ_dom)).exists_bound_of_continuousOn
    (hh1.continuousOn.mono hcb_sub)
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) (1 + δ_dom)).exists_bound_of_continuousOn
    (hh2.continuousOn.mono hcb_sub)
  have hmem_cb : ∀ t ∈ Metric.ball (0 : ℝ) (1 + δ_dom), ∀ θ : ℝ,
      (t : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.closedBall (0 : ℂ) (1 + δ_dom) := by
    intro t ht θ
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have := Metric.mem_ball.mp ht; rw [Real.dist_eq, sub_zero] at this; exact this.le
  -- Part 1: `HasDerivAt M (M' ρ) ρ` for `ρ ∈ [0, 1]`
  have hPart1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt M (M' ρ) ρ := by
    intro ρ hρ
    let F : ℝ → ℝ → ℝ := fun t θ => Real.exp (α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re)
    let F' : ℝ → ℝ → ℝ := fun t θ =>
      α * (deriv h ((t : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)).re * F t θ
    have hρ_in : ρ ∈ Metric.ball (0 : ℝ) (1 + δ_dom) := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]; linarith [hρ.2]
    have hder := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (F := F) (F' := F') (x₀ := ρ)
      (s := Metric.ball (0 : ℝ) (1 + δ_dom))
      (bound := fun _ => |α| * max M1 0 * Real.exp (|α| * max M0 0))
      (Metric.isOpen_ball.mem_nhds hρ_in) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · exact hder.const_mul (2 * Real.pi)⁻¹
    · filter_upwards [Metric.isOpen_ball.mem_nhds hρ_in] with t ht
      have hcont : Continuous (F t) := by
        refine Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp ?_))
        exact hh.continuousOn.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))) fun θ => hcb_sub (hmem_cb t ht θ)
      exact hcont.aestronglyMeasurable
    · have hcont : Continuous (F ρ) := by
        refine Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp ?_))
        exact hh.continuousOn.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))) fun θ => hcb_sub (hmem_cb ρ hρ_in θ)
      exact hcont.intervalIntegrable _ _
    · have hcont : Continuous (F' ρ) := by
        have hc1 : Continuous (fun θ : ℝ => deriv h ((ρ : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)) :=
          (hh1.continuousOn.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))) fun θ => hcb_sub (hmem_cb ρ hρ_in θ)).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        have hc2 : Continuous (F ρ) :=
          Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
            (hh.continuousOn.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))) fun θ => hcb_sub (hmem_cb ρ hρ_in θ))))
        exact ((continuous_const.mul (Complex.continuous_re.comp hc1)).mul hc2)
      exact hcont.aestronglyMeasurable
    · filter_upwards with θ _ t ht
      dsimp only [F', F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcb := hmem_cb t ht θ
      have hre1 : |(deriv h ((t : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)).re| ≤ max M1 0 := by
        calc |(deriv h ((t : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)).re|
            ≤ ‖deriv h ((t : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)‖ :=
              Complex.abs_re_le_norm _
          _ = ‖deriv h ((t : ℂ) * Complex.exp (Complex.I * θ))‖ := by
              rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
          _ ≤ max M1 0 := (hM1 _ hcb).trans (le_max_left _ _)
      have hexp1 : Real.exp (α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re) ≤ Real.exp (|α| * max M0 0) := by
        apply Real.exp_le_exp.mpr
        calc α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re
            ≤ |α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re| := le_abs_self _
          _ = |α| * |(h ((t : ℂ) * Complex.exp (Complex.I * θ))).re| := abs_mul _ _
          _ ≤ |α| * ‖h ((t : ℂ) * Complex.exp (Complex.I * θ))‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
          _ ≤ |α| * max M0 0 := mul_le_mul_of_nonneg_left ((hM0 _ hcb).trans (le_max_left _ _)) (abs_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hre1 (abs_nonneg _)) hexp1
        (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (le_max_right _ _))
    · filter_upwards with θ _ t ht
      have hdh : HasDerivAt h (deriv h ((t : ℂ) * Complex.exp (Complex.I * θ))) ((t : ℂ) * Complex.exp (Complex.I * θ)) :=
        (hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb_sub (hmem_cb t ht θ)))).hasDerivAt
      have hcomp : HasDerivAt (fun s : ℝ => h ((s : ℂ) * Complex.exp (Complex.I * θ)))
          (deriv h ((t : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)) t := by
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using hdh.scomp t (hdz_t t θ)
      have hre : HasDerivAt (fun s : ℝ => (h ((s : ℂ) * Complex.exp (Complex.I * θ))).re)
          (deriv h ((t : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
      have hexp := (hre.const_mul α).exp
      simpa [F, F', mul_comm, mul_assoc, mul_left_comm] using hexp
  -- Part 2: `HasDerivAt (fun t => t * M' t) ... ρ` using polar Cauchy-Riemann + periodic FTC in `θ`!
  refine ⟨hPart1, fun ρ hρ => ?_⟩
  let z : ℝ → ℝ → ℂ := fun t θ => (t : ℂ) * Complex.exp (Complex.I * θ)
  let W : ℝ → ℝ → ℂ := fun t θ => z t θ * deriv h (z t θ)
  let F : ℝ → ℝ → ℝ := fun t θ => Real.exp (α * (h (z t θ)).re)
  let G : ℝ → ℝ → ℝ := fun t θ => α * (W t θ).re * F t θ
  let G' : ℝ → ℝ → ℝ := fun t θ =>
    α * (((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re * F t θ +
      (W t θ).re * (α * (deriv h (z t θ) * Complex.exp (Complex.I * θ)).re * F t θ))
  have hM'_eq : ∀ t : ℝ, t * M' t = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G t θ := by
    intro t
    dsimp only [M', G, W, z, F]
    rw [← mul_assoc, mul_comm t (2 * Real.pi)⁻¹, mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1; congr 1; ext θ
    have hre_t : ((t : ℂ) * Complex.exp (Complex.I * θ) * deriv h ((t : ℂ) * Complex.exp (Complex.I * θ))).re =
        t * (deriv h ((t : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)).re := by
      have : (t : ℂ) * Complex.exp (Complex.I * θ) * deriv h ((t : ℂ) * Complex.exp (Complex.I * θ)) =
          (t : ℂ) * (deriv h ((t : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)) := by ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre_t]; ring
  have hρ_in : ρ ∈ Metric.ball (0 : ℝ) (1 + δ_dom) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]; linarith [hρ.2]
  have hB_const : 0 ≤ |α| * ((max M1 0 + (1 + δ_dom) * max M2 0) +
      (1 + δ_dom) * max M1 0 * (|α| * max M1 0)) * Real.exp (|α| * max M0 0) := by positivity
  have hder_G := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (F := G) (F' := G') (x₀ := ρ)
    (s := Metric.ball (0 : ℝ) (1 + δ_dom))
    (bound := fun _ => |α| * ((max M1 0 + (1 + δ_dom) * max M2 0) +
      (1 + δ_dom) * max M1 0 * (|α| * max M1 0)) * Real.exp (|α| * max M0 0))
    (Metric.isOpen_ball.mem_nhds hρ_in) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · -- Now show `∫₀^{2π} G' ρ θ dθ = ∫₀^{2π} α² ρ ‖h'(z ρ θ)‖² F ρ θ dθ` via periodic FTC!
    have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), G' ρ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), α ^ 2 * ρ * ‖deriv h (z ρ θ)‖ ^ 2 * F ρ θ := by
      -- For `ρ = 0`, both integrands have integral `0` (Wait: at `ρ = 0`, `W 0 θ = 0`, `G' 0 θ = α * Re(h'(0) e^{iθ}) * exp(α Re h(0))`,
      -- whose integral over `[0, 2π]` IS `0`, and RHS is `0`!!).
      by_cases hρ0 : ρ = 0
      · subst hρ0
        have hrhs0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), α ^ 2 * 0 * ‖deriv h (z 0 θ)‖ ^ 2 * F 0 θ) = 0 := by
          simp
        rw [hrhs0]
        -- `G' 0 θ = α * exp(α Re h 0) * Re(deriv h 0 * exp(I * θ))`, which is the θ-derivative of
        -- `α * exp(α Re h 0) * Im(deriv h 0 * exp(I * θ))` (periodic on `[0, 2π]`)!
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun θ : ℝ => α * Real.exp (α * (h 0).re) * (deriv h 0 * Complex.exp (Complex.I * θ)).im)
          (f' := G' 0) (a := (0 : ℝ)) (b := 2 * Real.pi) (fun θ _ => ?_) ?_
        · have hper : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) := by
            rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_comm Complex.I, Complex.ofReal_mul, Complex.ofReal_ofNat]
            exact Complex.exp_two_pi_mul_I
          rw [hftc, hper, sub_self]
        · have h1 : HasDerivAt (fun s : ℝ => deriv h 0 * Complex.exp (Complex.I * s))
              (deriv h 0 * (Complex.exp (Complex.I * θ) * Complex.I)) θ := by
            have hd0 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) (Complex.I * 1) θ :=
              Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
            simpa [mul_one] using hd0.cexp.const_mul (deriv h 0)
          have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h1).const_mul (α * Real.exp (α * (h 0).re))
          refine h2.congr_deriv ?_
          dsimp only [G', W, z, F]
          simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.zero_re, zero_mul,
            Complex.imCLM_apply]
          have him_eq : (deriv h 0 * (Complex.exp (Complex.I * θ) * Complex.I)).im =
              (deriv h 0 * Complex.exp (Complex.I * θ)).re := by
            have : deriv h 0 * (Complex.exp (Complex.I * θ) * Complex.I) =
                (deriv h 0 * Complex.exp (Complex.I * θ)) * Complex.I := by ring
            rw [this, Complex.mul_I_im]
          rw [him_eq]; ring
        · have hcont : Continuous (G' 0) := by
            dsimp only [G', W, z, F]
            simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.zero_re]
            fun_prop
          exact hcont.intervalIntegrable _ _
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρ0)
        -- Key identity: `G' ρ θ - α² ρ ‖h'(z ρ θ)‖² F ρ θ = (α / ρ) * ∂_θ ((W ρ θ).im * F ρ θ)`!
        let P : ℝ → ℝ := fun θ => (α / ρ) * ((W ρ θ).im * F ρ θ)
        have hP_deriv : ∀ θ : ℝ, HasDerivAt P (G' ρ θ - α ^ 2 * ρ * ‖deriv h (z ρ θ)‖ ^ 2 * F ρ θ) θ := by
          intro θ
          have hz_in : z ρ θ ∈ Metric.ball (0 : ℂ) R_dom := hcb_sub (hmem_cb ρ hρ_in θ)
          have hdh : HasDerivAt h (deriv h (z ρ θ)) (z ρ θ) :=
            (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hz_in)).hasDerivAt
          have hdh1 : HasDerivAt (deriv h) (deriv (deriv h) (z ρ θ)) (z ρ θ) :=
            (hh1.differentiableAt (Metric.isOpen_ball.mem_nhds hz_in)).hasDerivAt
          have hW_θ : HasDerivAt (W ρ)
              ((deriv h (z ρ θ) + z ρ θ * deriv (deriv h) (z ρ θ)) * (z ρ θ * Complex.I)) θ := by
            have h1 : HasDerivAt (z ρ) (z ρ θ * Complex.I) θ := by
              simpa [z, mul_assoc] using hdz_θ ρ θ
            have h2 : HasDerivAt (fun s => deriv h (z ρ s)) (deriv (deriv h) (z ρ θ) * (z ρ θ * Complex.I)) θ := by
              simpa [Function.comp_def, smul_eq_mul, mul_comm] using hdh1.scomp θ h1
            have h3 := h1.mul h2
            exact h3.congr_deriv (by ring)
          have hWim_θ : HasDerivAt (fun s => (W ρ s).im)
              (ρ * ((deriv h (z ρ θ) + z ρ θ * deriv (deriv h) (z ρ θ)) * Complex.exp (Complex.I * θ)).re) θ := by
            have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hW_θ
            refine h1.congr_deriv ?_
            simp only [Complex.imCLM_apply, z]
            have hrew : (deriv h ((ρ : ℂ) * Complex.exp (Complex.I * θ)) +
                (ρ : ℂ) * Complex.exp (Complex.I * θ) * deriv (deriv h) ((ρ : ℂ) * Complex.exp (Complex.I * θ))) *
                ((ρ : ℂ) * Complex.exp (Complex.I * θ) * Complex.I) =
                ((ρ : ℂ) * ((deriv h ((ρ : ℂ) * Complex.exp (Complex.I * θ)) +
                  (ρ : ℂ) * Complex.exp (Complex.I * θ) * deriv (deriv h) ((ρ : ℂ) * Complex.exp (Complex.I * θ))) *
                  Complex.exp (Complex.I * θ))) * Complex.I := by ring
            rw [hrew, Complex.mul_I_im, Complex.re_ofReal_mul]
          have hF_θ : HasDerivAt (F ρ) (-α * (W ρ θ).im * F ρ θ) θ := by
            have h1 : HasDerivAt (z ρ) (z ρ θ * Complex.I) θ := by
              simpa [z, mul_assoc] using hdz_θ ρ θ
            have h2 : HasDerivAt (fun s => h (z ρ s)) (deriv h (z ρ θ) * (z ρ θ * Complex.I)) θ := by
              simpa [Function.comp_def, smul_eq_mul, mul_comm] using hdh.scomp θ h1
            have h3 : HasDerivAt (fun s => (h (z ρ s)).re) (-(W ρ θ).im) θ := by
              have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h2
              refine hre.congr_deriv ?_
              simp only [Complex.reCLM_apply, W]
              have : deriv h (z ρ θ) * (z ρ θ * Complex.I) = (z ρ θ * deriv h (z ρ θ)) * Complex.I := by ring
              rw [this, Complex.mul_I_re]
            have h4 := (h3.const_mul α).exp
            refine h4.congr_deriv ?_
            dsimp only [F]; ring
          have hprod := (hWim_θ.mul hF_θ).const_mul (α / ρ)
          refine hprod.congr_deriv ?_
          dsimp only [G']
          have hW_sq : (W ρ θ).re ^ 2 + (W ρ θ).im ^ 2 = ρ ^ 2 * ‖deriv h (z ρ θ)‖ ^ 2 := by
            rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
            dsimp only [W, z]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
              mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
          have hWre_eq : (W ρ θ).re = ρ * (deriv h (z ρ θ) * Complex.exp (Complex.I * θ)).re := by
            dsimp only [W, z]
            have : (ρ : ℂ) * Complex.exp (Complex.I * θ) * deriv h ((ρ : ℂ) * Complex.exp (Complex.I * θ)) =
                (ρ : ℂ) * (deriv h ((ρ : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)) := by ring
            rw [this, Complex.re_ofReal_mul]
          have hstep : α * ((W ρ θ).re * (α * (deriv h (z ρ θ) * Complex.exp (Complex.I * θ)).re * F ρ θ)) -
              α ^ 2 * ρ * ‖deriv h (z ρ θ)‖ ^ 2 * F ρ θ =
              (α / ρ) * ((W ρ θ).im * (-α * (W ρ θ).im * F ρ θ)) := by
            have h1 : (W ρ θ).re * (deriv h (z ρ θ) * Complex.exp (Complex.I * θ)).re = (W ρ θ).re ^ 2 / ρ := by
              rw [hWre_eq]; field_simp [hρ_pos.ne']
            rw [show α * ((W ρ θ).re * (α * (deriv h (z ρ θ) * Complex.exp (Complex.I * θ)).re * F ρ θ)) =
                α ^ 2 * F ρ θ * ((W ρ θ).re * (deriv h (z ρ θ) * Complex.exp (Complex.I * θ)).re) by ring, h1]
            field_simp [hρ_pos.ne']
            linear_combination α ^ 2 * F ρ θ * hW_sq
          have hstep2 : (α / ρ) * (ρ * ((deriv h (z ρ θ) + z ρ θ * deriv (deriv h) (z ρ θ)) * Complex.exp (Complex.I * θ)).re * F ρ θ) =
              α * (((deriv h (z ρ θ) + z ρ θ * deriv (deriv h) (z ρ θ)) * Complex.exp (Complex.I * θ)).re * F ρ θ) := by
            field_simp [hρ_pos.ne']
          rw [mul_add, hstep2]
          linarith [hstep]
        have hz_cont : Continuous (z ρ) := continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        have hh_c : Continuous (fun θ => h (z ρ θ)) := hh.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb ρ hρ_in θ)
        have hh1_c : Continuous (fun θ => deriv h (z ρ θ)) := hh1.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb ρ hρ_in θ)
        have hh2_c : Continuous (fun θ => deriv (deriv h) (z ρ θ)) := hh2.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb ρ hρ_in θ)
        have hexp_c : Continuous (fun θ : ℝ => Complex.exp (Complex.I * θ)) :=
          Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        have hF_c : Continuous (F ρ) := Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp hh_c))
        have hW_c : Continuous (W ρ) := hz_cont.mul hh1_c
        have hcont_G' : Continuous (G' ρ) :=
          continuous_const.mul (((Complex.continuous_re.comp ((hh1_c.add (hz_cont.mul hh2_c)).mul hexp_c)).mul hF_c).add
            ((Complex.continuous_re.comp hW_c).mul ((continuous_const.mul (Complex.continuous_re.comp (hh1_c.mul hexp_c))).mul hF_c)))
        have hcont_R : Continuous (fun θ => α ^ 2 * ρ * ‖deriv h (z ρ θ)‖ ^ 2 * F ρ θ) :=
          (continuous_const.mul (hh1_c.norm.pow 2)).mul hF_c
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
          (fun θ _ => hP_deriv θ) ((hcont_G'.sub hcont_R).intervalIntegrable _ _)
        have hper : P (2 * Real.pi) = P 0 := by
          have he : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) := by
            rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_comm Complex.I, Complex.ofReal_mul, Complex.ofReal_ofNat]
            exact Complex.exp_two_pi_mul_I
          dsimp only [P, W, F, z]; rw [he]
        rw [hper, sub_self, intervalIntegral.integral_sub (hcont_G'.intervalIntegrable _ _) (hcont_R.intervalIntegrable _ _)] at hftc
        exact sub_eq_zero.mp hftc
    have hfun : (fun t => t * M' t) = fun t => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G t θ :=
      funext hM'_eq
    rw [hfun, ← hint_eq]
    exact hder_G.const_mul (2 * Real.pi)⁻¹
  · filter_upwards [Metric.isOpen_ball.mem_nhds hρ_in] with t ht
    have hz_cont : Continuous (z t) := continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hh_c : Continuous (fun θ => h (z t θ)) := hh.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb t ht θ)
    have hh1_c : Continuous (fun θ => deriv h (z t θ)) := hh1.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb t ht θ)
    exact ((continuous_const.mul (Complex.continuous_re.comp (hz_cont.mul hh1_c))).mul
      (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp hh_c)))).aestronglyMeasurable
  · have hz_cont : Continuous (z ρ) := continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hh_c : Continuous (fun θ => h (z ρ θ)) := hh.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb ρ hρ_in θ)
    have hh1_c : Continuous (fun θ => deriv h (z ρ θ)) := hh1.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb ρ hρ_in θ)
    exact ((continuous_const.mul (Complex.continuous_re.comp (hz_cont.mul hh1_c))).mul
      (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp hh_c)))).intervalIntegrable _ _
  · have hz_cont : Continuous (z ρ) := continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hh_c : Continuous (fun θ => h (z ρ θ)) := hh.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb ρ hρ_in θ)
    have hh1_c : Continuous (fun θ => deriv h (z ρ θ)) := hh1.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb ρ hρ_in θ)
    have hh2_c : Continuous (fun θ => deriv (deriv h) (z ρ θ)) := hh2.continuousOn.comp_continuous hz_cont fun θ => hcb_sub (hmem_cb ρ hρ_in θ)
    have hexp_c : Continuous (fun θ : ℝ => Complex.exp (Complex.I * θ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hF_c : Continuous (F ρ) := Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp hh_c))
    have hW_c : Continuous (W ρ) := hz_cont.mul hh1_c
    exact (continuous_const.mul (((Complex.continuous_re.comp ((hh1_c.add (hz_cont.mul hh2_c)).mul hexp_c)).mul hF_c).add
      ((Complex.continuous_re.comp hW_c).mul ((continuous_const.mul (Complex.continuous_re.comp (hh1_c.mul hexp_c))).mul hF_c)))).aestronglyMeasurable
  · filter_upwards with θ _ t ht
    have hcb := hmem_cb t ht θ
    have hz_bd : ‖z t θ‖ ≤ 1 + δ_dom := by
      have h1 := Metric.mem_closedBall.mp hcb
      rwa [dist_zero_right] at h1
    have hF_bd : F t θ ≤ Real.exp (|α| * max M0 0) := by
      apply Real.exp_le_exp.mpr
      calc α * (h (z t θ)).re ≤ |α| * |(h (z t θ)).re| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |α| * ‖h (z t θ)‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
        _ ≤ |α| * max M0 0 := mul_le_mul_of_nonneg_left ((hM0 _ hcb).trans (le_max_left _ _)) (abs_nonneg _)
    have hterm1 : |((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re| ≤
        max M1 0 + (1 + δ_dom) * max M2 0 := by
      calc |((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re|
          ≤ ‖(deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)‖ := by
            rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ ‖deriv h (z t θ)‖ + ‖z t θ‖ * ‖deriv (deriv h) (z t θ)‖ := by
            simpa [norm_mul] using norm_add_le (deriv h (z t θ)) (z t θ * deriv (deriv h) (z t θ))
        _ ≤ max M1 0 + (1 + δ_dom) * max M2 0 := by
            exact add_le_add ((hM1 _ hcb).trans (le_max_left _ _))
              (mul_le_mul hz_bd ((hM2 _ hcb).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
    have hW_bd : |(W t θ).re| ≤ (1 + δ_dom) * max M1 0 := by
      calc |(W t θ).re| ≤ ‖W t θ‖ := Complex.abs_re_le_norm _
        _ = ‖z t θ‖ * ‖deriv h (z t θ)‖ := norm_mul _ _
        _ ≤ (1 + δ_dom) * max M1 0 := mul_le_mul hz_bd ((hM1 _ hcb).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    have hre1 : |(deriv h (z t θ) * Complex.exp (Complex.I * θ)).re| ≤ max M1 0 := by
      calc |(deriv h (z t θ) * Complex.exp (Complex.I * θ)).re|
          ≤ ‖deriv h (z t θ) * Complex.exp (Complex.I * θ)‖ := Complex.abs_re_le_norm _
        _ = ‖deriv h (z t θ)‖ := by
            rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ max M1 0 := (hM1 _ hcb).trans (le_max_left _ _)
    dsimp only [G']
    rw [Real.norm_eq_abs, abs_mul]
    have hfact : ((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re * F t θ +
        (W t θ).re * (α * (deriv h (z t θ) * Complex.exp (Complex.I * θ)).re * F t θ) =
        (((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re +
          (W t θ).re * (α * (deriv h (z t θ) * Complex.exp (Complex.I * θ)).re)) * F t θ := by ring
    rw [hfact, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsum_bd : |((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re +
        (W t θ).re * (α * (deriv h (z t θ) * Complex.exp (Complex.I * θ)).re)| ≤
        (max M1 0 + (1 + δ_dom) * max M2 0) + (1 + δ_dom) * max M1 0 * (|α| * max M1 0) := by
      calc |((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re +
              (W t θ).re * (α * (deriv h (z t θ) * Complex.exp (Complex.I * θ)).re)|
          ≤ |((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re| +
            |(W t θ).re| * (|α| * |(deriv h (z t θ) * Complex.exp (Complex.I * θ)).re|) := by
              have h := abs_add_le
                ((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re
                ((W t θ).re * (α * (deriv h (z t θ) * Complex.exp (Complex.I * θ)).re))
              rwa [abs_mul, abs_mul] at h
        _ ≤ (max M1 0 + (1 + δ_dom) * max M2 0) + (1 + δ_dom) * max M1 0 * (|α| * max M1 0) := by
            exact add_le_add hterm1 (mul_le_mul hW_bd (mul_le_mul_of_nonneg_left hre1 (abs_nonneg _))
              (by positivity) (by positivity))
    calc |α| * (|((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re +
            (W t θ).re * (α * (deriv h (z t θ) * Complex.exp (Complex.I * θ)).re)| * F t θ)
        ≤ |α| * (((max M1 0 + (1 + δ_dom) * max M2 0) + (1 + δ_dom) * max M1 0 * (|α| * max M1 0)) *
            Real.exp (|α| * max M0 0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsum_bd hF_bd (Real.exp_pos _).le (by positivity)) (abs_nonneg _)
      _ = |α| * ((max M1 0 + (1 + δ_dom) * max M2 0) + (1 + δ_dom) * max M1 0 * (|α| * max M1 0)) *
          Real.exp (|α| * max M0 0) := by ring
  · filter_upwards with θ _ t ht
    have hz_in : z t θ ∈ Metric.ball (0 : ℂ) R_dom := hcb_sub (hmem_cb t ht θ)
    have hdh : HasDerivAt h (deriv h (z t θ)) (z t θ) :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hz_in)).hasDerivAt
    have hdh1 : HasDerivAt (deriv h) (deriv (deriv h) (z t θ)) (z t θ) :=
      (hh1.differentiableAt (Metric.isOpen_ball.mem_nhds hz_in)).hasDerivAt
    have hd_z : HasDerivAt (fun s => z s θ) (Complex.exp (Complex.I * θ)) t := hdz_t t θ
    have hd_h : HasDerivAt (fun s => h (z s θ)) (deriv h (z t θ) * Complex.exp (Complex.I * θ)) t := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hdh.scomp t hd_z
    have hd_h1 : HasDerivAt (fun s => deriv h (z s θ)) (deriv (deriv h) (z t θ) * Complex.exp (Complex.I * θ)) t := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hdh1.scomp t hd_z
    have hd_W : HasDerivAt (fun s => W s θ)
        ((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)) t :=
      (hd_z.mul hd_h1).congr_deriv (by ring)
    have hd_Wre : HasDerivAt (fun s => (W s θ).re)
        ((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_W
    have hd_F : HasDerivAt (fun s => F s θ)
        (α * (deriv h (z t θ) * Complex.exp (Complex.I * θ)).re * F t θ) t := by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_h
      simpa [F, mul_comm, mul_assoc, mul_left_comm] using (hre.const_mul α).exp
    have hd_G : HasDerivAt (fun s => G s θ)
        (α * (((deriv h (z t θ) + z t θ * deriv (deriv h) (z t θ)) * Complex.exp (Complex.I * θ)).re * F t θ +
          (W t θ).re * (α * (deriv h (z t θ) * Complex.exp (Complex.I * θ)).re * F t θ))) t :=
      ((hd_Wre.const_mul α).mul hd_F).congr_deriv (by ring)
    exact hd_G

set_option maxHeartbeats 4000000 in
/-- **Makarov MGF bound:** For any univalent `φ : ball 0 1 → ℂ`, any `0 ≤ r₁ < r₂ < 1`, and any `α ∈ ℝ`,
`(2π)⁻¹ ∫₀^{2π} (‖φ'(r₂ e^{iθ})‖ / ‖φ'(r₁ e^{iθ})‖)^α dθ ≤ exp (1200 * α² * (1 + log ((1 - r₁) / (1 - r₂))))`. -/
theorem makarov_mgf_bound {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn φ (Metric.ball 0 1)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr12 : r₁ < r₂) (hr₂ : r₂ < 1)
    (α : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (α * Real.log (‖deriv φ ((r₂ : ℂ) * Complex.exp (Complex.I * θ))‖ /
          ‖deriv φ ((r₁ : ℂ) * Complex.exp (Complex.I * θ))‖)) ≤
      Real.exp (1200 * α ^ 2 * (1 + Real.log ((1 - r₁) / (1 - r₂)))) := by
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁ hr12
  obtain ⟨g, hg_diff, _, hg_re, hg_bloch, hg_d2⟩ := exists_log_deriv_bloch hφ hinj
  let h : ℂ → ℂ := fun z => g ((r₂ : ℂ) * z) - g ((r₁ : ℂ) * z)
  have hR_gt : 1 < 1 / r₂ := (one_lt_div hr₂_pos).mpr hr₂
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 (1 / r₂)) := by
    intro z hz
    have hz_norm : ‖z‖ < 1 / r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz2 : (r₂ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr₂_pos]
      exact (lt_div_iff₀' hr₂_pos).mp hz_norm
    have hz1 : (r₁ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr₁]
      calc r₁ * ‖z‖ ≤ r₂ * ‖z‖ := mul_le_mul_of_nonneg_right hr12.le (norm_nonneg z)
        _ < 1 := (lt_div_iff₀' hr₂_pos).mp hz_norm
    have hd2 : DifferentiableAt ℂ (fun w => g ((r₂ : ℂ) * w)) z :=
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz2)).comp z
        ((differentiableAt_id).const_mul (r₂ : ℂ))
    have hd1 : DifferentiableAt ℂ (fun w => g ((r₁ : ℂ) * w)) z :=
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz1)).comp z
        ((differentiableAt_id).const_mul (r₁ : ℂ))
    exact (hd2.sub hd1).differentiableWithinAt
  have hh_re_eq : ∀ θ : ℝ, (h ((1 : ℝ) * Complex.exp (Complex.I * θ))).re =
      Real.log (‖deriv φ ((r₂ : ℂ) * Complex.exp (Complex.I * θ))‖ /
        ‖deriv φ ((r₁ : ℂ) * Complex.exp (Complex.I * θ))‖) := by
    intro θ
    have hz2 : (r₂ : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr₂_pos, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr₂
    have hz1 : (r₁ : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr₁, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
    have hne2 : ‖deriv φ ((r₂ : ℂ) * Complex.exp (Complex.I * θ))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj hz2)
    have hne1 : ‖deriv φ ((r₁ : ℂ) * Complex.exp (Complex.I * θ))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj hz1)
    simp only [h, Complex.ofReal_one, one_mul, Complex.sub_re, hg_re _ hz2, hg_re _ hz1,
      Real.log_div hne2 hne1]
  -- Pointwise derivative bound `‖deriv h (ρ e^{iθ})‖ ≤ B ρ` for `ρ ∈ [0, 1]`
  let B : ℝ → ℝ := fun ρ => min (12 / (1 - r₂ * ρ)) (30 * (r₂ - r₁) / (1 - r₂ * ρ) ^ 2)
  have hB_nn : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ B ρ := fun ρ hρ => by
    have h1mr : 0 < 1 - r₂ * ρ := by nlinarith [hρ.1, hρ.2]
    exact le_min (by positivity) (by positivity)
  have hB_cont : ContinuousOn B (Set.Icc 0 1) := by
    have hne : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 1 - r₂ * ρ ≠ 0 := fun ρ hρ => by nlinarith [hρ.1, hρ.2]
    have hc1 : ContinuousOn (fun ρ : ℝ => 12 / (1 - r₂ * ρ)) (Set.Icc 0 1) :=
      continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) hne
    have hc2 : ContinuousOn (fun ρ : ℝ => 30 * (r₂ - r₁) / (1 - r₂ * ρ) ^ 2) (Set.Icc 0 1) :=
      continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
        fun ρ hρ => pow_ne_zero 2 (hne ρ hρ)
    exact fun ρ hρ => (hc1 ρ hρ).min (hc2 ρ hρ)
  have hh'_bd : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ,
      ‖deriv h ((ρ : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ B ρ := by
    intro ρ hρ θ
    set z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * θ)
    have hz_norm : ‖z‖ = ρ := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1mr : 0 < 1 - r₂ * ρ := by nlinarith [hρ.1, hρ.2]
    have hder_eq : deriv h z = (r₂ : ℂ) * deriv g ((r₂ : ℂ) * z) - (r₁ : ℂ) * deriv g ((r₁ : ℂ) * z) := by
      have hz2 : (r₂ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr₂_pos, hz_norm]; nlinarith [hρ.2]
      have hz1 : (r₁ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr₁, hz_norm]; nlinarith [hρ.2]
      have hd2 : HasDerivAt (fun w => g ((r₂ : ℂ) * w)) (deriv g ((r₂ : ℂ) * z) * (r₂ : ℂ)) z :=
        (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz2)).hasDerivAt.comp z
          (by simpa using (hasDerivAt_id z).const_mul (r₂ : ℂ))
      have hd1 : HasDerivAt (fun w => g ((r₁ : ℂ) * w)) (deriv g ((r₁ : ℂ) * z) * (r₁ : ℂ)) z :=
        (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz1)).hasDerivAt.comp z
          (by simpa using (hasDerivAt_id z).const_mul (r₁ : ℂ))
      have hd_h : HasDerivAt h (deriv g ((r₂ : ℂ) * z) * (r₂ : ℂ) - deriv g ((r₁ : ℂ) * z) * (r₁ : ℂ)) z :=
        hd2.sub hd1
      rw [hd_h.deriv]; ring
    rw [hder_eq]
    refine le_min ?_ ?_
    · -- Bound 1: triangle inequality + Bloch bound
      have hz2 : (r₂ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr₂_pos, hz_norm]; nlinarith [hρ.2]
      have hz1 : (r₁ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr₁, hz_norm]; nlinarith [hρ.2]
      have h2 := hg_bloch _ hz2
      have h1 := hg_bloch _ hz1
      have hn2 : ‖(r₂ : ℂ) * z‖ = r₂ * ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂_pos, hz_norm]
      have hn1 : ‖(r₁ : ℂ) * z‖ = r₁ * ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₁, hz_norm]
      rw [hn2] at h2; rw [hn1] at h1
      have h1m2 : 1 - r₂ * ρ ≤ 1 - (r₂ * ρ) ^ 2 := by
        have h2a : 0 ≤ r₂ * ρ := mul_nonneg hr₂_pos.le hρ.1
        have h2b : r₂ * ρ ≤ 1 := by nlinarith [hρ.1, hρ.2, hr₂]
        nlinarith
      have h1m1 : 1 - r₂ * ρ ≤ 1 - (r₁ * ρ) ^ 2 := by
        have h1a : 0 ≤ r₁ * ρ := mul_nonneg hr₁ hρ.1
        have h1b : r₁ * ρ ≤ r₂ * ρ := mul_le_mul_of_nonneg_right hr12.le hρ.1
        have h2b : r₂ * ρ ≤ 1 := by nlinarith [hρ.1, hρ.2, hr₂]
        nlinarith
      calc ‖(r₂ : ℂ) * deriv g ((r₂ : ℂ) * z) - (r₁ : ℂ) * deriv g ((r₁ : ℂ) * z)‖
          ≤ ‖(r₂ : ℂ) * deriv g ((r₂ : ℂ) * z)‖ + ‖(r₁ : ℂ) * deriv g ((r₁ : ℂ) * z)‖ := norm_sub_le _ _
        _ = r₂ * ‖deriv g ((r₂ : ℂ) * z)‖ + r₁ * ‖deriv g ((r₁ : ℂ) * z)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos hr₂_pos, abs_of_nonneg hr₁]
        _ ≤ 1 * (6 / (1 - r₂ * ρ)) + 1 * (6 / (1 - r₂ * ρ)) := by
            exact add_le_add (mul_le_mul hr₂.le (h2.trans (div_le_div_of_nonneg_left (by norm_num) h1mr h1m2)) (norm_nonneg _) zero_le_one)
              (mul_le_mul (hr12.le.trans hr₂.le) (h1.trans (div_le_div_of_nonneg_left (by norm_num) h1mr h1m1)) (norm_nonneg _) zero_le_one)
        _ = 12 / (1 - r₂ * ρ) := by ring
    · -- Bound 2: MVT on `t ↦ (t : ℂ) * deriv g ((t : ℂ) * z)` for `t ∈ [r₁, r₂]`
      let q : ℝ → ℂ := fun t => (t : ℂ) * deriv g ((t : ℂ) * z)
      have hq_deriv : ∀ t ∈ Set.Icc r₁ r₂,
          HasDerivAt q (deriv g ((t : ℂ) * z) + (t : ℂ) * (deriv (deriv g) ((t : ℂ) * z) * z)) t := by
        intro t ht
        have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hr₁.trans ht.1), hz_norm]; nlinarith [ht.2, hρ.1, hρ.2]
        have hd1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have hd2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by simpa using hd1.mul_const z
        have hd3 : HasDerivAt (fun s : ℝ => deriv g ((s : ℂ) * z)) (deriv (deriv g) ((t : ℂ) * z) * z) t := by
          have hg1 := ((hg_diff.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds htz)).hasDerivAt
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using hg1.scomp t hd2
        exact (hd1.mul hd3).congr_deriv (by ring)
      have hq_bd : ∀ t ∈ Set.Icc r₁ r₂,
          ‖deriv g ((t : ℂ) * z) + (t : ℂ) * (deriv (deriv g) ((t : ℂ) * z) * z)‖ ≤ 30 / (1 - r₂ * ρ) ^ 2 := by
        intro t ht
        have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hr₁.trans ht.1), hz_norm]; nlinarith [ht.2, hρ.1, hρ.2]
        have hnt : ‖(t : ℂ) * z‖ = t * ρ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr₁.trans ht.1), hz_norm]
        have h1mt : 1 - r₂ * ρ ≤ 1 - t * ρ := by nlinarith [ht.2, hρ.1]
        have h1mt2 : (1 - r₂ * ρ) ^ 2 ≤ (1 - t * ρ) ^ 2 := by nlinarith
        have h1mt_sq : 1 - r₂ * ρ ≤ 1 - (t * ρ) ^ 2 := by
          have hta : 0 ≤ t * ρ := mul_nonneg (hr₁.trans ht.1) hρ.1
          have htb : t * ρ ≤ r₂ * ρ := mul_le_mul_of_nonneg_right ht.2 hρ.1
          have h2b : r₂ * ρ ≤ 1 := by nlinarith [hρ.1, hρ.2, hr₂]
          nlinarith
        have hb1 : ‖deriv g ((t : ℂ) * z)‖ ≤ 6 / (1 - r₂ * ρ) ^ 2 := by
          have := hg_bloch _ htz; rw [hnt] at this
          have hle1 : 6 / (1 - (t * ρ) ^ 2) ≤ 6 / (1 - r₂ * ρ) :=
            div_le_div_of_nonneg_left (by norm_num) h1mr h1mt_sq
          have hle2 : 6 / (1 - r₂ * ρ) ≤ 6 / (1 - r₂ * ρ) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h1mr) (by nlinarith [hρ.1])
          linarith
        have hb2 : ‖(t : ℂ) * (deriv (deriv g) ((t : ℂ) * z) * z)‖ ≤ 24 / (1 - r₂ * ρ) ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr₁.trans ht.1), hz_norm]
          have := hg_d2 _ htz; rw [hnt] at this
          have hle1 : ‖deriv (deriv g) ((t : ℂ) * z)‖ ≤ 24 / (1 - r₂ * ρ) ^ 2 :=
            this.trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h1mr) h1mt2)
          have htr : t * ρ ≤ 1 := by nlinarith [ht.2, hρ.1, hρ.2]
          calc t * (‖deriv (deriv g) ((t : ℂ) * z)‖ * ρ) = (t * ρ) * ‖deriv (deriv g) ((t : ℂ) * z)‖ := by ring
            _ ≤ 1 * (24 / (1 - r₂ * ρ) ^ 2) := mul_le_mul htr hle1 (norm_nonneg _) zero_le_one
            _ = 24 / (1 - r₂ * ρ) ^ 2 := one_mul _
        calc ‖deriv g ((t : ℂ) * z) + (t : ℂ) * (deriv (deriv g) ((t : ℂ) * z) * z)‖
            ≤ ‖deriv g ((t : ℂ) * z)‖ + ‖(t : ℂ) * (deriv (deriv g) ((t : ℂ) * z) * z)‖ := norm_add_le _ _
          _ ≤ 6 / (1 - r₂ * ρ) ^ 2 + 24 / (1 - r₂ * ρ) ^ 2 := add_le_add hb1 hb2
          _ = 30 / (1 - r₂ * ρ) ^ 2 := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q)
        (f' := fun t => deriv g ((t : ℂ) * z) + (t : ℂ) * (deriv (deriv g) ((t : ℂ) * z) * z))
        (C := 30 / (1 - r₂ * ρ) ^ 2)
        (fun t ht => (hq_deriv t ht).hasDerivWithinAt) hq_bd (convex_Icc r₁ r₂)
        ⟨le_rfl, hr12.le⟩ ⟨hr12.le, le_rfl⟩
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr12)] at hmvt
      dsimp only [q] at hmvt
      linarith [show 30 / (1 - r₂ * ρ) ^ 2 * (r₂ - r₁) = 30 * (r₂ - r₁) / (1 - r₂ * ρ) ^ 2 by ring]
  -- Apply `polar_mgf_ode` and Gronwall!
  obtain ⟨hM_der, hMM'_der⟩ := polar_mgf_ode hR_gt hh_diff α
  let M : ℝ → ℝ := fun ρ =>
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (α * (h ((ρ : ℂ) * Complex.exp (Complex.I * θ))).re)
  let M' : ℝ → ℝ := fun ρ =>
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      α * (deriv h ((ρ : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)).re *
        Real.exp (α * (h ((ρ : ℂ) * Complex.exp (Complex.I * θ))).re)
  have hM_pos : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < M ρ := fun ρ hρ => by
    have hcont : ContinuousOn (fun θ : ℝ => Real.exp (α * (h ((ρ : ℂ) * Complex.exp (Complex.I * θ))).re))
        (Set.Icc 0 (2 * Real.pi)) := by
      have hz_c : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp (Complex.I * θ)) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      refine (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
        (hh_diff.continuousOn.comp_continuous hz_c fun θ => by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hρ.1, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hρ.2.trans_lt hR_gt)))).continuousOn
    have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (α * (h ((ρ : ℂ) * Complex.exp (Complex.I * θ))).re) :=
      intervalIntegral.integral_pos (by positivity) hcont (fun _ _ => (Real.exp_pos _).le)
        ⟨0, ⟨le_rfl, by positivity⟩, Real.exp_pos _⟩
    exact mul_pos (inv_pos.mpr (by positivity)) hint_pos
  have hM0 : M 0 = 1 := by
    dsimp only [M, h]
    simp only [Complex.ofReal_zero, zero_mul, sub_self, Complex.zero_re, mul_zero, Real.exp_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity)
  -- `M` is monotone on `[0, 1]` because `(t * M' t)' ≥ 0` so `t * M' t ≥ 0` so `M' t ≥ 0` for `t ∈ (0, 1]`!
  have hMM'_nonneg : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ * M' ρ := by
    intro ρ hρ
    let G_rhs : ℝ → ℝ := fun t => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      α ^ 2 * t * ‖deriv h ((t : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 *
        Real.exp (α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re)
    have hG_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G_rhs t := fun t ht => by
      refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
      exact intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg α) ht.1) (sq_nonneg _)) (Real.exp_pos _).le
    have hmono : MonotoneOn (fun t => t * M' t) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hMM'_der t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hMM'_der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hMM'_der t (interior_subset ht)).deriv]; exact hG_nn t (interior_subset ht))
    simpa using hmono ⟨le_rfl, zero_le_one⟩ hρ hρ.1
  have hM_mono : MonotoneOn M (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hM_der t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hM_der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hM_der t (interior_subset ht)).deriv]
        have ht_pos : 0 < t := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht).1
        have hnn := hMM'_nonneg t (interior_subset ht)
        exact nonneg_of_mul_nonneg_right hnn ht_pos)
  -- Define `J(ρ) := ∫ t in 0..ρ, t * B t ^ 2` and show `ρ * M' ρ ≤ α² * M ρ * J ρ`!
  let J : ℝ → ℝ := fun ρ => ∫ t in (0 : ℝ)..ρ, t * B t ^ 2
  have hJ_deriv : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt J (ρ * B ρ ^ 2) ρ := by
    intro ρ hρ
    have hcont_tB : ContinuousOn (fun t : ℝ => t * B t ^ 2) (Set.Icc 0 1) :=
      continuousOn_id.mul (hB_cont.pow 2)
    have hint : IntervalIntegrable (fun t : ℝ => t * B t ^ 2) volume 0 ρ :=
      (hcont_tB.mono (by rw [Set.uIcc_of_le hρ.1]; exact Set.Icc_subset_Icc_right hρ.2)).intervalIntegrable
    -- Extend `t * B t ^ 2` continuously on `(-δ, 1 + δ)`? Easier: just check `J(ρ) - J(0) ≥ (ρ * M' ρ) / (α² M ρ)` via `monotoneOn_of_deriv_nonneg`?
    -- Actually `hasDerivAt` at interior `(0, 1)` suffices for `monotoneOn_of_deriv_nonneg`!!
    -- Wait: `hB_cont` is continuous on `(-∞, 1/r₂)`, so `ContinuousAt (fun t => t * B t ^ 2) ρ` holds for ALL `ρ ∈ [0, 1]`!
    have hcont_at : ContinuousAt (fun t : ℝ => t * B t ^ 2) ρ := by
      have hne : 1 - r₂ * ρ ≠ 0 := by nlinarith [hρ.1, hρ.2]
      have hc1 : ContinuousAt (fun t : ℝ => 12 / (1 - r₂ * t)) ρ :=
        continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hne
      have hc2 : ContinuousAt (fun t : ℝ => 30 * (r₂ - r₁) / (1 - r₂ * t) ^ 2) ρ :=
        continuousAt_const.div ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2) (pow_ne_zero 2 hne)
      exact continuousAt_id.mul ((hc1.min hc2).pow 2)
    have hsm : StronglyMeasurableAtFilter (fun t : ℝ => t * B t ^ 2) (𝓝 ρ) volume := by
      have hBm : Measurable B :=
        (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))).min
          (measurable_const.div ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const 2))
      exact (measurable_id.mul (hBm.pow_const 2)).stronglyMeasurable.stronglyMeasurableAtFilter
    exact intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
  have hrhoM'_le : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ρ * M' ρ ≤ α ^ 2 * M ρ * J ρ := by
    intro ρ hρ
    let f_diff : ℝ → ℝ := fun t => α ^ 2 * M ρ * J t - t * M' t
    have hmono_diff : MonotoneOn f_diff (Set.Icc 0 ρ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ)
        (fun t ht => ((hJ_deriv t ⟨ht.1, ht.2.trans hρ.2⟩).const_mul (α ^ 2 * M ρ) |>.sub
          (hMM'_der t ⟨ht.1, ht.2.trans hρ.2⟩)).continuousAt.continuousWithinAt)
        (fun t ht => ((hJ_deriv t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hρ.2⟩).const_mul (α ^ 2 * M ρ) |>.sub
          (hMM'_der t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hρ.2⟩)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(interior_subset ht).1, (interior_subset ht).2.trans hρ.2⟩
      have hfd_t : HasDerivAt f_diff (α ^ 2 * M ρ * (t * B t ^ 2) -
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            α ^ 2 * t * ‖deriv h ((t : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 *
              Real.exp (α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re)) t :=
        ((hJ_deriv t ht01).const_mul (α ^ 2 * M ρ)).sub (hMM'_der t ht01)
      rw [hfd_t.deriv]
      have hMt_le : M t ≤ M ρ := hM_mono ht01 hρ (interior_subset ht).2
      have hint_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          α ^ 2 * t * ‖deriv h ((t : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 *
            Real.exp (α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re) ≤
          α ^ 2 * t * B t ^ 2 * M t := by
        have hrew : α ^ 2 * t * B t ^ 2 * M t = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            α ^ 2 * t * B t ^ 2 * Real.exp (α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re) := by
          dsimp only [M]; rw [intervalIntegral.integral_const_mul]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
        have hz_c : Continuous (fun θ : ℝ => (t : ℂ) * Complex.exp (Complex.I * θ)) :=
          continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        have hsub_t : ∀ θ : ℝ, (t : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.ball (0 : ℂ) (1 / r₂) := fun θ => by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ht01.1, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact ht01.2.trans_lt hR_gt
        have hci1 : IntervalIntegrable (fun θ : ℝ => α ^ 2 * t * ‖deriv h ((t : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 *
            Real.exp (α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re)) volume 0 (2 * Real.pi) :=
          (((continuous_const.mul (((hh_diff.deriv Metric.isOpen_ball).continuousOn.comp_continuous hz_c hsub_t).norm.pow 2)).mul
            (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
              (hh_diff.continuousOn.comp_continuous hz_c hsub_t)))))).intervalIntegrable _ _
        have hci2 : IntervalIntegrable (fun θ : ℝ => α ^ 2 * t * B t ^ 2 *
            Real.exp (α * (h ((t : ℂ) * Complex.exp (Complex.I * θ))).re)) volume 0 (2 * Real.pi) :=
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
            (hh_diff.continuousOn.comp_continuous hz_c hsub_t))))).intervalIntegrable _ _
        refine intervalIntegral.integral_mono_on (by positivity) hci1 hci2 fun θ _ => ?_
        have hsq : ‖deriv h ((t : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 ≤ B t ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hh'_bd t ht01 θ) 2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg α) ht01.1))
          (Real.exp_pos _).le
      have hMt_mul : α ^ 2 * t * B t ^ 2 * M t ≤ α ^ 2 * M ρ * (t * B t ^ 2) := by
        have : α ^ 2 * M ρ * (t * B t ^ 2) = α ^ 2 * t * B t ^ 2 * M ρ := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hMt_le (mul_nonneg (mul_nonneg (sq_nonneg α) ht01.1) (sq_nonneg _))
      linarith
    have h0 := hmono_diff ⟨le_rfl, hρ.1⟩ ⟨hρ.1, le_rfl⟩ hρ.1
    simp only [f_diff, J, intervalIntegral.integral_same, mul_zero, zero_mul, sub_self] at h0
    linarith
  -- Now integrate `M'(ρ) / M(ρ) ≤ α² * J(ρ) / ρ` on `[ε, 1]` and integrate by parts!
  have hlogM_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.log (M 1) - Real.log (M ε) ≤
        α ^ 2 * (-J ε * Real.log ε + ∫ t in ε..1, (1 - r₂ * t) * B t ^ 2) := by
    intro ε hε hε1
    -- Define `L(ρ) := α² * (J ρ * Real.log ρ - ∫ t in ε..ρ, (1 - r₂ * t) * B t ^ 2)`?
    -- Even simpler: direct `monotoneOn_of_deriv_nonneg` on
    -- `Ψ(ρ) := α² * (J ρ * Real.log ρ + ∫ t in ε..ρ, (1 - r₂ * t) * B t ^ 2) - Real.log (M ρ)`?
    -- Wait: check derivative of `J ρ * Real.log ρ + ∫ t in ε..ρ, (1 - r₂ * t) * B t ^ 2`!
    -- `d/dρ (J ρ * log ρ) = (ρ B ρ²) log ρ + J ρ / ρ = -(ρ log(1/ρ)) B ρ² + J ρ / ρ`!
    -- Since `ρ log(1/ρ) ≤ 1 - ρ ≤ 1 - r₂ ρ`, we get:
    -- `d/dρ (J ρ * log ρ + ∫_ε^ρ (1 - r₂ t) B t² dt) = J ρ / ρ + ((1 - r₂ ρ) - ρ log(1/ρ)) B ρ² ≥ J ρ / ρ`!!
    -- OH!! THAT IS EVEN SHORTER THAN INTEGRATION BY PARTS — LITERALLY `monotoneOn_of_deriv_nonneg` IN 10 LINES!!
    let Ψ : ℝ → ℝ := fun ρ =>
      α ^ 2 * (J ρ * Real.log ρ + ∫ t in ε..ρ, (1 - r₂ * t) * B t ^ 2) - Real.log (M ρ)
    have hcont_1mr : ContinuousOn (fun t : ℝ => (1 - r₂ * t) * B t ^ 2) (Set.Icc 0 1) :=
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul (hB_cont.pow 2)
    have hΨ_deriv : ∀ ρ ∈ Set.Icc ε 1,
        HasDerivAt Ψ (α ^ 2 * (J ρ / ρ + ((1 - r₂ * ρ) + ρ * Real.log ρ) * B ρ ^ 2) - M' ρ / M ρ) ρ := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := hε.trans_le hρ.1
      have hρ01 : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ_pos.le, hρ.2⟩
      have hd1 : HasDerivAt (fun t => J t * Real.log t) (ρ * B ρ ^ 2 * Real.log ρ + J ρ * ρ⁻¹) ρ :=
        (hJ_deriv ρ hρ01).mul (Real.hasDerivAt_log hρ_pos.ne')
      have hd2 : HasDerivAt (fun t => ∫ s in ε..t, (1 - r₂ * s) * B s ^ 2) ((1 - r₂ * ρ) * B ρ ^ 2) ρ := by
        have hint : IntervalIntegrable (fun s : ℝ => (1 - r₂ * s) * B s ^ 2) volume ε ρ :=
          (hcont_1mr.mono (by rw [Set.uIcc_of_le hρ.1]; exact Set.Icc_subset_Icc hε.le hρ.2)).intervalIntegrable
        have hcont_at : ContinuousAt (fun s : ℝ => (1 - r₂ * s) * B s ^ 2) ρ := by
          have hne : 1 - r₂ * ρ ≠ 0 := by nlinarith [hρ01.1, hρ01.2]
          have hc1 : ContinuousAt (fun t : ℝ => 12 / (1 - r₂ * t)) ρ :=
            continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hne
          have hc2 : ContinuousAt (fun t : ℝ => 30 * (r₂ - r₁) / (1 - r₂ * t) ^ 2) ρ :=
            continuousAt_const.div ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2) (pow_ne_zero 2 hne)
          exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul ((hc1.min hc2).pow 2)
        have hsm : StronglyMeasurableAtFilter (fun s : ℝ => (1 - r₂ * s) * B s ^ 2) (𝓝 ρ) volume := by
          have hBm : Measurable B :=
            (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))).min
              (measurable_const.div ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const 2))
          exact ((measurable_const.sub (measurable_const.mul measurable_id)).mul
            (hBm.pow_const 2)).stronglyMeasurable.stronglyMeasurableAtFilter
        exact intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
      have hd3 : HasDerivAt (fun t => Real.log (M t)) (M' ρ / M ρ) ρ :=
        (hM_der ρ hρ01).log (hM_pos ρ hρ01).ne'
      have htot := ((hd1.add hd2).const_mul (α ^ 2)).sub hd3
      refine htot.congr_deriv ?_
      rw [div_eq_mul_inv]; ring
    have hΨ_mono : MonotoneOn Ψ (Set.Icc ε 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ε 1)
        (fun ρ hρ => (hΨ_deriv ρ hρ).continuousAt.continuousWithinAt)
        (fun ρ hρ => (hΨ_deriv ρ (interior_subset hρ)).differentiableAt.differentiableWithinAt)
        (fun ρ hρ => ?_)
      have hρm := interior_subset hρ
      have hρ_pos : 0 < ρ := hε.trans_le hρm.1
      have hρ01 : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ_pos.le, hρm.2⟩
      rw [(hΨ_deriv ρ hρm).deriv]
      have hlog_ineq : 0 ≤ (1 - r₂ * ρ) + ρ * Real.log ρ := by
        have h1 : Real.log ρ⁻¹ ≤ ρ⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hρ_pos)
        rw [Real.log_inv] at h1
        have h2 : -(ρ * Real.log ρ) ≤ 1 - ρ := by
          have := mul_le_mul_of_nonneg_left h1 hρ_pos.le
          have hrew : ρ * (ρ⁻¹ - 1) = 1 - ρ := by field_simp [hρ_pos.ne']
          linarith
        nlinarith [hρm.2]
      have hM_div : M' ρ / M ρ ≤ α ^ 2 * (J ρ / ρ) := by
        rw [div_le_iff₀ (hM_pos ρ hρ01)]
        have h1 := hrhoM'_le ρ hρ01
        have h2 : M' ρ ≤ α ^ 2 * M ρ * J ρ / ρ := (le_div_iff₀ hρ_pos).mpr (by linarith)
        linarith [show α ^ 2 * (J ρ / ρ) * M ρ = α ^ 2 * M ρ * J ρ / ρ by ring]
      have hsq_nn : 0 ≤ α ^ 2 * (((1 - r₂ * ρ) + ρ * Real.log ρ) * B ρ ^ 2) :=
        mul_nonneg (sq_nonneg α) (mul_nonneg hlog_ineq (sq_nonneg _))
      linarith
    have hle := hΨ_mono ⟨le_rfl, hε1.le⟩ ⟨hε1.le, le_rfl⟩ hε1.le
    dsimp only [Ψ] at hle
    rw [Real.log_one, mul_zero, zero_add, intervalIntegral.integral_same, add_zero] at hle
    linarith
  -- Evaluate `∫₀¹ (1 - r₂ t) B(t)² dt ≤ 1200 * (1 + log ((1 - r₁) / (1 - r₂)))`!
  have hint_B_le : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ t in ε..1, (1 - r₂ * t) * B t ^ 2 ≤ 1200 * (1 + Real.log ((1 - r₁) / (1 - r₂))) := by
    intro ε hε hε1
    have hlog_nn : 0 ≤ Real.log ((1 - r₁) / (1 - r₂)) :=
      Real.log_nonneg ((one_le_div (sub_pos.mpr hr₂)).mpr (by linarith))
    have hcont_1mr : ContinuousOn (fun t : ℝ => (1 - r₂ * t) * B t ^ 2) (Set.Icc 0 1) :=
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul (hB_cont.pow 2)
    have hint_01 : ∫ t in ε..1, (1 - r₂ * t) * B t ^ 2 ≤ ∫ t in (0 : ℝ)..1, (1 - r₂ * t) * B t ^ 2 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_1mr.mono (by rw [Set.uIcc_of_le hε.le]; exact Set.Icc_subset_Icc_right hε1.le)).intervalIntegrable (μ := volume))
        ((hcont_1mr.mono (by rw [Set.uIcc_of_le hε1.le]; exact Set.Icc_subset_Icc_left hε.le)).intervalIntegrable (μ := volume))
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..ε, (1 - r₂ * t) * B t ^ 2 :=
        intervalIntegral.integral_nonneg hε.le fun t ht =>
          mul_nonneg (by nlinarith [ht.1, ht.2, hε1, hr₂, hr₂_pos]) (sq_nonneg _)
      linarith
    refine hint_01.trans ?_
    by_cases hr2_half : r₂ ≤ 1 / 2
    · -- Easy case: `1 - r₂ * t ≥ 1 / 2` on `[0, 1]`, so `(1 - r₂ t) B(t)² ≤ 144 / (1 - r₂ t) ≤ 288 ≤ 1200`!
      have hle : ∫ t in (0 : ℝ)..1, (1 - r₂ * t) * B t ^ 2 ≤ ∫ _ in (0 : ℝ)..1, (288 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_1mr.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun t ht => ?_
        have h1mr : 1 / 2 ≤ 1 - r₂ * t := by nlinarith [ht.1, ht.2]
        have hB1 : B t ≤ 12 / (1 - r₂ * t) := min_le_left _ _
        have hBsq : B t ^ 2 ≤ (12 / (1 - r₂ * t)) ^ 2 := pow_le_pow_left₀ (hB_nn t ht) hB1 2
        calc (1 - r₂ * t) * B t ^ 2 ≤ (1 - r₂ * t) * (12 / (1 - r₂ * t)) ^ 2 :=
              mul_le_mul_of_nonneg_left hBsq (by linarith)
          _ = 144 / (1 - r₂ * t) := by field_simp [(show 1 - r₂ * t ≠ 0 by linarith)]; ring
          _ ≤ 144 / (1 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1mr
          _ = 288 := by norm_num
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle
      linarith
    · push Not at hr2_half
      -- Split at `t₀ := min 1 (max 0 ((1 - (r₂ - r₁)) / r₂)) ∈ [0, 1]`!
      set t₀ : ℝ := min 1 (max 0 ((1 - (r₂ - r₁)) / r₂))
      have ht₀_nn : 0 ≤ t₀ := le_min zero_le_one (le_max_left _ _)
      have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_1mr.mono (by rw [Set.uIcc_of_le ht₀_nn]; exact Set.Icc_subset_Icc_right ht₀_le1)).intervalIntegrable (μ := volume))
        ((hcont_1mr.mono (by rw [Set.uIcc_of_le ht₀_le1]; exact Set.Icc_subset_Icc_left ht₀_nn)).intervalIntegrable (μ := volume))
      -- Part A: `∫_0^{t₀} (1 - r₂ t) B(t)² dt ≤ 900`
      have hPartA : ∫ t in (0 : ℝ)..t₀, (1 - r₂ * t) * B t ^ 2 ≤ 900 := by
        by_cases ht0 : t₀ = 0
        · rw [ht0, intervalIntegral.integral_same]; norm_num
        · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nn (Ne.symm ht0)
          have ht₀_le_frac : t₀ ≤ (1 - (r₂ - r₁)) / r₂ := by
            have hgt0 : 0 < (1 - (r₂ - r₁)) / r₂ := by
              by_contra hle; push Not at hle
              have : t₀ = 0 := by dsimp [t₀]; rw [max_eq_left hle, min_eq_right zero_le_one]
              exact ht0 this
            exact (min_le_right _ _).trans (max_eq_right hgt0.le).le
          have h1mt₀_ge : r₂ - r₁ ≤ 1 - r₂ * t₀ := by
            have h1 : r₂ * t₀ ≤ 1 - (r₂ - r₁) := (le_div_iff₀' hr₂_pos).mp ht₀_le_frac
            linarith
          have hcont_A : ContinuousOn (fun t : ℝ => 900 * (r₂ - r₁) ^ 2 / (1 - r₂ * t) ^ 3) (Set.Icc 0 t₀) :=
            continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 3)
              fun t ht => pow_ne_zero 3 (show 0 < 1 - r₂ * t by nlinarith [ht.1, ht.2, ht₀_le1, hr₂, hr₂_pos]).ne'
          have hleA : ∫ t in (0 : ℝ)..t₀, (1 - r₂ * t) * B t ^ 2 ≤
              ∫ t in (0 : ℝ)..t₀, 900 * (r₂ - r₁) ^ 2 / (1 - r₂ * t) ^ 3 := by
            refine intervalIntegral.integral_mono_on ht₀_nn
              ((hcont_1mr.mono (Set.Icc_subset_Icc_right ht₀_le1)).intervalIntegrable_of_Icc ht₀_nn)
              (hcont_A.intervalIntegrable_of_Icc ht₀_nn) fun t ht => ?_
            have h1mr : 0 < 1 - r₂ * t := by nlinarith [ht.1, ht.2, ht₀_le1]
            have hB2 : B t ≤ 30 * (r₂ - r₁) / (1 - r₂ * t) ^ 2 := min_le_right _ _
            have hBsq : B t ^ 2 ≤ (30 * (r₂ - r₁) / (1 - r₂ * t) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (hB_nn t ⟨ht.1, ht.2.trans ht₀_le1⟩) hB2 2
            calc (1 - r₂ * t) * B t ^ 2 ≤ (1 - r₂ * t) * (30 * (r₂ - r₁) / (1 - r₂ * t) ^ 2) ^ 2 :=
                  mul_le_mul_of_nonneg_left hBsq h1mr.le
              _ = 900 * (r₂ - r₁) ^ 2 / (1 - r₂ * t) ^ 3 := by field_simp [h1mr.ne']; ring
          have hftcA : ∫ t in (0 : ℝ)..t₀, 900 * (r₂ - r₁) ^ 2 / (1 - r₂ * t) ^ 3 =
              900 * (r₂ - r₁) ^ 2 / (2 * r₂) * (1 / (1 - r₂ * t₀) ^ 2 - 1) := by
            let FA : ℝ → ℝ := fun t => 900 * (r₂ - r₁) ^ 2 / (2 * r₂) * ((1 - r₂ * t) ^ 2)⁻¹
            have hFA_der : ∀ t ∈ Set.uIcc (0 : ℝ) t₀,
                HasDerivAt FA (900 * (r₂ - r₁) ^ 2 / (1 - r₂ * t) ^ 3) t := by
              intro t ht
              rw [Set.uIcc_of_le ht₀_nn] at ht
              have h1mr : 1 - r₂ * t ≠ 0 := by nlinarith [ht.1, ht.2, ht₀_le1, hr₂, hr₂_pos]
              have hd1 : HasDerivAt (fun s : ℝ => 1 - r₂ * s) (-r₂) t := by
                simpa using ((hasDerivAt_id t).const_mul r₂).const_sub 1
              have hd2 : HasDerivAt (fun s : ℝ => (1 - r₂ * s) ^ 2) (2 * (1 - r₂ * t) * (-r₂)) t :=
                (hd1.pow 2).congr_deriv (by ring)
              have hd3 : HasDerivAt FA (900 * (r₂ - r₁) ^ 2 / (2 * r₂) *
                  (-(2 * (1 - r₂ * t) * (-r₂)) / ((1 - r₂ * t) ^ 2) ^ 2)) t :=
                (hd2.inv (pow_ne_zero 2 h1mr)).const_mul (900 * (r₂ - r₁) ^ 2 / (2 * r₂))
              refine hd3.congr_deriv ?_
              field_simp [hr₂_pos.ne', h1mr]
            have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hFA_der
              (hcont_A.intervalIntegrable_of_Icc ht₀_nn)
            rw [hev]
            dsimp only [FA]; simp only [mul_zero, sub_zero, one_pow, inv_one, one_div]; ring
          rw [hftcA] at hleA
          have hsimp : 900 * (r₂ - r₁) ^ 2 / (2 * r₂) * (1 / (1 - r₂ * t₀) ^ 2 - 1) ≤ 900 := by
            have hsub_pos : 0 < r₂ - r₁ := sub_pos.mpr hr12
            have hinv_le : 1 / (1 - r₂ * t₀) ^ 2 ≤ 1 / (r₂ - r₁) ^ 2 :=
              one_div_le_one_div_of_le (sq_pos_of_pos hsub_pos) (pow_le_pow_left₀ hsub_pos.le h1mt₀_ge 2)
            have h1 : 1 / (1 - r₂ * t₀) ^ 2 - 1 ≤ 1 / (r₂ - r₁) ^ 2 := by linarith
            have h2 : 900 * (r₂ - r₁) ^ 2 / (2 * r₂) * (1 / (r₂ - r₁) ^ 2) = 450 / r₂ := by
              field_simp [hr₂_pos.ne', hsub_pos.ne']; ring
            have h3 : 450 / r₂ ≤ 900 := by rw [div_le_iff₀ hr₂_pos]; linarith
            calc 900 * (r₂ - r₁) ^ 2 / (2 * r₂) * (1 / (1 - r₂ * t₀) ^ 2 - 1)
                ≤ 900 * (r₂ - r₁) ^ 2 / (2 * r₂) * (1 / (r₂ - r₁) ^ 2) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 450 / r₂ := h2
              _ ≤ 900 := h3
          linarith
      -- Part B: `∫_{t₀}^1 (1 - r₂ t) B(t)² dt ≤ 288 * log ((1 - r₁) / (1 - r₂))`
      have hPartB : ∫ t in t₀..1, (1 - r₂ * t) * B t ^ 2 ≤ 288 * Real.log ((1 - r₁) / (1 - r₂)) := by
        by_cases ht1 : t₀ = 1
        · rw [ht1, intervalIntegral.integral_same]; positivity
        · have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_le1 ht1
          have ht₀_ge_frac : (1 - (r₂ - r₁)) / r₂ ≤ t₀ := by
            have hle1 : max 0 ((1 - (r₂ - r₁)) / r₂) ≤ 1 := by
              by_contra hgt; push Not at hgt
              exact ht1 (min_eq_left hgt.le)
            have heq : t₀ = max 0 ((1 - (r₂ - r₁)) / r₂) := min_eq_right hle1
            rw [heq]; exact le_max_right _ _
          have hcont_B : ContinuousOn (fun t : ℝ => 144 / (1 - r₂ * t)) (Set.Icc t₀ 1) :=
            continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
              fun t ht => (show 0 < 1 - r₂ * t by nlinarith [ht.1, ht.2, hr₂, hr₂_pos]).ne'
          have hleB : ∫ t in t₀..1, (1 - r₂ * t) * B t ^ 2 ≤ ∫ t in t₀..1, 144 / (1 - r₂ * t) := by
            refine intervalIntegral.integral_mono_on ht₀_le1
              ((hcont_1mr.mono (Set.Icc_subset_Icc_left ht₀_nn)).intervalIntegrable_of_Icc ht₀_le1)
              (hcont_B.intervalIntegrable_of_Icc ht₀_le1) fun t ht => ?_
            have h1mr : 0 < 1 - r₂ * t := by nlinarith [ht.1, ht.2]
            have hB1 : B t ≤ 12 / (1 - r₂ * t) := min_le_left _ _
            have hBsq : B t ^ 2 ≤ (12 / (1 - r₂ * t)) ^ 2 :=
              pow_le_pow_left₀ (hB_nn t ⟨ht₀_nn.trans ht.1, ht.2⟩) hB1 2
            calc (1 - r₂ * t) * B t ^ 2 ≤ (1 - r₂ * t) * (12 / (1 - r₂ * t)) ^ 2 :=
                  mul_le_mul_of_nonneg_left hBsq h1mr.le
              _ = 144 / (1 - r₂ * t) := by field_simp [h1mr.ne']; ring
          have hftcB : ∫ t in t₀..1, 144 / (1 - r₂ * t) =
              (144 / r₂) * Real.log ((1 - r₂ * t₀) / (1 - r₂)) := by
            let FB : ℝ → ℝ := fun t => -(144 / r₂) * Real.log (1 - r₂ * t)
            have hFB_der : ∀ t ∈ Set.uIcc t₀ 1, HasDerivAt FB (144 / (1 - r₂ * t)) t := by
              intro t ht
              rw [Set.uIcc_of_le ht₀_le1] at ht
              have h1mr : 1 - r₂ * t ≠ 0 := by nlinarith [ht.1, ht.2, hr₂, hr₂_pos]
              have hd1 : HasDerivAt (fun s : ℝ => 1 - r₂ * s) (-r₂) t := by
                simpa using ((hasDerivAt_id t).const_mul r₂).const_sub 1
              have hd2 := (hd1.log h1mr).const_mul (-(144 / r₂))
              refine hd2.congr_deriv ?_
              field_simp [hr₂_pos.ne', h1mr]
            have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hFB_der
              (hcont_B.intervalIntegrable_of_Icc ht₀_le1)
            rw [hev]
            dsimp only [FB]
            have h1mt₀_pos : 0 < 1 - r₂ * t₀ := by nlinarith
            rw [mul_one, Real.log_div h1mt₀_pos.ne' (sub_pos.mpr hr₂).ne']
            ring
          rw [hftcB] at hleB
          have h1mt₀_le : 1 - r₂ * t₀ ≤ 1 - r₁ := by
            have h2 : 1 - (r₂ - r₁) ≤ r₂ * t₀ := (div_le_iff₀' hr₂_pos).mp ht₀_ge_frac
            linarith
          have hlog_le : Real.log ((1 - r₂ * t₀) / (1 - r₂)) ≤ Real.log ((1 - r₁) / (1 - r₂)) :=
            Real.log_le_log (div_pos (by nlinarith) (sub_pos.mpr hr₂))
              (div_le_div_of_nonneg_right h1mt₀_le (sub_pos.mpr hr₂).le)
          have h144 : 144 / r₂ ≤ 288 := by rw [div_le_iff₀ hr₂_pos]; linarith
          have hlog0_nn : 0 ≤ Real.log ((1 - r₂ * t₀) / (1 - r₂)) :=
            Real.log_nonneg ((one_le_div (sub_pos.mpr hr₂)).mpr (by nlinarith))
          calc ∫ t in t₀..1, (1 - r₂ * t) * B t ^ 2
              ≤ (144 / r₂) * Real.log ((1 - r₂ * t₀) / (1 - r₂)) := hleB
            _ ≤ 288 * Real.log ((1 - r₁) / (1 - r₂)) :=
                mul_le_mul h144 hlog_le hlog0_nn (by norm_num)
      linarith
  -- Let `ε → 0⁺`: `log (M 1) ≤ 1200 * α² * (1 + log ((1 - r₁) / (1 - r₂)))`!
  have hlogM1 : Real.log (M 1) ≤ 1200 * α ^ 2 * (1 + Real.log ((1 - r₁) / (1 - r₂))) := by
    have hM_cont0 : ContinuousAt (fun ε => Real.log (M ε)) 0 :=
      (hM_der 0 ⟨le_rfl, zero_le_one⟩).continuousAt.log (by change M 0 ≠ 0; rw [hM0]; exact one_ne_zero)
    have hJlog_lim : Tendsto (fun ε : ℝ => -J ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have hB1_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * B t ^ 2 ≤ B 1 ^ 2 * t := fun t ht => by
        have hBmono : B t ≤ B 1 := by
          have h1 : 1 - r₂ * 1 ≤ 1 - r₂ * t := by nlinarith [ht.2, hr₂_pos]
          have h1pos : 0 < 1 - r₂ * 1 := by rw [mul_one]; exact sub_pos.mpr hr₂
          exact min_le_min (div_le_div_of_nonneg_left (by norm_num) h1pos h1)
            (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1pos) (by nlinarith))
        have hsq : B t ^ 2 ≤ B 1 ^ 2 := pow_le_pow_left₀ (hB_nn t ht) hBmono 2
        nlinarith [ht.1]
      refine squeeze_zero_norm' (a := fun ε => (B 1 ^ 2 / 2) * ε) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
        have hJ_nn : 0 ≤ J ε := intervalIntegral.integral_nonneg hε0.le fun t ht =>
          mul_nonneg ht.1 (sq_nonneg _)
        have hJ_le : J ε ≤ B 1 ^ 2 / 2 * ε ^ 2 := by
          have hcont_tB : ContinuousOn (fun t : ℝ => t * B t ^ 2) (Set.Icc 0 ε) :=
            continuousOn_id.mul ((hB_cont.mono (Set.Icc_subset_Icc_right hε1.le)).pow 2)
          have hle1 : J ε ≤ ∫ t in (0 : ℝ)..ε, B 1 ^ 2 * t :=
            intervalIntegral.integral_mono_on hε0.le (hcont_tB.intervalIntegrable_of_Icc hε0.le)
              (continuous_const.mul continuous_id |>.intervalIntegrable _ _) fun t ht =>
                hB1_bd t ⟨ht.1, ht.2.trans hε1.le⟩
          rw [intervalIntegral.integral_const_mul, integral_id] at hle1
          linarith [show B 1 ^ 2 * ((ε ^ 2 - 0 ^ 2) / 2) = B 1 ^ 2 / 2 * ε ^ 2 by ring]
        have hlog_neg : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1.le
        have hlog_lb : -Real.log ε ≤ 1 / ε := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)
          rw [Real.log_inv] at h1
          rw [one_div]; linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
        calc -J ε * Real.log ε = J ε * (-Real.log ε) := by ring
          _ ≤ (B 1 ^ 2 / 2 * ε ^ 2) * (1 / ε) :=
              mul_le_mul hJ_le hlog_lb (by linarith) (by positivity)
          _ = B 1 ^ 2 / 2 * ε := by field_simp [hε0.ne']
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul (B 1 ^ 2 / 2)
    have hRHS_lim : Tendsto (fun ε : ℝ => Real.log (M ε) + α ^ 2 * (-J ε * Real.log ε) +
        1200 * α ^ 2 * (1 + Real.log ((1 - r₁) / (1 - r₂)))) (𝓝[>] 0)
        (𝓝 (1200 * α ^ 2 * (1 + Real.log ((1 - r₁) / (1 - r₂))))) := by
      have h1 : Tendsto (fun ε => Real.log (M ε)) (𝓝[>] 0) (𝓝 0) := by
        have ht : Tendsto (fun ε => Real.log (M ε)) (𝓝[>] 0) (𝓝 (Real.log (M 0))) :=
          hM_cont0.tendsto.mono_left nhdsWithin_le_nhds
        rwa [hM0, Real.log_one] at ht
      have h2 := h1.add (hJlog_lim.const_mul (α ^ 2))
      rw [mul_zero, add_zero] at h2
      have h3 := h2.add (tendsto_const_nhds (x := 1200 * α ^ 2 * (1 + Real.log ((1 - r₁) / (1 - r₂)))))
      rwa [zero_add] at h3
    refine ge_of_tendsto hRHS_lim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have h1 := hlogM_eps ε hε0 hε1
    have h2 := hint_B_le ε hε0 hε1
    have h3 : α ^ 2 * ∫ t in ε..1, (1 - r₂ * t) * B t ^ 2 ≤
        1200 * α ^ 2 * (1 + Real.log ((1 - r₁) / (1 - r₂))) := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg α); linarith
    linarith
  have hM1_eq : M 1 = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (α * Real.log (‖deriv φ ((r₂ : ℂ) * Complex.exp (Complex.I * θ))‖ /
        ‖deriv φ ((r₁ : ℂ) * Complex.exp (Complex.I * θ))‖)) :=
    congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ => by rw [hh_re_eq θ])
  rw [← hM1_eq, ← Real.exp_log (hM_pos 1 ⟨zero_le_one, le_rfl⟩)]
  exact Real.exp_le_exp.mpr hlogM1

end

end Conjectures.BrownianBuriedPoints.LandingMakarovMGF
