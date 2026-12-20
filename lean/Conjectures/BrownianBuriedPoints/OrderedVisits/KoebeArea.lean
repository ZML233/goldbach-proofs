import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe

open MeasureTheory Set Topology Filter Metric Complex
open scoped ENNReal NNReal Real

noncomputable section

/-! ### Part A: Holomorphic bijections — open map, nonzero derivative, holomorphic inverse -/

lemma holo_isOpen_image {U W : Set ℂ} (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hinj : Set.InjOn g U) :
    IsOpen (g '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z₀, hz₀, rfl⟩
  have hAn : AnalyticAt ℂ g z₀ := hg.analyticAt (hU.mem_nhds (hWU hz₀))
  have hnotconst : ¬ (∀ᶠ z in 𝓝 z₀, g z = g z₀) := by
    intro hconst
    obtain ⟨r, hr, hbr⟩ := Metric.eventually_nhds_iff.mp (hconst.and (hW.mem_nhds hz₀))
    set z₁ : ℂ := z₀ + ((r / 2 : ℝ) : ℂ)
    have hz₁_dist : dist z₁ z₀ < r := by
      rw [dist_eq_norm, show z₁ - z₀ = ((r / 2 : ℝ) : ℂ) by dsimp [z₁]; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h1 := hbr hz₁_dist
    have hz₁_ne : z₁ ≠ z₀ := by
      intro heq
      have hre := congrArg Complex.re heq
      dsimp [z₁] at hre; simp at hre; linarith
    exact hz₁_ne (hinj (hWU h1.2) (hWU hz₀) h1.1)
  have hmap := hAn.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left hnotconst
  exact hmap (Filter.image_mem_map (hW.mem_nhds hz₀))

lemma holo_deriv_ne_zero_of_injOn {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hinj : Set.InjOn g U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) : deriv g z₀ ≠ 0 := by
  intro hderiv0
  have hAn : AnalyticAt ℂ (fun z => g z - g z₀) z₀ :=
    (hg.analyticAt (hU.mem_nhds hz₀)).sub analyticAt_const
  have hnot0 : ¬ (∀ᶠ z in 𝓝 z₀, g z - g z₀ = 0) := by
    intro hconst
    obtain ⟨r, hr, hbr⟩ := Metric.eventually_nhds_iff.mp (hconst.and (hU.mem_nhds hz₀))
    set z₁ : ℂ := z₀ + ((r / 2 : ℝ) : ℂ)
    have hz₁_dist : dist z₁ z₀ < r := by
      rw [dist_eq_norm, show z₁ - z₀ = ((r / 2 : ℝ) : ℂ) by dsimp [z₁]; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h1 := hbr hz₁_dist
    have hz₁_ne : z₁ ≠ z₀ := by
      intro heq
      have hre := congrArg Complex.re heq
      dsimp [z₁] at hre; simp at hre; linarith
    exact hz₁_ne (hinj h1.2 hz₀ (sub_eq_zero.mp h1.1))
  obtain ⟨m, φ, hφ_an, hφ0, hev⟩ := hAn.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot0
  have hm1 : 1 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm0 : m = 0 := Nat.lt_one_iff.mp hlt
    subst hm0
    have h0 := hev.self_of_nhds
    simp at h0
    exact hφ0 h0.symm
  have hm2 : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm_eq : m = 1 := by omega
    subst hm_eq
    have hhd_lhs : HasDerivAt (fun z => g z - g z₀) 0 z₀ := by
      have := (hg.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt.sub_const (g z₀)
      rwa [hderiv0] at this
    have hhd_rhs : HasDerivAt (fun z => (z - z₀) ^ 1 • φ z) (φ z₀) z₀ := by
      have h1 : HasDerivAt (fun z => (z - z₀) * φ z) (1 * φ z₀ + (z₀ - z₀) * deriv φ z₀) z₀ :=
        ((hasDerivAt_id z₀).sub_const z₀).mul hφ_an.differentiableAt.hasDerivAt
      simpa using h1
    have heq_d : (0 : ℂ) = φ z₀ :=
      hhd_lhs.unique (hhd_rhs.congr_of_eventuallyEq hev)
    exact hφ0 heq_d.symm
  have hball_ex : ∃ r > 0, Metric.ball z₀ r ⊆ U ∧ DifferentiableOn ℂ φ (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.ball z₀ r, φ z ≠ 0) ∧ (∀ z ∈ Metric.ball z₀ r, g z - g z₀ = (z - z₀) ^ m * φ z) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ U := hU.mem_nhds hz₀
    have h2 : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ φ z := (isOpen_analyticAt ℂ φ).eventually_mem hφ_an
    have h3 : ∀ᶠ z in 𝓝 z₀, φ z ≠ 0 := hφ_an.continuousAt.eventually_ne hφ0
    obtain ⟨r, hr, hbr⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and (h3.and hev)))
    refine ⟨r, hr, fun z hz => (hbr (Metric.mem_ball.mp hz)).1,
      fun z hz => (hbr (Metric.mem_ball.mp hz)).2.1.differentiableAt.differentiableWithinAt,
      fun z hz => (hbr (Metric.mem_ball.mp hz)).2.2.1,
      fun z hz => by simpa [smul_eq_mul] using (hbr (Metric.mem_ball.mp hz)).2.2.2⟩
  obtain ⟨r, hr, hbrU, hφ_diff, hφ_ne, hfac⟩ := hball_ex
  have hlogderiv : DifferentiableOn ℂ (fun z => deriv φ z / φ z) (Metric.ball z₀ r) :=
    (hφ_diff.deriv Metric.isOpen_ball).div hφ_diff hφ_ne
  obtain ⟨L, hL0, hLderiv⟩ := hlogderiv.isExactOn_ball.with_val_at z₀ (Complex.log (φ z₀))
  have hLexp : ∀ z ∈ Metric.ball z₀ r, Complex.exp (L z) = φ z := by
    have hconst : ∀ z ∈ Metric.ball z₀ r, Complex.exp (-L z) * φ z = Complex.exp (-L z₀) * φ z₀ := by
      intro z hz
      have hdiff0 : ∀ w ∈ Metric.ball z₀ r, HasDerivAt (fun u => Complex.exp (-L u) * φ u) 0 w := by
        intro w hw
        have hLw := hLderiv w hw
        have hφw := (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
        have hd := (hLw.neg.cexp).mul hφw
        convert hd using 1
        have hne := hφ_ne w hw
        field_simp [hne]; ring
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_ball z₀ r)
        (fun w hw => (hdiff0 w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hdiff0 w hw).hasFDerivAt.fderiv]
          simp)
        hz (Metric.mem_ball_self hr)
    intro z hz
    have h1 := hconst z hz
    rw [hL0, Complex.exp_neg, Complex.exp_neg, Complex.exp_log hφ0, inv_mul_cancel₀ hφ0] at h1
    have hexp_ne : Complex.exp (L z) ≠ 0 := Complex.exp_ne_zero _
    calc Complex.exp (L z) = Complex.exp (L z) * ((Complex.exp (L z))⁻¹ * φ z) := by rw [h1, mul_one]
      _ = φ z := by rw [← mul_assoc, mul_inv_cancel₀ hexp_ne, one_mul]
  let ψ : ℂ → ℂ := fun z => (z - z₀) * Complex.exp (L z / (m : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hψ_pow : ∀ z ∈ Metric.ball z₀ r, ψ z ^ m = g z - g z₀ := fun z hz => by
    dsimp only [ψ]
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_ne, hLexp z hz, hfac z hz]
  have hψ_hd : HasStrictDerivAt ψ (Complex.exp (L z₀ / (m : ℂ))) z₀ := by
    have hL_diff : DifferentiableOn ℂ L (Metric.ball z₀ r) :=
      fun w hw => (hLderiv w hw).differentiableAt.differentiableWithinAt
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball z₀ r) :=
      (differentiableOn_id.sub (differentiableOn_const z₀)).mul ((hL_diff.div_const (m : ℂ)).cexp)
    have hψ_an : AnalyticAt ℂ ψ z₀ := hψ_diff.analyticAt (Metric.ball_mem_nhds z₀ hr)
    have h1 : HasDerivAt ψ (1 * Complex.exp (L z₀ / (m : ℂ)) +
        (z₀ - z₀) * (Complex.exp (L z₀ / (m : ℂ)) * (deriv φ z₀ / φ z₀ / (m : ℂ)))) z₀ :=
      ((hasDerivAt_id z₀).sub_const z₀).mul (((hLderiv z₀ (Metric.mem_ball_self hr)).div_const (m : ℂ)).cexp)
    have hhd : HasDerivAt ψ (Complex.exp (L z₀ / (m : ℂ))) z₀ := by simpa using h1
    exact hψ_an.hasStrictDerivAt.congr_deriv hhd.deriv
  have hψ_open : ψ '' Metric.ball z₀ r ∈ 𝓝 (0 : ℂ) := by
    have h0 : ψ z₀ = 0 := by simp [ψ]
    rw [← h0, ← hψ_hd.map_nhds_eq (Complex.exp_ne_zero _)]
    exact Filter.image_mem_map (Metric.ball_mem_nhds z₀ hr)
  obtain ⟨ε, hε, hbε⟩ := Metric.mem_nhds_iff.mp hψ_open
  set w₁ : ℂ := ((ε / 2 : ℝ) : ℂ)
  set w₂ : ℂ := ((ε / 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hw₁_mem : w₁ ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hw₂_mem : w₂ ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  have hw_ne : w₁ ≠ w₂ := by
    intro heq
    have h1 : Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      have hne0 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      apply mul_left_cancel₀ hne0
      simpa [w₁, w₂] using heq.symm
    have hcos : Real.cos (2 * Real.pi / (m : ℝ)) = 1 := by
      rw [← Complex.exp_ofReal_mul_I_re]
      exact congrArg Complex.re h1
    have harg_pos : 0 < 2 * Real.pi / (m : ℝ) := by positivity
    have harg_le : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    have hlt1 : Real.cos (2 * Real.pi / (m : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨harg_pos.le, harg_le⟩ harg_pos
    rw [Real.cos_zero] at hlt1
    linarith
  obtain ⟨z₁, hz₁, hψ₁⟩ := hbε hw₁_mem
  obtain ⟨z₂, hz₂, hψ₂⟩ := hbε hw₂_mem
  have hz_ne : z₁ ≠ z₂ := fun h => hw_ne (hψ₁.symm.trans (h ▸ hψ₂))
  have hpow_eq : w₁ ^ m = w₂ ^ m := by
    dsimp only [w₁, w₂]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hm_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_eq : g z₁ = g z₂ := by
    have h1 : g z₁ - g z₀ = g z₂ - g z₀ := by
      rw [← hψ_pow z₁ hz₁, ← hψ_pow z₂ hz₂, hψ₁, hψ₂, hpow_eq]
    exact sub_left_inj.mp h1
  exact hz_ne (hinj (hbrU hz₁) (hbrU hz₂) hg_eq)

lemma holo_inv_differentiableOn {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hbij : Set.BijOn g U V) :
    let gInv := Function.invFunOn g U
    Set.BijOn gInv V U ∧
    (∀ z ∈ U, gInv (g z) = z) ∧
    (∀ w ∈ V, g (gInv w) = w) ∧
    ContinuousOn gInv V ∧
    DifferentiableOn ℂ gInv V ∧
    (∀ w ∈ V, deriv gInv w = (deriv g (gInv w))⁻¹) := by
  intro gInv
  have hinvOn : Set.InvOn gInv g U V := hbij.invOn_invFunOn
  have hleft : ∀ z ∈ U, gInv (g z) = z := fun z hz => hinvOn.1 hz
  have hright : ∀ w ∈ V, g (gInv w) = w := fun w hw => hinvOn.2 hw
  have hmaps_inv : Set.MapsTo gInv V U := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    rwa [hleft z hz]
  have hbij_inv : Set.BijOn gInv V U :=
    ⟨hmaps_inv,
      fun w₁ hw₁ w₂ hw₂ heq => by rw [← hright w₁ hw₁, ← hright w₂ hw₂, heq],
      fun z hz => ⟨g z, hbij.mapsTo hz, hleft z hz⟩⟩
  have hcont : ContinuousOn gInv V := by
    rw [continuousOn_open_iff hV]
    intro W hW
    have heq : V ∩ gInv ⁻¹' W = g '' (U ∩ W) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hwV, hwW⟩
        exact ⟨gInv w, ⟨hbij_inv.mapsTo hwV, hwW⟩, hright w hwV⟩
      · rintro ⟨z, ⟨hzU, hzW⟩, rfl⟩
        exact ⟨hbij.mapsTo hzU, by rwa [hleft z hzU]⟩
    rw [heq]
    exact holo_isOpen_image hU (hU.inter hW) Set.inter_subset_left hg hbij.injOn
  have hhd : ∀ w ∈ V, HasStrictDerivAt gInv (deriv g (gInv w))⁻¹ w := by
    intro w hw
    have hzU : gInv w ∈ U := hbij_inv.mapsTo hw
    have hg_sd : HasStrictDerivAt g (deriv g (gInv w)) (gInv w) :=
      (hg.analyticAt (hU.mem_nhds hzU)).hasStrictDerivAt
    have hd_ne : deriv g (gInv w) ≠ 0 := holo_deriv_ne_zero_of_injOn hU hg hbij.injOn hzU
    exact HasStrictDerivAt.of_local_left_inverse (hcont.continuousAt (hV.mem_nhds hw))
      hg_sd hd_ne (Filter.eventually_of_mem (hV.mem_nhds hw) hright)
  exact ⟨hbij_inv, hleft, hright, hcont,
    fun w hw => (hhd w hw).hasDerivAt.differentiableAt.differentiableWithinAt,
    fun w hw => (hhd w hw).hasDerivAt.deriv⟩

/-! ### Part B: Real Jacobian determinants on `ℂ` and Gronwall Area Theorem -/

lemma abs_det_fderiv_real_of_hasDerivAt {h : ℂ → ℂ} {c z : ℂ} (hh : HasDerivAt h c z) :
    |(fderiv ℝ h z).det| = ‖c‖ ^ 2 := by
  have hf_eq : (fderiv ℝ h z : ℂ →ₗ[ℝ] ℂ) = LinearMap.mulLeft ℝ c := by
    have h2 : fderiv ℝ h z = (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ :=
      (hh.hasFDerivAt.restrictScalars ℝ).fderiv
    ext w
    rw [h2]
    simp [mul_comm]
  rw [ContinuousLinearMap.det, hf_eq]
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (LinearMap.mulLeft ℝ c) =
      !![c.re, -c.im; c.im, c.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hnorm : c.re * c.re - -c.im * c.im = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm, abs_of_nonneg (sq_nonneg _)]

private def conjPerturbLM (a : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun w := w - a * starRingEnd ℂ w
  map_add' x y := by simp [mul_add]; ring
  map_smul' r x := by
    simp only [Complex.real_smul, RingHom.id_apply, map_mul, Complex.conj_ofReal]
    ring

private lemma det_conjPerturbLM (a : ℂ) : (conjPerturbLM a).det = 1 - ‖a‖ ^ 2 := by
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (conjPerturbLM a) =
      !![1 - a.re, -a.im; -a.im, 1 + a.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, Complex.basisOneI, conjPerturbLM]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hnorm : a.re * a.re + a.im * a.im = ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linarith

lemma volume_closedBall_complex (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure ℂ) (Metric.closedBall c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hfin : Module.finrank ℝ ℂ = 2 * 1 := by simp [Complex.finrank_real_complex]
  rw [InnerProductSpace.volume_closedBall_of_dim_even hfin c R]
  simp only [Complex.finrank_real_complex, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]

set_option maxHeartbeats 1200000 in
/-- Gronwall Area Theorem (coefficient `b₁`): if `φ` is holomorphic on `ball 0 1` and
`h ζ = ζ + φ (ζ⁻¹)` is injective on `{ζ | 1 < ‖ζ‖}`, then `‖deriv φ 0‖ ≤ 1`. -/
lemma gronwall_area_b1 {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn (fun ζ : ℂ => ζ + φ ζ⁻¹) {ζ : ℂ | 1 < ‖ζ‖}) :
    ‖deriv φ 0‖ ≤ 1 := by
  let φ₀ : ℂ → ℂ := fun w => φ w - φ 0
  have hφ₀_diff : DifferentiableOn ℂ φ₀ (Metric.ball 0 1) := hφ.sub (differentiableOn_const _)
  have hφ₀_0 : φ₀ 0 = 0 := sub_self _
  have hφ₀_deriv : deriv φ₀ 0 = deriv φ 0 := by
    have := (hφ.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one)).hasDerivAt.sub_const (φ 0)
    exact this.deriv
  have hinj₀ : Set.InjOn (fun ζ : ℂ => ζ + φ₀ ζ⁻¹) {ζ : ℂ | 1 < ‖ζ‖} := by
    intro ζ₁ h₁ ζ₂ h₂ heq
    apply hinj h₁ h₂
    dsimp only [φ₀] at heq
    linear_combination heq
  rw [← hφ₀_deriv]
  set b₁ : ℂ := deriv φ₀ 0
  let h : ℂ → ℂ := fun ζ => ζ + φ₀ ζ⁻¹
  have hh_hd : ∀ ζ : ℂ, 1 < ‖ζ‖ →
      HasDerivAt h (1 - ζ⁻¹ ^ 2 * deriv φ₀ ζ⁻¹) ζ := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    have hinv_ball : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact inv_lt_one_of_one_lt₀ hζ
    have h1 := hasDerivAt_id ζ
    have h2 := ((hφ₀_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hinv_ball)).hasDerivAt).comp ζ
      (hasDerivAt_inv hζ0)
    have h3 : HasDerivAt h (1 + deriv φ₀ ζ⁻¹ * -(ζ ^ 2)⁻¹) ζ := h1.add h2
    refine h3.congr_deriv ?_
    rw [inv_pow]; ring
  have htaylor : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ‖φ₀ w - b₁ * w‖ ≤ M * ‖w‖ ^ 2 := by
    let ψ₁ : ℂ → ℂ := dslope φ₀ 0
    have hψ₁_diff : DifferentiableOn ℂ ψ₁ (Metric.ball 0 1) :=
      (differentiableOn_dslope (Metric.ball_mem_nhds 0 zero_lt_one)).mpr hφ₀_diff
    let ψ₂ : ℂ → ℂ := dslope ψ₁ 0
    have hψ₂_diff : DifferentiableOn ℂ ψ₂ (Metric.ball 0 1) :=
      (differentiableOn_dslope (Metric.ball_mem_nhds 0 zero_lt_one)).mpr hψ₁_diff
    have hsub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball 0 1 :=
      Metric.closedBall_subset_ball (by norm_num)
    have hcomp : IsCompact ((fun w => ‖ψ₂ w‖) '' Metric.closedBall (0 : ℂ) (1 / 2)) :=
      (isCompact_closedBall 0 (1 / 2)).image_of_continuousOn
        (continuous_norm.comp_continuousOn (hψ₂_diff.continuousOn.mono hsub))
    have hne : ((fun w => ‖ψ₂ w‖) '' Metric.closedBall (0 : ℂ) (1 / 2)).Nonempty :=
      ⟨‖ψ₂ 0‖, 0, Metric.mem_closedBall_self (by norm_num), rfl⟩
    obtain ⟨_, ⟨wm, hwm, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
    refine ⟨‖ψ₂ wm‖, norm_nonneg _, fun w hw => ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simp [hφ₀_0]
    · have h1 : φ₀ w = w * ψ₁ w := by
        have := sub_smul_dslope φ₀ 0 w
        simp [hφ₀_0] at this; exact this.symm
      have h2 : ψ₁ w - b₁ = w * ψ₂ w := by
        have := sub_smul_dslope ψ₁ 0 w
        have hψ₁0 : ψ₁ 0 = b₁ := dslope_same φ₀ 0
        simp [hψ₁0] at this; exact this.symm
      have heq : φ₀ w - b₁ * w = w ^ 2 * ψ₂ w := by
        calc φ₀ w - b₁ * w = w * (ψ₁ w - b₁) := by rw [h1]; ring
          _ = w * (w * ψ₂ w) := by rw [h2]
          _ = w ^ 2 * ψ₂ w := by ring
      rw [heq, norm_mul, norm_pow]
      have hle : ‖ψ₂ w‖ ≤ ‖ψ₂ wm‖ := hmax ⟨w, hw, rfl⟩
      nlinarith [sq_nonneg ‖w‖]
  obtain ⟨M, hM_nn, hM_bd⟩ := htaylor
  suffices hr_bd : ∀ r : ℝ, 1 < r → ‖b₁‖ ^ 2 / r ^ 2 ≤ r ^ 2 by
    by_contra hgt; push Not at hgt
    have hsq : 1 < Real.sqrt ‖b₁‖ := by
      rw [Real.lt_sqrt zero_le_one]; linarith
    set r' : ℝ := (1 + Real.sqrt ‖b₁‖) / 2
    have hr'1 : 1 < r' := by dsimp [r']; linarith
    have hr'_lt : r' < Real.sqrt ‖b₁‖ := by dsimp [r']; linarith
    have hr'2_lt : r' ^ 2 < ‖b₁‖ := by
      have := pow_lt_pow_left₀ hr'_lt (by linarith) two_ne_zero
      rwa [Real.sq_sqrt (norm_nonneg b₁)] at this
    have hr'4_lt : r' ^ 4 < ‖b₁‖ ^ 2 := by
      have := pow_lt_pow_left₀ hr'2_lt (by positivity) two_ne_zero
      linarith
    have h1' := (div_le_iff₀ (by positivity : 0 < r' ^ 2)).mp (hr_bd r' hr'1)
    linarith
  intro r hr
  have hcomp_r : IsCompact ((fun ζ => ‖h ζ‖) '' Metric.sphere (0 : ℂ) r) := by
    have hcont_h : ContinuousOn h (Metric.sphere (0 : ℂ) r) := by
      refine continuousOn_id.add (hφ₀_diff.continuousOn.comp (continuousOn_inv₀.mono ?_) ?_)
      · intro ζ hζ; rw [Metric.mem_sphere, dist_zero_right] at hζ; exact norm_pos_iff.mp (by linarith)
      · intro ζ hζ; rw [Metric.mem_sphere, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right, norm_inv, hζ]; exact inv_lt_one_of_one_lt₀ hr
    exact (isCompact_sphere 0 r).image_of_continuousOn (continuous_norm.comp_continuousOn hcont_h)
  have hne_r : ((fun ζ => ‖h ζ‖) '' Metric.sphere (0 : ℂ) r).Nonempty :=
    (NormedSpace.sphere_nonempty.mpr (by linarith)).image _
  obtain ⟨_, ⟨ζm, hζm, rfl⟩, hmax_r⟩ := hcomp_r.exists_isMaxOn hne_r continuousOn_id
  set K_r : ℝ := ‖h ζm‖
  have hR_ineq : ∀ R : ℝ, max (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4)) < R →
      (1 - ‖b₁‖ ^ 2 / R ^ 4) * (Real.pi * (R ^ 2 - r ^ 2) + Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2)) ≤
      Real.pi * (R + (M + ‖b₁‖ ^ 2 + ‖b₁‖ * M) / R ^ 2) ^ 2 := by
    intro R hR_big
    have hr_lt_R : r < R := by linarith [le_max_left (2 * r) 4, le_max_left (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4))]
    have h4_lt_R : 4 < R := by linarith [le_max_right (2 * r) 4, le_max_left (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4))]
    have hKr_lt : 2 * K_r + 2 < R := by linarith [le_max_left (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4), le_max_right (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4))]
    have hb1_lt : 2 * ‖b₁‖ + 2 * M + 4 < R := by linarith [le_max_right (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4), le_max_right (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4))]
    have hR_pos : 0 < R := by linarith
    set A : Set ℂ := {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < R}
    have hA_open : IsOpen A :=
      (isOpen_Ioi.preimage continuous_norm).inter (isOpen_Iio.preimage continuous_norm)
    have hA_meas : MeasurableSet A := hA_open.measurableSet
    have hA_sub : A ⊆ {ζ : ℂ | 1 < ‖ζ‖} := fun ζ hζ => hr.trans hζ.1
    have hvol_eq : (volume : Measure ℂ) (h '' A) =
        ∫⁻ ζ in A, ENNReal.ofReal (‖deriv h ζ‖ ^ 2) ∂volume := by
      have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA_meas
        (fun ζ hζ => ((hh_hd ζ (hA_sub hζ)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
        (hinj₀.mono hA_sub) (fun _ => (1 : ℝ≥0∞))
      rw [setLIntegral_one] at hjac
      rw [hjac]
      refine setLIntegral_congr_fun hA_meas fun ζ hζ => ?_
      rw [mul_one, ← ((hh_hd ζ (hA_sub hζ)).hasFDerivAt.restrictScalars ℝ).fderiv,
        abs_det_fderiv_real_of_hasDerivAt (hh_hd ζ (hA_sub hζ)), (hh_hd ζ (hA_sub hζ)).deriv]
    have hpolar_lb : ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2) + Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2)) ≤
        ∫⁻ ζ in A, ENNReal.ofReal (‖deriv h ζ‖ ^ 2) ∂volume := by
      have hcircle_lb : ∀ ρ ∈ Set.Ioo r R,
          2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4) ≤
          ∫ θ in (-Real.pi)..Real.pi, ‖deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
        intro ρ hρ
        have hρ1 : 1 < ρ := hr.trans hρ.1
        have hρpos : 0 < ρ := by linarith
        have hinv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
        have hφ_d' : DifferentiableOn ℂ (deriv φ₀) (Metric.ball 0 1) := hφ₀_diff.deriv Metric.isOpen_ball
        have hcb_sub : closure (Metric.ball (0 : ℂ) ρ⁻¹) ⊆ Metric.ball 0 1 :=
          closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hinv_lt1)
        have hint1 : (∫ θ in (-Real.pi)..Real.pi,
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 *
              deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) = 0 := by
          have hc0 : (∮ z in C(0, ρ⁻¹), z * deriv φ₀ z) = 0 := by
            have hd : DifferentiableOn ℂ (fun z => z * deriv φ₀ z) (Metric.ball 0 1) :=
              differentiableOn_id.mul hφ_d'
            exact (hd.mono hcb_sub).diffContOnCl.circleIntegral_eq_zero (by positivity)
          have hper : Function.Periodic (fun θ : ℝ =>
              ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 *
                deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) (2 * Real.pi) := by
            intro θ
            have heq : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                Complex.exp ((θ : ℂ) * Complex.I) := by
              push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
            simp only [heq]
          have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
          rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
          rw [hshift]
          have href : (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 *
                deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) =
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ((ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 *
                  deriv φ₀ ((ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            have hcomp := intervalIntegral.integral_comp_sub_left
              (fun θ : ℝ => ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 *
                deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) (2 * Real.pi)
              (a := 0) (b := 2 * Real.pi)
            simp only [sub_zero, sub_self] at hcomp
            rw [← hcomp]
            refine intervalIntegral.integral_congr fun θ _ => ?_
            have heq : ((ρ : ℂ) * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I))⁻¹ =
                (ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
              push_cast
              rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, mul_inv, inv_inv]
            rw [heq]
          rw [href]
          have hci : (∮ z in C(0, ρ⁻¹), z * deriv φ₀ z) =
              Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ((ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 *
                  deriv φ₀ ((ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            simp only [circleIntegral, circleMap, zero_add, deriv_circleMap, smul_eq_mul]
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun θ _ => ?_
            push_cast; ring
          rw [hci] at hc0
          exact (mul_eq_zero.mp hc0).resolve_left Complex.I_ne_zero
        have hint2 : (∫ θ in (-Real.pi)..Real.pi,
            deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) =
            (2 * Real.pi : ℂ) * b₁ := by
          have hc := (hφ_d'.mono hcb_sub).diffContOnCl.circleIntegral_sub_inv_smul
            (Metric.mem_ball_self (by positivity : 0 < ρ⁻¹))
          have hper : Function.Periodic (fun θ : ℝ =>
              deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) (2 * Real.pi) := by
            intro θ
            have heq : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                Complex.exp ((θ : ℂ) * Complex.I) := by
              push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
            simp only [heq]
          have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
          rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
          rw [hshift]
          have href : (∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) =
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                deriv φ₀ ((ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            have hcomp := intervalIntegral.integral_comp_sub_left
              (fun θ : ℝ => deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) (2 * Real.pi)
              (a := 0) (b := 2 * Real.pi)
            simp only [sub_zero, sub_self] at hcomp
            rw [← hcomp]
            refine intervalIntegral.integral_congr fun θ _ => ?_
            have heq : ((ρ : ℂ) * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I))⁻¹ =
                (ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
              push_cast
              rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, mul_inv, inv_inv]
            rw [heq]
          rw [href]
          have hci : (∮ z in C(0, ρ⁻¹), (z - 0)⁻¹ • deriv φ₀ z) =
              Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                deriv φ₀ ((ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            simp only [circleIntegral, circleMap, zero_add, sub_zero, deriv_circleMap, smul_eq_mul]
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun θ _ => ?_
            have hne : (ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
              mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hρpos.ne')) (Complex.exp_ne_zero _)
            have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρpos.ne'
            push_cast
            field_simp [hne, hρc]
          rw [hci] at hc
          have h2 : Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv φ₀ ((ρ⁻¹ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
              Complex.I * ((2 * Real.pi : ℂ) * b₁) := by
            calc _ = (2 * Real.pi * Complex.I) • deriv φ₀ 0 := hc
              _ = Complex.I * ((2 * Real.pi : ℂ) * b₁) := by simp [b₁]; ring
          exact mul_left_cancel₀ Complex.I_ne_zero h2
        let e : ℝ → ℂ := fun θ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        let w₀ : ℝ → ℂ := fun θ => 1 - b₁ * (e θ)⁻¹ ^ 2
        have hdh : ∀ θ : ℝ, deriv h (e θ) = 1 - (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹ := fun θ =>
          (hh_hd (e θ) (by
            simp only [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1)).deriv
        have hcont_dh : Continuous (fun θ : ℝ => deriv h (e θ)) := by
          have h1 : Continuous (fun θ : ℝ => (e θ)⁻¹) :=
            Continuous.inv₀ (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
              fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hρpos.ne') (Complex.exp_ne_zero _)
          have heq : (fun θ : ℝ => deriv h (e θ)) = fun θ => 1 - (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹ :=
            funext hdh
          rw [heq]
          exact continuous_const.sub ((h1.pow 2).mul (hφ_d'.continuousOn.comp_continuous h1 fun θ => by
            rw [Metric.mem_ball, dist_zero_right, norm_inv]
            simp only [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hinv_lt1))
        have hcont_w0 : Continuous w₀ := by
          have h1 : Continuous (fun θ : ℝ => (e θ)⁻¹) :=
            Continuous.inv₀ (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
              fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hρpos.ne') (Complex.exp_ne_zero _)
          exact continuous_const.sub (continuous_const.mul (h1.pow 2))
        have hpt_sq : ∀ θ : ℝ,
            2 * (starRingEnd ℂ (w₀ θ) * deriv h (e θ)).re - ‖w₀ θ‖ ^ 2 ≤ ‖deriv h (e θ)‖ ^ 2 := by
          intro θ
          have hnn : 0 ≤ ‖deriv h (e θ) - w₀ θ‖ ^ 2 := sq_nonneg _
          have hexp : ‖deriv h (e θ) - w₀ θ‖ ^ 2 =
              ‖deriv h (e θ)‖ ^ 2 - 2 * (starRingEnd ℂ (w₀ θ) * deriv h (e θ)).re + ‖w₀ θ‖ ^ 2 := by
            simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
              Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
            ring
          linarith
        have hexp_int : ∀ k : ℤ, k ≠ 0 →
            (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) = 0 := by
          intro k hk
          have hkI : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
          have hF : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
              HasDerivAt (fun t : ℝ => Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I)) / ((k : ℂ) * Complex.I))
                (Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) θ := fun θ _ => by
            have h1 : HasDerivAt (fun t : ℝ => (k : ℂ) * ((t : ℂ) * Complex.I)) ((k : ℂ) * Complex.I) θ := by
              have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_mul (k : ℂ)
              simpa using this
            have h2 := (h1.cexp).div_const ((k : ℂ) * Complex.I)
            convert h2 using 1
            field_simp [hkI]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
            ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)]
          have heq_end : Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) =
              Complex.exp ((k : ℂ) * (((-Real.pi : ℝ) : ℂ) * Complex.I)) := by
            have h1 : (k : ℂ) * ((Real.pi : ℂ) * Complex.I) =
                (k : ℂ) * (((-Real.pi : ℝ) : ℂ) * Complex.I) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
            rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [heq_end, sub_self]
        have hint_w0 : (∫ θ in (-Real.pi)..Real.pi, ‖w₀ θ‖ ^ 2) = 2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4) := by
          have hexp_w0 : ∀ θ : ℝ, ‖w₀ θ‖ ^ 2 =
              (1 + ‖b₁‖ ^ 2 / ρ ^ 4) -
              2 * ((b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).re := fun θ => by
            have hconj : (e θ)⁻¹ ^ 2 = ((ρ : ℂ) ^ 2)⁻¹ * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
              dsimp only [e]
              rw [mul_inv, mul_pow, inv_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
              congr 1; congr 1; push_cast; ring
            have hnorm_e : ‖(e θ)⁻¹ ^ 2‖ ^ 2 = (ρ ^ 4)⁻¹ := by
              rw [norm_pow, norm_inv]
              simp only [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              field_simp [hρpos.ne']
            have h1 : ‖w₀ θ‖ ^ 2 = 1 - 2 * (b₁ * (e θ)⁻¹ ^ 2).re + ‖b₁ * (e θ)⁻¹ ^ 2‖ ^ 2 := by
              dsimp only [w₀]
              simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
                Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
              ring
            rw [h1, norm_mul, mul_pow, hnorm_e, hconj]
            rw [show b₁ * (((ρ : ℂ) ^ 2)⁻¹ * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) =
                (b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) by rw [div_eq_mul_inv]; ring]
            rw [div_eq_mul_inv]; ring
          simp_rw [hexp_w0]
          have hc_int : IntervalIntegrable (fun θ : ℝ =>
              2 * ((b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).re)
              volume (-Real.pi) Real.pi :=
            (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
              (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)))))).intervalIntegrable _ _
          rw [intervalIntegral.integral_sub intervalIntegrable_const hc_int,
            intervalIntegral.integral_const, smul_eq_mul,
            show Real.pi - -Real.pi = 2 * Real.pi by ring]
          have h0 : (∫ θ in (-Real.pi)..Real.pi,
              2 * ((b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).re) = 0 := by
            rw [intervalIntegral.integral_const_mul]
            have hre_int : (∫ θ in (-Real.pi)..Real.pi,
                ((b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).re) =
                (∫ θ in (-Real.pi)..Real.pi,
                  (b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).re := by
              have hcont_f : Continuous (fun θ : ℝ =>
                  (b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) := by
                fun_prop
              simpa only [Complex.reCLM_apply] using
                Complex.reCLM.intervalIntegral_comp_comm (hcont_f.intervalIntegrable (-Real.pi) Real.pi)
            rw [hre_int, intervalIntegral.integral_const_mul, hexp_int (-2) (by decide), mul_zero, Complex.zero_re, mul_zero]
          rw [h0, sub_zero]
        have hint_cross : (∫ θ in (-Real.pi)..Real.pi, (starRingEnd ℂ (w₀ θ) * deriv h (e θ)).re) =
            2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4) := by
          have hre_comm : (∫ θ in (-Real.pi)..Real.pi, (starRingEnd ℂ (w₀ θ) * deriv h (e θ)).re) =
              (∫ θ in (-Real.pi)..Real.pi, starRingEnd ℂ (w₀ θ) * deriv h (e θ)).re := by
            have hcont_prod : Continuous (fun θ : ℝ => starRingEnd ℂ (w₀ θ) * deriv h (e θ)) :=
              (Complex.continuous_conj.comp hcont_w0).mul hcont_dh
            simpa only [Complex.reCLM_apply] using
              Complex.reCLM.intervalIntegral_comp_comm (hcont_prod.intervalIntegrable (-Real.pi) Real.pi)
          rw [hre_comm]
          have hsplit : ∀ θ : ℝ, starRingEnd ℂ (w₀ θ) * deriv h (e θ) =
              (1 - (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹) -
              (starRingEnd ℂ b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) +
              (starRingEnd ℂ b₁ / (ρ : ℂ) ^ 4) * deriv φ₀ (e θ)⁻¹ := by
            intro θ
            rw [hdh θ]
            have hconj_e : starRingEnd ℂ ((e θ)⁻¹ ^ 2) =
                ((ρ : ℂ) ^ 2)⁻¹ * Complex.exp (((2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
              dsimp only [e]
              rw [map_pow, map_inv₀, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
                map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, mul_inv, mul_pow, inv_pow,
                ← Complex.exp_neg, neg_neg, ← Complex.exp_nat_mul]
              congr 1
            have hprod_e : starRingEnd ℂ ((e θ)⁻¹ ^ 2) * (e θ)⁻¹ ^ 2 = ((ρ : ℂ) ^ 4)⁻¹ := by
              rw [hconj_e]
              have h2 : (e θ)⁻¹ ^ 2 = ((ρ : ℂ) ^ 2)⁻¹ * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
                dsimp only [e]
                rw [mul_inv, mul_pow, inv_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
                congr 1; congr 1; push_cast; ring
              rw [h2]
              have hexp0 : Complex.exp (((2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) *
                  Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) = 1 := by
                rw [← Complex.exp_add]
                convert Complex.exp_zero using 2; simp only [Int.cast_neg, Int.cast_ofNat]; ring
              calc ((ρ : ℂ) ^ 2)⁻¹ * Complex.exp (((2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) *
                    (((ρ : ℂ) ^ 2)⁻¹ * Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)))
                  = (((ρ : ℂ) ^ 2)⁻¹ * ((ρ : ℂ) ^ 2)⁻¹) *
                    (Complex.exp (((2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) *
                      Complex.exp (((-2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
                _ = ((ρ : ℂ) ^ 4)⁻¹ := by rw [hexp0, mul_one]; field_simp [Complex.ofReal_ne_zero.mpr hρpos.ne']
            dsimp only [w₀]
            rw [map_sub, map_one, map_mul]
            calc (1 - starRingEnd ℂ b₁ * starRingEnd ℂ ((e θ)⁻¹ ^ 2)) * (1 - (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹)
                = (1 - (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹) -
                  starRingEnd ℂ b₁ * starRingEnd ℂ ((e θ)⁻¹ ^ 2) +
                  starRingEnd ℂ b₁ * (starRingEnd ℂ ((e θ)⁻¹ ^ 2) * (e θ)⁻¹ ^ 2) * deriv φ₀ (e θ)⁻¹ := by ring
              _ = _ := by rw [hprod_e, hconj_e]; simp only [div_eq_mul_inv]; ring
          simp_rw [hsplit]
          have hcont_t1 : Continuous (fun θ : ℝ => (1 : ℂ) - (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹) := by
            have : (fun θ : ℝ => (1 : ℂ) - (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹) = fun θ => deriv h (e θ) :=
              funext fun θ => (hdh θ).symm
            rw [this]; exact hcont_dh
          have hcont_t2 : Continuous (fun θ : ℝ =>
              (starRingEnd ℂ b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) :=
            continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.mul continuous_const)))
          have hcont_t3 : Continuous (fun θ : ℝ => (starRingEnd ℂ b₁ / (ρ : ℂ) ^ 4) * deriv φ₀ (e θ)⁻¹) := by
            have h1 : Continuous (fun θ : ℝ => (e θ)⁻¹) :=
              Continuous.inv₀ (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
                fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hρpos.ne') (Complex.exp_ne_zero _)
            exact continuous_const.mul (hφ_d'.continuousOn.comp_continuous h1 fun θ => by
              rw [Metric.mem_ball, dist_zero_right, norm_inv]
              simp only [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
                Complex.norm_exp_ofReal_mul_I, mul_one]; exact hinv_lt1)
          have hint_t12 : IntervalIntegrable (fun θ : ℝ =>
              (1 - (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹) -
                (starRingEnd ℂ b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)))
              volume (-Real.pi) Real.pi :=
            (hcont_t1.sub hcont_t2).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hint_t12 (hcont_t3.intervalIntegrable _ _),
            intervalIntegral.integral_sub (hcont_t1.intervalIntegrable _ _) (hcont_t2.intervalIntegrable _ _)]
          have hi1 : (∫ θ in (-Real.pi)..Real.pi, ((1 : ℂ) - (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹)) = (2 * Real.pi : ℂ) := by
            have hcont_sub : Continuous (fun θ : ℝ => (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹) := by
              have : (fun θ : ℝ => (e θ)⁻¹ ^ 2 * deriv φ₀ (e θ)⁻¹) = fun θ => 1 - deriv h (e θ) :=
                funext fun θ => by rw [hdh θ]; ring
              rw [this]; exact continuous_const.sub hcont_dh
            rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_sub.intervalIntegrable _ _),
              intervalIntegral.integral_const, Complex.real_smul, mul_one,
              show Real.pi - -Real.pi = 2 * Real.pi by ring, hint1, sub_zero]
            push_cast; ring
          have hi2 : (∫ θ in (-Real.pi)..Real.pi,
              (starRingEnd ℂ b₁ / (ρ : ℂ) ^ 2) * Complex.exp (((2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) = 0 := by
            rw [intervalIntegral.integral_const_mul, hexp_int 2 (by decide), mul_zero]
          have hi3 : (∫ θ in (-Real.pi)..Real.pi, (starRingEnd ℂ b₁ / (ρ : ℂ) ^ 4) * deriv φ₀ (e θ)⁻¹) =
              (2 * Real.pi : ℂ) * ((‖b₁‖ ^ 2 / ρ ^ 4 : ℝ) : ℂ) := by
            rw [intervalIntegral.integral_const_mul, hint2]
            have hcb : starRingEnd ℂ b₁ * b₁ = (‖b₁‖ : ℂ) ^ 2 := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
            push_cast
            calc starRingEnd ℂ b₁ / (ρ : ℂ) ^ 4 * (2 * Real.pi * b₁)
                = 2 * Real.pi * ((starRingEnd ℂ b₁ * b₁) / (ρ : ℂ) ^ 4) := by ring
              _ = 2 * Real.pi * ((‖b₁‖ : ℂ) ^ 2 / (ρ : ℂ) ^ 4) := by rw [hcb]
          rw [hi1, hi2, hi3, sub_zero]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
          ring
        have hc1 : Continuous (fun θ : ℝ => 2 * (starRingEnd ℂ (w₀ θ) * deriv h (e θ)).re) :=
          continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hcont_w0).mul hcont_dh))
        have hc2 : Continuous (fun θ : ℝ => ‖w₀ θ‖ ^ 2) := hcont_w0.norm.pow 2
        have hc3 : Continuous (fun θ : ℝ => ‖deriv h (e θ)‖ ^ 2) := hcont_dh.norm.pow 2
        have hle_int := intervalIntegral.integral_mono_on (μ := volume) (a := -Real.pi) (b := Real.pi)
          (by linarith [Real.pi_pos])
          ((hc1.sub hc2).intervalIntegrable (-Real.pi) Real.pi)
          (hc3.intervalIntegrable (-Real.pi) Real.pi)
          (fun θ _ => hpt_sq θ)
        simp only [Pi.sub_apply] at hle_int
        rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-Real.pi) Real.pi)
          (hc2.intervalIntegrable (-Real.pi) Real.pi),
          intervalIntegral.integral_const_mul, hint_cross, hint_w0] at hle_int
        linarith
      have hpol_eq : (∫⁻ ζ in A, ENNReal.ofReal (‖deriv h ζ‖ ^ 2) ∂volume) =
          ∫⁻ ρ in Set.Ioo r R, ENNReal.ofReal ρ *
            (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (‖deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ∂volume) ∂volume := by
        let fC : ℂ → ℝ≥0∞ := fun ζ => A.indicator (fun z => ENNReal.ofReal (‖deriv h z‖ ^ 2)) ζ
        have h1 : (∫⁻ ζ in A, ENNReal.ofReal (‖deriv h ζ‖ ^ 2) ∂volume) = ∫⁻ ζ, fC ζ ∂volume :=
          (lintegral_indicator hA_meas _).symm
        rw [h1, ← Complex.lintegral_comp_polarCoord_symm]
        have hpt : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p =
            (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := fun p => by
          apply Complex.ext <;>
            simp [Complex.polarCoord, polarCoord, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hfC_meas : Measurable fC := by
          have hφ_d' : DifferentiableOn ℂ (deriv φ₀) (Metric.ball 0 1) := hφ₀_diff.deriv Metric.isOpen_ball
          have hcont_dhA : ContinuousOn (fun ζ : ℂ => deriv h ζ) A := by
            have heq : Set.EqOn (fun ζ : ℂ => deriv h ζ)
                (fun ζ : ℂ => 1 - ζ⁻¹ ^ 2 * deriv φ₀ ζ⁻¹) A :=
              fun ζ hζ => (hh_hd ζ (hA_sub hζ)).deriv
            refine ContinuousOn.congr ?_ heq
            have hinv : ContinuousOn (fun ζ : ℂ => ζ⁻¹) A :=
              continuousOn_inv₀.mono fun ζ hζ => norm_pos_iff.mp (zero_lt_one.trans (hA_sub hζ))
            exact continuousOn_const.sub ((hinv.pow 2).mul (hφ_d'.continuousOn.comp hinv fun ζ hζ => by
              rw [Metric.mem_ball, dist_zero_right, norm_inv]
              exact inv_lt_one_of_one_lt₀ (hA_sub hζ)))
          have hcont_fA : ContinuousOn (fun ζ : ℂ => ENNReal.ofReal (‖deriv h ζ‖ ^ 2)) A :=
            ENNReal.continuous_ofReal.comp_continuousOn ((continuous_norm.comp_continuousOn hcont_dhA).pow 2)
          refine measurable_of_isOpen fun s hs => ?_
          by_cases h0 : (0 : ℝ≥0∞) ∈ s
          · have hpre : fC ⁻¹' s = (A ∩ (fun z => ENNReal.ofReal (‖deriv h z‖ ^ 2)) ⁻¹' s) ∪ Aᶜ := by
              ext z
              by_cases hz : z ∈ A <;> simp [fC, hz, h0]
            rw [hpre]
            exact MeasurableSet.union (hcont_fA.isOpen_inter_preimage hA_open hs).measurableSet hA_meas.compl
          · have hpre : fC ⁻¹' s = A ∩ (fun z => ENNReal.ofReal (‖deriv h z‖ ^ 2)) ⁻¹' s := by
              ext z
              by_cases hz : z ∈ A <;> simp [fC, hz, h0]
            rw [hpre]
            exact (hcont_fA.isOpen_inter_preimage hA_open hs).measurableSet
        have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal p.1 * fC (Complex.polarCoord.symm p)) := by
          have hpc_cont : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
            have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
                fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := funext hpt
            rw [heq]
            exact (Complex.continuous_ofReal.comp continuous_fst).mul
              (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
          exact (ENNReal.measurable_ofReal.comp measurable_fst).mul (hfC_meas.comp hpc_cont.measurable)
        simp only [polarCoord_target, smul_eq_mul]
        rw [MeasureTheory.Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hmeas_prod.aemeasurable]
        have hsub_Ioo : ∀ ρ : ℝ,
            (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal ρ * fC (Complex.polarCoord.symm (ρ, θ)) ∂volume) =
            (if ρ ∈ Set.Ioo r R then ENNReal.ofReal ρ *
              ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal (‖deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ∂volume else 0) := by
          intro ρ
          split_ifs with hρ
          · have hρpos : 0 < ρ := by linarith [hρ.1]
            have hmeas_θ : Measurable (fun θ : ℝ =>
                ENNReal.ofReal (‖deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)) := by
              have hcont_c : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
                continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
              have hmaps : Set.MapsTo (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) Set.univ A := fun θ _ => by
                simp only [A, Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos hρpos, Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hρ
              have hcont_dh_θ : Continuous (fun θ : ℝ => deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
                have hφ_d' : DifferentiableOn ℂ (deriv φ₀) (Metric.ball 0 1) := hφ₀_diff.deriv Metric.isOpen_ball
                have h1' : Continuous (fun θ : ℝ => ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) :=
                  hcont_c.inv₀ fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hρpos.ne') (Complex.exp_ne_zero _)
                have heq : (fun θ : ℝ => deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
                    fun θ : ℝ => 1 - ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 *
                      deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) := by
                  ext θ
                  exact (hh_hd ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
                    (hA_sub (hmaps (Set.mem_univ θ)))).deriv
                rw [heq]
                exact continuous_const.sub ((h1'.pow 2).mul (hφ_d'.continuousOn.comp_continuous h1' fun θ => by
                  rw [Metric.mem_ball, dist_zero_right, norm_inv]
                  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
                    Complex.norm_exp_ofReal_mul_I, mul_one]
                  exact inv_lt_one_of_one_lt₀ (hr.trans hρ.1)))
              exact ENNReal.measurable_ofReal.comp ((hcont_dh_θ.norm.pow 2).measurable)
            rw [← lintegral_const_mul _ hmeas_θ]
            refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
            rw [hpt (ρ, θ)]
            have hmem : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ A := by
              simp only [A, Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hρpos, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hρ
            simp [fC, Set.indicator_of_mem hmem]
          · rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ≥0∞)) fun θ _ => ?_, lintegral_zero]
            by_cases hρ0 : ρ ≤ 0
            · rw [ENNReal.ofReal_of_nonpos hρ0, zero_mul]
            · push Not at hρ0
              rw [hpt (ρ, θ)]
              have hnot : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∉ A := by
                simp only [A, Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos hρ0, Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hρ
              simp [fC, Set.indicator_of_notMem hnot]
        simp_rw [hsub_Ioo]
        have hsubI : Set.Ioo r R ⊆ Set.Ioi (0 : ℝ) := fun ρ hρ => by
          show (0 : ℝ) < ρ; linarith [hρ.1]
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun ρ => ?_
        by_cases hρ : ρ ∈ Set.Ioo r R
        · simp only [Set.indicator_of_mem hρ, Set.indicator_of_mem (hsubI hρ)]
          split_ifs; rfl
        · by_cases hρ0 : ρ ∈ Set.Ioi (0 : ℝ)
          · simp only [Set.indicator_of_notMem hρ, Set.indicator_of_mem hρ0]
            split_ifs; rfl
          · simp only [Set.indicator_of_notMem hρ, Set.indicator_of_notMem hρ0]
      rw [hpol_eq]
      have hrad_val : (∫ ρ in r..R, ρ * (2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4))) =
          Real.pi * (R ^ 2 - r ^ 2) + Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2) := by
        have hF : ∀ ρ ∈ Set.uIcc r R,
            HasDerivAt (fun t : ℝ => Real.pi * t ^ 2 - Real.pi * ‖b₁‖ ^ 2 * t⁻¹ ^ 2)
              (ρ * (2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4))) ρ := by
          intro ρ hρ
          have hρpos : 0 < ρ := by
            rw [Set.uIcc_of_le hr_lt_R.le] at hρ; linarith [hρ.1]
          have h1 : HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (Real.pi * (2 * ρ)) ρ := by
            simpa using (hasDerivAt_pow 2 ρ).const_mul Real.pi
          have h2 : HasDerivAt (fun t : ℝ => Real.pi * ‖b₁‖ ^ 2 * t⁻¹ ^ 2)
              (Real.pi * ‖b₁‖ ^ 2 * (2 * ρ⁻¹ * -(ρ ^ 2)⁻¹)) ρ := by
            have hinv := hasDerivAt_inv hρpos.ne'
            have hsq := (hasDerivAt_pow 2 (ρ⁻¹)).comp ρ hinv
            simpa [pow_one] using hsq.const_mul (Real.pi * ‖b₁‖ ^ 2)
          convert h1.sub h2 using 1
          field_simp [hρpos.ne']
          ring
        have hcont : ContinuousOn (fun ρ : ℝ => ρ * (2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4))) (Set.uIcc r R) := by
          refine continuousOn_id.mul (continuousOn_const.mul (continuousOn_const.add
            (continuousOn_const.div (continuousOn_pow 4) fun ρ hρ => ?_)))
          rw [Set.uIcc_of_le hr_lt_R.le] at hρ
          have hρpos : 0 < ρ := by linarith [hρ.1]
          exact pow_ne_zero 4 hρpos.ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
        ring
      have hrad_lint : ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2) + Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2)) =
          ∫⁻ ρ in Set.Ioo r R, ENNReal.ofReal (ρ * (2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4))) ∂volume := by
        rw [← hrad_val, intervalIntegral.integral_of_le hr_lt_R.le]
        have hIoc_eq : (∫⁻ ρ in Set.Ioo r R, ENNReal.ofReal (ρ * (2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4))) ∂volume) =
            ∫⁻ ρ in Set.Ioc r R, ENNReal.ofReal (ρ * (2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4))) ∂volume :=
          setLIntegral_congr Ioo_ae_eq_Ioc
        rw [hIoc_eq]
        have hcont_Icc : ContinuousOn (fun ρ : ℝ => ρ * (2 * Real.pi * (1 + ‖b₁‖ ^ 2 / ρ ^ 4))) (Set.Icc r R) := by
          refine continuousOn_id.mul (continuousOn_const.mul (continuousOn_const.add
            (continuousOn_const.div (continuousOn_pow 4) fun ρ hρ => ?_)))
          have hρpos : 0 < ρ := by linarith [hρ.1]
          exact pow_ne_zero 4 hρpos.ne'
        exact ofReal_integral_eq_lintegral_ofReal (hcont_Icc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ => by
            have hρpos : 0 < ρ := by linarith [hρ.1]
            positivity)
      rw [hrad_lint]
      refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ => ?_
      have hρpos : 0 < ρ := by linarith [hρ.1]
      rw [ENNReal.ofReal_mul hρpos.le]
      gcongr
      have hle := hcircle_lb ρ hρ
      have hθ_cont : Continuous (fun θ : ℝ => ‖deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
        have hφ_d' : DifferentiableOn ℂ (deriv φ₀) (Metric.ball 0 1) := hφ₀_diff.deriv Metric.isOpen_ball
        have hcont_c : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
        have h1' : Continuous (fun θ : ℝ => ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) :=
          hcont_c.inv₀ fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hρpos.ne') (Complex.exp_ne_zero _)
        have heq : (fun θ : ℝ => deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
            fun θ : ℝ => 1 - ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ 2 *
              deriv φ₀ (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) := by
          ext θ
          exact (hh_hd ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.trans hρ.1)).deriv
        have hdh_c : Continuous (fun θ : ℝ => deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
          rw [heq]
          exact continuous_const.sub ((h1'.pow 2).mul (hφ_d'.continuousOn.comp_continuous h1' fun θ => by
            rw [Metric.mem_ball, dist_zero_right, norm_inv]
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact inv_lt_one_of_one_lt₀ (hr.trans hρ.1)))
        exact hdh_c.norm.pow 2
      have hθ_eq : ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi,
            ‖deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) =
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (‖deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ∂volume := by
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          setLIntegral_congr Ioo_ae_eq_Ioc]
        exact ofReal_integral_eq_lintegral_ofReal hθ_cont.integrableOn_Ioc
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      rw [← hθ_eq]
      exact ENNReal.ofReal_le_ofReal hle
    set a : ℂ := b₁ / (R : ℂ) ^ 2
    set T : ℂ →ₗ[ℝ] ℂ := conjPerturbLM a
    set B_R : ℝ := R + (M + ‖b₁‖ ^ 2 + ‖b₁‖ * M) / R ^ 2
    have hB_R_nn : 0 ≤ B_R := by dsimp [B_R]; positivity
    have hfront_sub : frontier A ⊆ Metric.sphere (0 : ℂ) r ∪ Metric.sphere (0 : ℂ) R := by
      intro ζ hζ
      have hcl_sub : closure A ⊆ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
        refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_
        exact (isClosed_Ici.preimage continuous_norm).inter (isClosed_Iic.preimage continuous_norm)
      have hmem_cl := hcl_sub hζ.1
      have hnot_A : ζ ∉ A := by
        intro hmem; exact hζ.2 (hA_open.interior_eq.symm ▸ hmem)
      simp only [A, Set.mem_ofPred_eq, not_and_or, not_lt] at hnot_A
      simp only [Set.mem_union, Metric.mem_sphere, dist_zero_right]
      rcases hnot_A with hle | hge
      · exact Or.inl (le_antisymm hle hmem_cl.1)
      · exact Or.inr (le_antisymm hmem_cl.2 hge)
    have hT_bd_front : ∀ ζ ∈ frontier A, ‖T (h ζ)‖ ≤ B_R := by
      intro ζ hζ
      have hnorm_a : ‖a‖ = ‖b₁‖ / R ^ 2 := by
        simp [a, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
      have hnorm_a_le1 : ‖a‖ ≤ 1 := by
        rw [hnorm_a, div_le_one (by positivity : 0 < R ^ 2)]
        nlinarith [norm_nonneg b₁, hM_nn]
      rcases hfront_sub hζ with hsr | hsR
      · have hle_Kr : ‖h ζ‖ ≤ K_r := hmax_r ⟨ζ, hsr, rfl⟩
        have hTle : ‖T (h ζ)‖ ≤ (1 + ‖a‖) * ‖h ζ‖ := by
          dsimp only [T, conjPerturbLM, LinearMap.coe_mk, AddHom.coe_mk]
          calc ‖h ζ - a * starRingEnd ℂ (h ζ)‖
              ≤ ‖h ζ‖ + ‖a * starRingEnd ℂ (h ζ)‖ := norm_sub_le _ _
            _ = (1 + ‖a‖) * ‖h ζ‖ := by rw [norm_mul, Complex.norm_conj]; ring
        have hBR_ge_R : R ≤ B_R := by
          dsimp [B_R]; linarith [div_nonneg (by positivity : 0 ≤ M + ‖b₁‖ ^ 2 + ‖b₁‖ * M) (sq_nonneg R)]
        nlinarith [norm_nonneg (h ζ)]
      · rw [Metric.mem_sphere, dist_zero_right] at hsR
        have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
        have hinv_mem : ζ⁻¹ ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_inv, hsR]
          rw [inv_le_iff_one_le_mul₀ hR_pos]; linarith
        have herr : ‖φ₀ ζ⁻¹ - b₁ * ζ⁻¹‖ ≤ M / R ^ 2 := by
          have := hM_bd ζ⁻¹ hinv_mem
          rw [norm_inv, hsR, inv_pow, ← div_eq_mul_inv] at this
          exact this
        have hcancel : b₁ * ζ⁻¹ - a * starRingEnd ℂ ζ = 0 := by
          have hmul : ζ * starRingEnd ℂ ζ = (R : ℂ) ^ 2 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hsR]; push_cast; rfl
          have hconj_eq : starRingEnd ℂ ζ = (R : ℂ) ^ 2 * ζ⁻¹ := by
            calc starRingEnd ℂ ζ = ζ⁻¹ * (ζ * starRingEnd ℂ ζ) := by rw [← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]
              _ = (R : ℂ) ^ 2 * ζ⁻¹ := by rw [hmul, mul_comm]
          dsimp only [a]
          rw [hconj_eq]
          have hR2_ne : (R : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR_pos.ne')
          calc b₁ * ζ⁻¹ - b₁ / (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 * ζ⁻¹)
              = b₁ * ζ⁻¹ - (b₁ / (R : ℂ) ^ 2 * (R : ℂ) ^ 2) * ζ⁻¹ := by ring
            _ = b₁ * ζ⁻¹ - b₁ * ζ⁻¹ := by rw [div_mul_cancel₀ _ hR2_ne]
            _ = 0 := sub_self _
        have hdecomp : T (h ζ) = ζ + (φ₀ ζ⁻¹ - b₁ * ζ⁻¹) - a * starRingEnd ℂ (φ₀ ζ⁻¹) := by
          dsimp only [T, conjPerturbLM, LinearMap.coe_mk, AddHom.coe_mk, h]
          rw [map_add]
          linear_combination hcancel
        have hφ_bd : ‖φ₀ ζ⁻¹‖ ≤ ‖b₁‖ / R + M / R ^ 2 := by
          calc ‖φ₀ ζ⁻¹‖ = ‖b₁ * ζ⁻¹ + (φ₀ ζ⁻¹ - b₁ * ζ⁻¹)‖ := by congr 1; ring
            _ ≤ ‖b₁ * ζ⁻¹‖ + ‖φ₀ ζ⁻¹ - b₁ * ζ⁻¹‖ := norm_add_le _ _
            _ ≤ ‖b₁‖ / R + M / R ^ 2 := by
              rw [norm_mul, norm_inv, hsR, ← div_eq_mul_inv]
              linarith
        rw [hdecomp]
        calc ‖ζ + (φ₀ ζ⁻¹ - b₁ * ζ⁻¹) - a * starRingEnd ℂ (φ₀ ζ⁻¹)‖
            ≤ ‖ζ + (φ₀ ζ⁻¹ - b₁ * ζ⁻¹)‖ + ‖a * starRingEnd ℂ (φ₀ ζ⁻¹)‖ := norm_sub_le _ _
          _ ≤ ‖ζ‖ + ‖φ₀ ζ⁻¹ - b₁ * ζ⁻¹‖ + ‖a‖ * ‖φ₀ ζ⁻¹‖ := by
              rw [norm_mul, Complex.norm_conj]
              linarith [norm_add_le ζ (φ₀ ζ⁻¹ - b₁ * ζ⁻¹)]
          _ ≤ R + M / R ^ 2 + (‖b₁‖ / R ^ 2) * (‖b₁‖ / R + M / R ^ 2) := by
              rw [hsR, hnorm_a]
              nlinarith [div_nonneg (norm_nonneg b₁) (sq_nonneg R)]
          _ ≤ B_R := by
              dsimp only [B_R]
              have hR_ge1 : 1 ≤ R := by linarith
              have h1 : ‖b₁‖ / R ≤ ‖b₁‖ := div_le_self (norm_nonneg b₁) hR_ge1
              have h2 : M / R ^ 2 ≤ M := div_le_self hM_nn (by nlinarith)
              have h3 : (‖b₁‖ / R ^ 2) * (‖b₁‖ / R + M / R ^ 2) ≤ (‖b₁‖ / R ^ 2) * (‖b₁‖ + M) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (norm_nonneg b₁) (sq_nonneg R))
              have h4 : M / R ^ 2 + (‖b₁‖ / R ^ 2) * (‖b₁‖ + M) = (M + ‖b₁‖ ^ 2 + ‖b₁‖ * M) / R ^ 2 := by ring
              linarith
    have hT_sub : T '' (h '' A) ⊆ Metric.closedBall (0 : ℂ) B_R := by
      rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hTh0 : T (h ζ) = 0
      · rw [hTh0, norm_zero]; exact hB_R_nn
      · set u : ℂ := T (h ζ) / (‖T (h ζ)‖ : ℂ)
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hTh0),
            div_self (norm_pos_iff.mpr hTh0).ne']
        have hre_id : ∀ w : ℂ,
            (starRingEnd ℂ u * T w).re = ((starRingEnd ℂ u - u * starRingEnd ℂ a) * w).re := fun w => by
          dsimp only [T, conjPerturbLM, LinearMap.coe_mk, AddHom.coe_mk]
          have hconj_re : (starRingEnd ℂ u * (a * starRingEnd ℂ w)).re = (u * starRingEnd ℂ a * w).re := by
            rw [← Complex.conj_re (u * starRingEnd ℂ a * w)]
            simp only [map_mul, Complex.conj_conj, mul_assoc]
          rw [mul_sub, Complex.sub_re, sub_mul, Complex.sub_re, hconj_re]
        set c : ℂ := starRingEnd ℂ u - u * starRingEnd ℂ a
        have hA_bdd : Bornology.IsBounded A :=
          Metric.isBounded_ball.subset (fun z hz => by rw [Metric.mem_ball, dist_zero_right]; exact hz.2)
        have hcl_sub : closure A ⊆ {z : ℂ | 1 < ‖z‖} := by
          have hcl_r : closure A ⊆ {z : ℂ | r ≤ ‖z‖} :=
            closure_minimal (fun w hw => hw.1.le) (isClosed_Ici.preimage continuous_norm)
          exact fun z hz => hr.trans_le (hcl_r hz)
        have hdiff_cl : DiffContOnCl ℂ (fun z => Complex.exp (c * h z)) A := by
          have hdiff_open : DifferentiableOn ℂ (fun z => Complex.exp (c * h z)) {z : ℂ | 1 < ‖z‖} :=
            fun z hz => (((hh_hd z hz).const_mul c).cexp).differentiableAt.differentiableWithinAt
          exact ⟨hdiff_open.mono (fun z hz => hr.trans hz.1), hdiff_open.continuousOn.mono hcl_sub⟩
        have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hA_bdd hdiff_cl
          (C := Real.exp B_R) (fun z hz => by
            rw [Complex.norm_exp, ← hre_id (h z)]
            refine Real.exp_le_exp.mpr ?_
            calc (starRingEnd ℂ u * T (h z)).re ≤ ‖starRingEnd ℂ u * T (h z)‖ := Complex.re_le_norm _
              _ = ‖T (h z)‖ := by rw [norm_mul, Complex.norm_conj, hu_norm, one_mul]
              _ ≤ B_R := hT_bd_front z hz)
          (subset_closure hζ)
        rw [Complex.norm_exp, ← hre_id (h ζ)] at hmax
        have hle_re : (starRingEnd ℂ u * T (h ζ)).re ≤ B_R := Real.exp_le_exp.mp hmax
        have hlhs_eq : (starRingEnd ℂ u * T (h ζ)).re = ‖T (h ζ)‖ := by
          dsimp only [u]
          rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
          have hpos : (‖T (h ζ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hTh0).ne'
          have hsimp : (‖T (h ζ)‖ : ℂ) ^ 2 / (‖T (h ζ)‖ : ℂ) = (‖T (h ζ)‖ : ℂ) := by
            field_simp [hpos]
          rw [hsimp, Complex.ofReal_re]
        linarith
    have hdet_pos : 0 < 1 - ‖b₁‖ ^ 2 / R ^ 4 := by
      have h1 : ‖b₁‖ ^ 2 < R ^ 4 := by
        have hbR : ‖b₁‖ < R := by linarith [norm_nonneg b₁, hM_nn]
        have h1' : ‖b₁‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hbR (norm_nonneg b₁) two_ne_zero
        have hR2_le : R ^ 2 ≤ R ^ 4 := by
          have h1R2 : 1 ≤ R ^ 2 := by nlinarith
          have : R ^ 4 = R ^ 2 * R ^ 2 := by ring
          nlinarith
        linarith
      have : ‖b₁‖ ^ 2 / R ^ 4 < 1 := (div_lt_one (by positivity : 0 < R ^ 4)).mpr h1
      linarith
    have hdet_T : |T.det| = 1 - ‖b₁‖ ^ 2 / R ^ 4 := by
      dsimp only [T]
      rw [det_conjPerturbLM]
      have hna : ‖a‖ ^ 2 = ‖b₁‖ ^ 2 / R ^ 4 := by
        simp [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, div_pow]
        ring
      rw [hna, abs_of_pos hdet_pos]
    have hvol_chain : ENNReal.ofReal ((1 - ‖b₁‖ ^ 2 / R ^ 4) *
          (Real.pi * (R ^ 2 - r ^ 2) + Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2))) ≤
        ENNReal.ofReal (Real.pi * B_R ^ 2) := by
      calc ENNReal.ofReal ((1 - ‖b₁‖ ^ 2 / R ^ 4) *
              (Real.pi * (R ^ 2 - r ^ 2) + Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2)))
          = ENNReal.ofReal |T.det| *
              ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2) + Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2)) := by
            rw [hdet_T, ENNReal.ofReal_mul hdet_pos.le]
        _ ≤ ENNReal.ofReal |T.det| * (volume : Measure ℂ) (h '' A) := by
            rw [hvol_eq]; gcongr
        _ = (volume : Measure ℂ) (T '' (h '' A)) := (volume.addHaar_image_linearMap T (h '' A)).symm
        _ ≤ (volume : Measure ℂ) (Metric.closedBall (0 : ℂ) B_R) := measure_mono hT_sub
        _ = ENNReal.ofReal (Real.pi * B_R ^ 2) := volume_closedBall_complex 0 hB_R_nn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_chain
  by_contra hlt; push Not at hlt
  set ε : ℝ := ‖b₁‖ ^ 2 / r ^ 2 - r ^ 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  set C₀ : ℝ := M + ‖b₁‖ ^ 2 + ‖b₁‖ * M
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  set R : ℝ := max (max (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4)) + 1)
      ((4 * ‖b₁‖ ^ 2 + 4 * C₀ + 4 * C₀ ^ 2 + 4 * ‖b₁‖ ^ 2 * r ^ 2 + 4 * ‖b₁‖ ^ 4 / r ^ 2 + 4) / ε + 4)
  have hR_big : max (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4)) < R := by
    have := le_max_left (max (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4)) + 1)
      ((4 * ‖b₁‖ ^ 2 + 4 * C₀ + 4 * C₀ ^ 2 + 4 * ‖b₁‖ ^ 2 * r ^ 2 + 4 * ‖b₁‖ ^ 4 / r ^ 2 + 4) / ε + 4)
    linarith
  have hR_eps : (4 * ‖b₁‖ ^ 2 + 4 * C₀ + 4 * C₀ ^ 2 + 4 * ‖b₁‖ ^ 2 * r ^ 2 + 4 * ‖b₁‖ ^ 4 / r ^ 2 + 4) / ε < R := by
    have := le_max_right (max (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4)) + 1)
      ((4 * ‖b₁‖ ^ 2 + 4 * C₀ + 4 * C₀ ^ 2 + 4 * ‖b₁‖ ^ 2 * r ^ 2 + 4 * ‖b₁‖ ^ 4 / r ^ 2 + 4) / ε + 4)
    linarith
  have hR1 : 1 < R := by
    have h4 := le_max_right (2 * r) 4
    have h4' := le_max_left (max (2 * r) 4) (max (2 * K_r + 2) (2 * ‖b₁‖ + 2 * M + 4))
    linarith
  have hineq := hR_ineq R hR_big
  have hpi_div : (1 - ‖b₁‖ ^ 2 / R ^ 4) * ((R ^ 2 - r ^ 2) + ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2)) ≤
      (R + C₀ / R ^ 2) ^ 2 := by
    have hfac : Real.pi * ((1 - ‖b₁‖ ^ 2 / R ^ 4) * ((R ^ 2 - r ^ 2) + ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2))) =
        (1 - ‖b₁‖ ^ 2 / R ^ 4) * (Real.pi * (R ^ 2 - r ^ 2) + Real.pi * ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2)) := by ring
    exact le_of_mul_le_mul_left (by rw [hfac]; exact hineq) Real.pi_pos
  have hR_pos : 0 < R := by linarith
  have hinv_le1 : (R ^ 2)⁻¹ ≤ R⁻¹ := by
    rw [inv_le_inv₀ (by positivity) hR_pos]; nlinarith
  have hinv4_le1 : (R ^ 4)⁻¹ ≤ R⁻¹ := by
    rw [inv_le_inv₀ (by positivity) hR_pos]
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR4 : R ^ 2 ≤ R ^ 4 := by
      have : R ^ 4 = (R ^ 2) ^ 2 := by ring
      nlinarith
    linarith
  have hbound_err : ε ≤ (2 * ‖b₁‖ ^ 2 + 2 * C₀ + C₀ ^ 2 + ‖b₁‖ ^ 4 / r ^ 2) / R := by
    have hexp_lhs : (1 - ‖b₁‖ ^ 2 / R ^ 4) * ((R ^ 2 - r ^ 2) + ‖b₁‖ ^ 2 * (r⁻¹ ^ 2 - R⁻¹ ^ 2)) =
        R ^ 2 + ε - 2 * ‖b₁‖ ^ 2 / R ^ 2 + ‖b₁‖ ^ 2 * r ^ 2 / R ^ 4 - ‖b₁‖ ^ 4 / (r ^ 2 * R ^ 4) +
          ‖b₁‖ ^ 4 / R ^ 6 := by
      dsimp only [ε]
      field_simp [hR_pos.ne', (by linarith : r ≠ 0)]
      ring
    have hexp_rhs : (R + C₀ / R ^ 2) ^ 2 = R ^ 2 + 2 * C₀ / R + C₀ ^ 2 / R ^ 4 := by
      field_simp [hR_pos.ne']; ring
    rw [hexp_lhs, hexp_rhs] at hpi_div
    have h1 : 2 * ‖b₁‖ ^ 2 / R ^ 2 ≤ 2 * ‖b₁‖ ^ 2 / R := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [sq_nonneg ‖b₁‖]
    have h2 : C₀ ^ 2 / R ^ 4 ≤ C₀ ^ 2 / R := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [sq_nonneg C₀]
    have h3 : ‖b₁‖ ^ 4 / (r ^ 2 * R ^ 4) ≤ (‖b₁‖ ^ 4 / r ^ 2) / R := by
      rw [div_div, div_eq_mul_inv, div_eq_mul_inv]
      have : (r ^ 2 * R ^ 4)⁻¹ ≤ (r ^ 2 * R)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        have hR2 : R ≤ R ^ 2 := by nlinarith
        have hR4 : R ≤ R ^ 4 := by
          have : R ^ 4 = (R ^ 2) ^ 2 := by ring
          nlinarith
        nlinarith [sq_nonneg r]
      nlinarith [pow_nonneg (norm_nonneg b₁) 4]
    have h4 : 0 ≤ ‖b₁‖ ^ 2 * r ^ 2 / R ^ 4 := by positivity
    have h5 : 0 ≤ ‖b₁‖ ^ 4 / R ^ 6 := by positivity
    have hsum : (2 * ‖b₁‖ ^ 2 + 2 * C₀ + C₀ ^ 2 + ‖b₁‖ ^ 4 / r ^ 2) / R =
        2 * ‖b₁‖ ^ 2 / R + 2 * C₀ / R + C₀ ^ 2 / R + (‖b₁‖ ^ 4 / r ^ 2) / R := by ring
    linarith
  have hstrict : (2 * ‖b₁‖ ^ 2 + 2 * C₀ + C₀ ^ 2 + ‖b₁‖ ^ 4 / r ^ 2) / R < ε := by
    rw [div_lt_iff₀ hR_pos]
    have h1 := (div_lt_iff₀ hε_pos).mp hR_eps
    rw [mul_comm R ε] at h1
    have hnn1 : 0 ≤ ‖b₁‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ C₀ ^ 2 := sq_nonneg _
    have hnn3 : 0 ≤ ‖b₁‖ ^ 2 * r ^ 2 := by positivity
    have hnn4 : 0 ≤ ‖b₁‖ ^ 4 / r ^ 2 := by positivity
    have hdiv4 : 4 * ‖b₁‖ ^ 4 / r ^ 2 = 4 * (‖b₁‖ ^ 4 / r ^ 2) := by ring
    linarith
  linarith

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
