import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.BrownianBuriedPoints.OrderedVisits.KoebeArea

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe

open MeasureTheory Set Topology Filter Metric Complex
open scoped ENNReal NNReal Real

noncomputable section

set_option maxHeartbeats 600000 in
/-- Bieberbach second-coefficient theorem (`|a₂| ≤ 2`, i.e. `‖f'' 0‖ ≤ 4`). -/
lemma bieberbach_a2 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    ‖deriv (deriv f) 0‖ ≤ 4 := by
  let g : ℂ → ℂ := dslope f 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (differentiableOn_dslope (Metric.ball_mem_nhds 0 zero_lt_one)).mpr hf
  have hg0 : g 0 = 1 := by simp [g, dslope_same, hf'0]
  have hf_eq_g : ∀ w ∈ Metric.ball (0 : ℂ) 1, f w = w * g w := fun w _ => by
    have := sub_smul_dslope f 0 w
    simp [hf0] at this; exact this.symm
  have hg_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0 := by
    intro w hw hgw0
    by_cases hw0 : w = 0
    · subst hw0; rw [hg0] at hgw0; exact one_ne_zero hgw0
    · have hfw : f w = f 0 := by rw [hf_eq_g w hw, hgw0, mul_zero, hf0]
      exact hw0 (hinj hw (Metric.mem_ball_self zero_lt_one) hfw)
  have hderiv2 : deriv (deriv f) 0 = 2 * deriv g 0 := by
    have hev : deriv f =ᶠ[𝓝 (0 : ℂ)] fun w => g w + w * deriv g w := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
      have hhd_g := (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
      have hhd_mul : HasDerivAt (fun u => u * g u) (g w + w * deriv g w) w :=
        ((hasDerivAt_id w).mul hhd_g).congr_deriv (by simp only [id_eq]; ring)
      have hhd_f : HasDerivAt f (g w + w * deriv g w) w := by
        refine hhd_mul.congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
        exact hf_eq_g u hu
      exact hhd_f.deriv
    have hhd_rhs : HasDerivAt (fun w => g w + w * deriv g w)
        (deriv g 0 + (1 * deriv g 0 + 0 * deriv (deriv g) 0)) 0 := by
      have hg_d0 := (hg_diff.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one)).hasDerivAt
      have hg'_d0 := ((hg_diff.deriv Metric.isOpen_ball).differentiableAt
        (Metric.ball_mem_nhds 0 zero_lt_one)).hasDerivAt
      exact hg_d0.add ((hasDerivAt_id 0).mul hg'_d0)
    have hhd_df : HasDerivAt (deriv f) (2 * deriv g 0) 0 := by
      have : deriv g 0 + (1 * deriv g 0 + 0 * deriv (deriv g) 0) = 2 * deriv g 0 := by ring
      rw [this] at hhd_rhs
      exact hhd_rhs.congr_of_eventuallyEq hev
    exact hhd_df.deriv
  have hlogderiv : DifferentiableOn ℂ (fun w => deriv g w / g w) (Metric.ball 0 1) :=
    (hg_diff.deriv Metric.isOpen_ball).div hg_diff hg_ne
  obtain ⟨L, hL0, hLderiv⟩ := hlogderiv.isExactOn_ball.with_val_at 0 0
  have hLexp : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L w) = g w := by
    have hconst : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (-L w) * g w = Complex.exp (-L 0) * g 0 := by
      intro w hw
      have hdiff0 : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun t => Complex.exp (-L t) * g t) 0 u := by
        intro u hu
        have hLu := hLderiv u hu
        have hgu := (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu)).hasDerivAt
        have hd := (hLu.neg.cexp).mul hgu
        convert hd using 1
        have hne := hg_ne u hu
        field_simp [hne]; ring
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_ball 0 1)
        (fun u hu => (hdiff0 u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, (hdiff0 u hu).hasFDerivAt.fderiv]
          simp)
        hw (Metric.mem_ball_self zero_lt_one)
    intro w hw
    have h1 := hconst w hw
    rw [hL0, neg_zero, Complex.exp_zero, hg0, mul_one, Complex.exp_neg] at h1
    have hexp_ne : Complex.exp (L w) ≠ 0 := Complex.exp_ne_zero _
    calc Complex.exp (L w) = Complex.exp (L w) * ((Complex.exp (L w))⁻¹ * g w) := by rw [h1, mul_one]
      _ = g w := by rw [← mul_assoc, mul_inv_cancel₀ hexp_ne, one_mul]
  let q : ℂ → ℂ := fun w => Complex.exp (L w / 2)
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
    fun w hw => (hLderiv w hw).differentiableAt.differentiableWithinAt
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := (hL_diff.div_const 2).cexp
  have hq0 : q 0 = 1 := by simp [q, hL0]
  have hq_ne : ∀ w, q w ≠ 0 := fun w => Complex.exp_ne_zero _
  have hq_sq : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w ^ 2 = g w := fun w hw => by
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    have : (2 : ℕ) * (L w / 2) = L w := by push_cast; ring
    rw [this, hLexp w hw]
  have hq_hd0 : HasDerivAt q (deriv g 0 / 2) 0 := by
    have hL0' := hLderiv 0 (Metric.mem_ball_self zero_lt_one)
    rw [hg0, div_one] at hL0'
    have h1 := (hL0'.div_const 2).cexp
    simpa [q, hL0] using h1
  let s : ℂ → ℂ := fun u => u * q (u ^ 2)
  have hs_inj : Set.InjOn s (Metric.ball 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁2 : u₁ ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hu₁ ⊢
      rw [norm_pow]; nlinarith [norm_nonneg u₁]
    have hu₂2 : u₂ ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hu₂ ⊢
      rw [norm_pow]; nlinarith [norm_nonneg u₂]
    have hf_eq : f (u₁ ^ 2) = f (u₂ ^ 2) := by
      rw [hf_eq_g _ hu₁2, hf_eq_g _ hu₂2, ← hq_sq _ hu₁2, ← hq_sq _ hu₂2]
      calc u₁ ^ 2 * q (u₁ ^ 2) ^ 2 = (s u₁) ^ 2 := by dsimp [s]; ring
        _ = (s u₂) ^ 2 := by rw [heq]
        _ = u₂ ^ 2 * q (u₂ ^ 2) ^ 2 := by dsimp [s]; ring
    have hsq_eq : u₁ ^ 2 = u₂ ^ 2 := hinj hu₁2 hu₂2 hf_eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with rfl | rfl
    · rfl
    · have hs_neg : s (-u₂) = -s u₂ := by dsimp [s]; simp
      rw [hs_neg] at heq
      have hs0 : s u₂ = 0 := by linear_combination -heq / 2
      have hu₂0 : u₂ = 0 := (mul_eq_zero.mp hs0).resolve_right (hq_ne _)
      simp [hu₂0]
  let qInv : ℂ → ℂ := fun u => (q u)⁻¹
  have hqInv_diff : DifferentiableOn ℂ qInv (Metric.ball 0 1) := hq_diff.inv (fun w _ => hq_ne w)
  let ψ : ℂ → ℂ := dslope qInv 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (differentiableOn_dslope (Metric.ball_mem_nhds 0 zero_lt_one)).mpr hqInv_diff
  let φ : ℂ → ℂ := fun w => w * ψ (w ^ 2)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) := by
    refine differentiableOn_id.mul (hψ_diff.comp (differentiableOn_pow 2) fun w hw => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_pow]; nlinarith [norm_nonneg w]
  have hφ_eq : ∀ ζ : ℂ, 1 < ‖ζ‖ → ζ + φ ζ⁻¹ = (s ζ⁻¹)⁻¹ := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    have h1 : (ζ⁻¹) ^ 2 * ψ ((ζ⁻¹) ^ 2) = qInv ((ζ⁻¹) ^ 2) - qInv 0 := by
      have := sub_smul_dslope qInv 0 ((ζ⁻¹) ^ 2)
      simpa using this
    have hqInv0 : qInv 0 = 1 := by simp [qInv, hq0]
    rw [hqInv0] at h1
    dsimp only [φ, s, qInv] at h1 ⊢
    calc ζ + ζ⁻¹ * ψ (ζ⁻¹ ^ 2) = ζ * (1 + ζ⁻¹ ^ 2 * ψ (ζ⁻¹ ^ 2)) := by field_simp [hζ0]
      _ = ζ * (q (ζ⁻¹ ^ 2))⁻¹ := by rw [h1]; ring
      _ = (ζ⁻¹ * q (ζ⁻¹ ^ 2))⁻¹ := by rw [mul_inv, inv_inv]
  have hinj_h : Set.InjOn (fun ζ : ℂ => ζ + φ ζ⁻¹) {ζ : ℂ | 1 < ‖ζ‖} := by
    intro ζ₁ h₁ ζ₂ h₂ heq
    dsimp only at heq
    rw [hφ_eq ζ₁ h₁, hφ_eq ζ₂ h₂] at heq
    have hs_eq : s ζ₁⁻¹ = s ζ₂⁻¹ := inv_injective heq
    have hb₁ : ζ₁⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ h₁
    have hb₂ : ζ₂⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ h₂
    exact inv_injective (hs_inj hb₁ hb₂ hs_eq)
  have hgron := gronwall_area_b1 hφ_diff hinj_h
  have hφ_deriv0 : deriv φ 0 = -deriv (deriv f) 0 / 4 := by
    have hψ_at : DifferentiableAt ℂ (fun w => ψ (w ^ 2)) 0 := by
      have h1 : DifferentiableAt ℂ ψ ((0 : ℂ) ^ 2) := by
        simpa using hψ_diff.differentiableAt (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
      exact h1.comp (0 : ℂ) ((differentiableAt_id : DifferentiableAt ℂ (fun w : ℂ => w) 0).pow 2)
    have hhd : HasDerivAt φ (1 * ψ (0 ^ 2) + 0 * deriv (fun w => ψ (w ^ 2)) 0) 0 :=
      (hasDerivAt_id 0).mul hψ_at.hasDerivAt
    have hderiv_φ : deriv φ 0 = ψ 0 := by simpa using hhd.deriv
    have hψ0 : ψ 0 = deriv qInv 0 := dslope_same qInv 0
    have hqInv_hd : HasDerivAt qInv (-(deriv g 0 / 2) / (1 : ℂ) ^ 2) 0 :=
      (hq_hd0.inv (hq_ne 0)).congr_deriv (by rw [hq0])
    have hderiv_qInv : deriv qInv 0 = -(deriv g 0 / 2) / (1 : ℂ) ^ 2 := hqInv_hd.deriv
    rw [hderiv_φ, hψ0, hderiv_qInv, hderiv2]
    ring
  rw [hφ_deriv0, norm_div, norm_neg] at hgron
  have hnorm4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hnorm4, div_le_one (by norm_num)] at hgron
  exact hgron

/-- Koebe 1/4 Theorem: if `f` is holomorphic and injective on `ball 0 1` with `f 0 = 0`, `f' 0 = 1`,
then `ball 0 (1 / 4) ⊆ f '' ball 0 1`. -/
lemma koebe_quarter {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    Metric.ball (0 : ℂ) (1 / 4) ⊆ f '' Metric.ball 0 1 := by
  intro w hw
  by_contra hnot
  have hw0 : w ≠ 0 := by
    intro h0; subst h0; exact hnot ⟨0, Metric.mem_ball_self zero_lt_one, hf0⟩
  have hsub_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, w - f z ≠ 0 := fun z hz heq =>
    hnot ⟨z, hz, (sub_eq_zero.mp heq).symm⟩
  let F : ℂ → ℂ := fun z => w * f z / (w - f z)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (hf.const_mul w).div ((differentiableOn_const w).sub hf) hsub_ne
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only [F] at heq
    have h1 := hsub_ne z₁ hz₁
    have h2 := hsub_ne z₂ hz₂
    have hcross : w * f z₁ * (w - f z₂) = w * f z₂ * (w - f z₁) := (div_eq_div_iff h1 h2).mp heq
    have hdiff0 : w ^ 2 * (f z₁ - f z₂) = 0 := by linear_combination hcross
    have hfeq : f z₁ = f z₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left (pow_ne_zero 2 hw0))
    exact hinj hz₁ hz₂ hfeq
  have hF0 : F 0 = 0 := by simp [F, hf0]
  have hF_hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt F (w ^ 2 * deriv f z / (w - f z) ^ 2) z := by
    intro z hz
    have hfz := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd : HasDerivAt F _ z :=
      (hfz.const_mul w).div ((hasDerivAt_const z w).sub hfz) (hsub_ne z hz)
    refine hd.congr_deriv ?_
    have hne := hsub_ne z hz
    field_simp [hne]; ring
  have hF'0 : deriv F 0 = 1 := by
    have h := (hF_hd 0 (Metric.mem_ball_self zero_lt_one)).deriv
    rw [hf0, hf'0, sub_zero] at h
    rw [h]; field_simp [hw0]
  have hF''0 : deriv (deriv F) 0 = deriv (deriv f) 0 + 2 / w := by
    have hev : deriv F =ᶠ[𝓝 (0 : ℂ)] fun z => w ^ 2 * deriv f z / (w - f z) ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      exact (hF_hd z hz).deriv
    have hf0_d := (hf.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one)).hasDerivAt
    have hf'0_d := ((hf.deriv Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds 0 zero_lt_one)).hasDerivAt
    have hnum : HasDerivAt (fun z => w ^ 2 * deriv f z) (w ^ 2 * deriv (deriv f) 0) 0 :=
      hf'0_d.const_mul (w ^ 2)
    have hden : HasDerivAt (fun z => (w - f z) ^ 2) (2 * (w - f 0) * (-deriv f 0)) 0 := by
      have hsub := (hasDerivAt_const (0 : ℂ) w).sub hf0_d
      have hpow := hsub.pow 2
      refine hpow.congr_deriv ?_
      simp [pow_one]
    have hquot := hnum.div hden (pow_ne_zero 2 (by simpa [hf0] using hw0))
    have hhd : HasDerivAt (deriv F) (deriv (deriv f) 0 + 2 / w) 0 := by
      refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hf0, hf'0, sub_zero]
      field_simp [hw0]; ring
    exact hhd.deriv
  have hb1 := bieberbach_a2 hf hinj hf0 hf'0
  have hb2 := bieberbach_a2 hF_diff hF_inj hF0 hF'0
  rw [hF''0] at hb2
  have h2w : ‖(2 : ℂ) / w‖ ≤ 8 := by
    calc ‖(2 : ℂ) / w‖ = ‖(deriv (deriv f) 0 + 2 / w) - deriv (deriv f) 0‖ := by congr 1; ring
      _ ≤ ‖deriv (deriv f) 0 + 2 / w‖ + ‖deriv (deriv f) 0‖ := norm_sub_le _ _
      _ ≤ 4 + 4 := add_le_add hb2 hb1
      _ = 8 := by norm_num
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (norm_pos_iff.mpr hw0)] at h2w
  rw [Metric.mem_ball, dist_zero_right] at hw
  linarith

/-- Disk automorphism `φ_z u = (u + z) / (1 + conj z * u)` for `z ∈ ball 0 1`. -/
def diskMobius (z u : ℂ) : ℂ := (u + z) / (1 + starRingEnd ℂ z * u)

lemma diskMobius_denom_ne_zero {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) :
    1 + starRingEnd ℂ z * u ≠ 0 := by
  intro heq
  have h1 : ‖starRingEnd ℂ z * u‖ = 1 := by
    have : starRingEnd ℂ z * u = -1 := by linear_combination heq
    rw [this, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg z, norm_nonneg u]

lemma diskMobius_mem_ball {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) :
    diskMobius z u ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, diskMobius, norm_div]
  have hden_pos : 0 < ‖1 + starRingEnd ℂ z * u‖ :=
    norm_pos_iff.mpr (diskMobius_denom_ne_zero hz hu)
  rw [div_lt_one hden_pos]
  have hsq : ‖u + z‖ ^ 2 < ‖1 + starRingEnd ℂ z * u‖ ^ 2 := by
    have hid : ‖1 + starRingEnd ℂ z * u‖ ^ 2 - ‖u + z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hpos : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖u‖ ^ 2) :=
      mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg u])
    linarith
  nlinarith [norm_nonneg (u + z), norm_nonneg (1 + starRingEnd ℂ z * u)]

lemma diskMobius_left_inv {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) :
    diskMobius (-z) (diskMobius z u) = u := by
  have hneg : ‖-z‖ < 1 := by rwa [norm_neg]
  have hmem : ‖diskMobius z u‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using diskMobius_mem_ball hz hu
  have hd1 := diskMobius_denom_ne_zero hz hu
  have hd2 := diskMobius_denom_ne_zero hneg hmem
  dsimp only [diskMobius] at hd2 ⊢
  rw [map_neg] at hd2 ⊢
  rw [div_eq_iff hd2]
  have h1 : (u + z) / (1 + starRingEnd ℂ z * u) + -z =
      (u * (1 - starRingEnd ℂ z * z)) / (1 + starRingEnd ℂ z * u) := by
    rw [eq_div_iff hd1, add_mul, div_mul_cancel₀ _ hd1]; ring
  have h2 : 1 + -starRingEnd ℂ z * ((u + z) / (1 + starRingEnd ℂ z * u)) =
      (1 - starRingEnd ℂ z * z) / (1 + starRingEnd ℂ z * u) := by
    rw [eq_div_iff hd1, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd1]; ring
  rw [h1, h2]; ring

lemma diskMobius_bijOn {z : ℂ} (hz : ‖z‖ < 1) :
    Set.BijOn (diskMobius z) (Metric.ball 0 1) (Metric.ball 0 1) := by
  have hneg : ‖-z‖ < 1 := by rwa [norm_neg]
  refine ⟨fun u hu => diskMobius_mem_ball hz (by simpa [Metric.mem_ball, dist_zero_right] using hu),
    ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 : ‖u₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu₁
    have h2 : ‖u₂‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu₂
    rw [← diskMobius_left_inv hz h1, ← diskMobius_left_inv hz h2, heq]
  · intro w hw
    have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    refine ⟨diskMobius (-z) w, diskMobius_mem_ball hneg hw', ?_⟩
    simpa [neg_neg] using diskMobius_left_inv hneg hw'

lemma diskMobius_hasDerivAt {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) :
    HasDerivAt (diskMobius z) (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ z * u) ^ 2) u := by
  have hd_ne := diskMobius_denom_ne_zero hz hu
  have hnum : HasDerivAt (fun t => t + z) 1 u := (hasDerivAt_id u).add_const z
  have hden : HasDerivAt (fun t => 1 + starRingEnd ℂ z * t) (starRingEnd ℂ z) u :=
    ((hasDerivAt_const u (1 : ℂ)).add ((hasDerivAt_id u).const_mul (starRingEnd ℂ z))).congr_deriv (by ring)
  have hquot : HasDerivAt (diskMobius z) _ u := hnum.div hden hd_ne
  refine hquot.congr_deriv ?_
  have hzz : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  push_cast; rw [← hzz]; ring

/-- Key second-order Bieberbach bound at every interior point `z ∈ ball 0 1`:
`‖(1 - ‖z‖^2) * (f'' z / f' z) - 2 * conj z‖ ≤ 4`. -/
lemma koebe_second_deriv_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) z / deriv f z) - 2 * starRingEnd ℂ z‖ ≤ 4 := by
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_ne : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1z_pos.ne'
  have hfz_ne : deriv f z ≠ 0 := holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj hz
  set c : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv f z
  have hc_ne : c ≠ 0 := mul_ne_zero h1z_ne hfz_ne
  let F : ℂ → ℂ := fun u => (f (diskMobius z u) - f z) / c
  have hφ_diff : DifferentiableOn ℂ (diskMobius z) (Metric.ball 0 1) := fun u hu =>
    (diskMobius_hasDerivAt hz' (by simpa [Metric.mem_ball, dist_zero_right] using hu)).differentiableAt.differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    ((hf.comp hφ_diff (diskMobius_bijOn hz').mapsTo).sub (differentiableOn_const _)).div_const c
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only [F] at heq
    have hfeq : f (diskMobius z u₁) = f (diskMobius z u₂) :=
      sub_left_inj.mp ((div_left_inj₀ hc_ne).mp heq)
    exact (diskMobius_bijOn hz').injOn hu₁ hu₂
      (hinj ((diskMobius_bijOn hz').mapsTo hu₁) ((diskMobius_bijOn hz').mapsTo hu₂) hfeq)
  have hφ0 : diskMobius z 0 = z := by simp [diskMobius]
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hF_hd : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt F (deriv f (diskMobius z u) *
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ z * u) ^ 2) / c) u := by
    intro u hu
    have hu' : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have h1 := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (diskMobius_mem_ball hz' hu'))).hasDerivAt
    have h2 := diskMobius_hasDerivAt hz' hu'
    exact ((h1.comp u h2).sub_const (f z)).div_const c
  have hF'0 : deriv F 0 = 1 := by
    have h := (hF_hd 0 (Metric.mem_ball_self zero_lt_one)).deriv
    rw [hφ0] at h
    simp only [mul_zero, add_zero, one_pow, div_one] at h
    rw [h]; dsimp only [c]; field_simp [h1z_ne, hfz_ne]
  have hF''0 : deriv (deriv F) 0 =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) z / deriv f z) - 2 * starRingEnd ℂ z := by
    have hev : deriv F =ᶠ[𝓝 (0 : ℂ)] fun u =>
        deriv f (diskMobius z u) * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ z * u) ^ 2) / c := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with u hu
      exact (hF_hd u hu).deriv
    have hd1 : HasDerivAt (fun u => deriv f (diskMobius z u))
        (deriv (deriv f) z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) 0 := by
      have hfa := ((hf.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      rw [← hφ0] at hfa
      have hφa := diskMobius_hasDerivAt hz' (by simp : ‖(0 : ℂ)‖ < 1)
      exact (hfa.comp (0 : ℂ) hφa).congr_deriv (by simp [hφ0])
    have hd2 : HasDerivAt (fun u => ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ z * u) ^ 2)
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (-2 * starRingEnd ℂ z)) 0 := by
      have hlin : HasDerivAt (fun u : ℂ => 1 + starRingEnd ℂ z * u) (starRingEnd ℂ z) 0 :=
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ z))).congr_deriv (by ring)
      have hden : HasDerivAt (fun u : ℂ => (1 + starRingEnd ℂ z * u) ^ 2) (2 * starRingEnd ℂ z) 0 := by
        have hpow := hlin.pow 2
        refine hpow.congr_deriv ?_; simp
      have hq := (hasDerivAt_const (0 : ℂ) ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)).div hden (by simp)
      refine hq.congr_deriv ?_; simp
    have hprod := (hd1.mul hd2).div_const c
    have hhd : HasDerivAt (deriv F)
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) z / deriv f z) - 2 * starRingEnd ℂ z) 0 := by
      refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hφ0]
      simp only [mul_zero, add_zero, one_pow, div_one]
      dsimp only [c]
      field_simp [h1z_ne, hfz_ne]; ring
    exact hhd.deriv
  have hb := bieberbach_a2 hF_diff hF_inj hF0 hF'0
  rwa [hF''0] at hb

set_option maxHeartbeats 600000 in
/-- Koebe Distortion Theorem (derivative bounds on `ball 0 1`). -/
lemma koebe_distortion_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((1 - ‖z‖) / (1 + ‖z‖) ^ 3) * ‖deriv f 0‖ ≤ ‖deriv f z‖ ∧
    ‖deriv f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖) ^ 3) * ‖deriv f 0‖ := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  set r : ℝ := ‖z‖
  set u : ℂ := z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos, div_self hz_pos.ne']
  have hru : (r : ℂ) * u = z := by
    dsimp only [u]; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
  let L : ℝ → ℝ := fun t => Real.log ‖deriv f ((t : ℂ) * u)‖
  have htu_mem : ∀ t ∈ Set.Icc (0 : ℝ) r, (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1, hu_norm, mul_one]
    exact ht.2.trans_lt hz_lt1
  have hL_hd : ∀ t ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt L ((u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re) t := by
    intro t ht
    set w : ℂ := (t : ℂ) * u
    have hw : w ∈ Metric.ball (0 : ℂ) 1 := htu_mem t ht
    have hf'w_ne : deriv f w ≠ 0 := holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj hw
    have hcurve : HasDerivAt (fun s : ℝ => deriv f ((s : ℂ) * u)) (deriv (deriv f) w * u) t := by
      have hf' := ((hf.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
      have hc := (hf'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      refine hc.congr_deriv ?_
      simp [mul_comm]
    have hnsq : HasDerivAt (fun s : ℝ => ‖deriv f ((s : ℂ) * u)‖ ^ 2)
        (2 * (starRingEnd ℂ (deriv f w) * (deriv (deriv f) w * u)).re) t := by
      have hre : HasDerivAt (fun s : ℝ => (deriv f ((s : ℂ) * u)).re) (deriv (deriv f) w * u).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcurve
      have him : HasDerivAt (fun s : ℝ => (deriv f ((s : ℂ) * u)).im) (deriv (deriv f) w * u).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcurve
      have hsq : HasDerivAt (fun s : ℝ => (deriv f ((s : ℂ) * u)).re ^ 2 + (deriv f ((s : ℂ) * u)).im ^ 2)
          (2 * (deriv f w).re * (deriv (deriv f) w * u).re + 2 * (deriv f w).im * (deriv (deriv f) w * u).im) t := by
        have h1 := hre.pow 2
        have h2 := him.pow 2
        refine (h1.add h2).congr_deriv ?_
        simp [pow_one]; ring
      have heq_fn : (fun s : ℝ => ‖deriv f ((s : ℂ) * u)‖ ^ 2) =
          fun s : ℝ => (deriv f ((s : ℂ) * u)).re ^ 2 + (deriv f ((s : ℂ) * u)).im ^ 2 := by
        ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [heq_fn]
      refine hsq.congr_deriv ?_
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hlog_sq : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log (‖deriv f ((s : ℂ) * u)‖ ^ 2))
        ((1 / 2 : ℝ) * (2 * (starRingEnd ℂ (deriv f w) * (deriv (deriv f) w * u)).re / ‖deriv f w‖ ^ 2)) t :=
      (hnsq.log (by positivity : ‖deriv f w‖ ^ 2 ≠ 0)).const_mul (1 / 2)
    have hL_eq : L = fun s : ℝ => (1 / 2 : ℝ) * Real.log (‖deriv f ((s : ℂ) * u)‖ ^ 2) := by
      ext s; dsimp only [L]; rw [Real.log_pow]; ring
    rw [hL_eq]
    refine hlog_sq.congr_deriv ?_
    have hquot_re : (u * (deriv (deriv f) w / deriv f w)).re =
        (starRingEnd ℂ (deriv f w) * (deriv (deriv f) w * u)).re / ‖deriv f w‖ ^ 2 := by
      have hmul : starRingEnd ℂ (deriv f w) * deriv f w = ((‖deriv f w‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hdiv_eq : u * (deriv (deriv f) w / deriv f w) =
          (starRingEnd ℂ (deriv f w) * (deriv (deriv f) w * u)) / ((‖deriv f w‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hmul]
        have hconj_ne : starRingEnd ℂ (deriv f w) ≠ 0 := (map_ne_zero _).mpr hf'w_ne
        field_simp [hf'w_ne, hconj_ne]
      rw [hdiv_eq, Complex.div_ofReal_re]
    rw [hquot_re]; ring
  have hL'_bd : ∀ t ∈ Set.Icc (0 : ℝ) r,
      (2 * t - 4) / (1 - t ^ 2) ≤ (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re ∧
      (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re ≤ (2 * t + 4) / (1 - t ^ 2) := by
    intro t ht
    have ht1 : t < 1 := ht.2.trans_lt hz_lt1
    have h1t_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
    have hnorm_tu : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hu_norm, mul_one]
    have h2 := koebe_second_deriv_bound hf hinj (htu_mem t ht)
    rw [hnorm_tu] at h2
    have hu_conj : u * starRingEnd ℂ u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
    have hmul_u : ‖((1 - t ^ 2 : ℝ) : ℂ) * (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))) -
        ((2 * t : ℝ) : ℂ)‖ ≤ 4 := by
      have heq : ((1 - t ^ 2 : ℝ) : ℂ) * (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))) -
          ((2 * t : ℝ) : ℂ) =
          u * (((1 - t ^ 2 : ℝ) : ℂ) * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u)) -
            2 * starRingEnd ℂ ((t : ℂ) * u)) := by
        rw [map_mul, Complex.conj_ofReal]
        calc _ = u * ((1 - t ^ 2 : ℝ) : ℂ) * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u)) -
              2 * (t : ℂ) * (u * starRingEnd ℂ u) := by rw [hu_conj]; push_cast; ring
          _ = _ := by ring
      rw [heq, norm_mul, hu_norm, one_mul]
      exact h2
    have habs_re : |(1 - t ^ 2) * (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re - 2 * t| ≤ 4 := by
      have hre_eq : (((1 - t ^ 2 : ℝ) : ℂ) * (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))) -
          ((2 * t : ℝ) : ℂ)).re =
          (1 - t ^ 2) * (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re - 2 * t := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [← hre_eq]
      exact (Complex.abs_re_le_norm _).trans hmul_u
    rw [abs_le] at habs_re
    constructor
    · rw [div_le_iff₀ h1t_pos]; linarith
    · rw [le_div_iff₀ h1t_pos]; linarith
  let A_lo : ℝ → ℝ := fun t => Real.log ((1 - t) / (1 + t) ^ 3)
  let A_hi : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t) ^ 3)
  have hAlo_hd : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt A_lo ((2 * t - 4) / (1 - t ^ 2)) t := by
    intro t ht
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m.ne').congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)
    have h2 : HasDerivAt (fun s : ℝ => 3 * Real.log (1 + s)) (3 / (1 + t)) t :=
      ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1p.ne').const_mul 3).congr_deriv
        (by simp only [Pi.add_apply, id_eq]; ring)
    have hev : A_lo =ᶠ[𝓝 t] fun s => Real.log (1 - s) - 3 * Real.log (1 + s) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo (-1 : ℝ) 1 by constructor <;> linarith)] with s hs
      have hs1 : 0 < 1 - s := by linarith [hs.2]
      have hs2 : 0 < 1 + s := by linarith [hs.1]
      dsimp only [A_lo]
      rw [Real.log_div hs1.ne' (pow_ne_zero 3 hs2.ne'), Real.log_pow]; ring
    refine ((h1.sub h2).congr_of_eventuallyEq hev).congr_deriv ?_
    have h1t2 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [h1t2]; field_simp [h1m.ne', h1p.ne']; ring
  have hAhi_hd : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt A_hi ((2 * t + 4) / (1 - t ^ 2)) t := by
    intro t ht
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1p.ne').congr_deriv
        (by simp only [Pi.add_apply, id_eq]; ring)
    have h2 : HasDerivAt (fun s : ℝ => 3 * Real.log (1 - s)) (-3 / (1 - t)) t :=
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m.ne').const_mul 3).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)
    have hev : A_hi =ᶠ[𝓝 t] fun s => Real.log (1 + s) - 3 * Real.log (1 - s) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo (-1 : ℝ) 1 by constructor <;> linarith)] with s hs
      have hs1 : 0 < 1 - s := by linarith [hs.2]
      have hs2 : 0 < 1 + s := by linarith [hs.1]
      dsimp only [A_hi]
      rw [Real.log_div hs2.ne' (pow_ne_zero 3 hs1.ne'), Real.log_pow]; ring
    refine ((h1.sub h2).congr_of_eventuallyEq hev).congr_deriv ?_
    have h1t2 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [h1t2]; field_simp [h1m.ne', h1p.ne']; ring
  have hmono_lo : MonotoneOn (fun t => L t - A_lo t) (Set.Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun t ht => ((hL_hd t ht).sub (hAlo_hd t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hL_hd t (interior_subset ht)).sub (hAlo_hd t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    have hd : HasDerivAt (fun s => L s - A_lo s)
        ((u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re - (2 * t - 4) / (1 - t ^ 2)) t :=
      (hL_hd t ht').sub (hAlo_hd t ht')
    rw [hd.deriv]
    linarith [(hL'_bd t ht').1]
  have hmono_hi : MonotoneOn (fun t => A_hi t - L t) (Set.Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun t ht => ((hAhi_hd t ht).sub (hL_hd t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hAhi_hd t (interior_subset ht)).sub (hL_hd t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    have hd : HasDerivAt (fun s => A_hi s - L s)
        ((2 * t + 4) / (1 - t ^ 2) - (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re) t :=
      (hAhi_hd t ht').sub (hL_hd t ht')
    rw [hd.deriv]
    linarith [(hL'_bd t ht').2]
  have hlo := hmono_lo ⟨le_rfl, hz_pos.le⟩ ⟨hz_pos.le, le_rfl⟩ hz_pos.le
  have hhi := hmono_hi ⟨le_rfl, hz_pos.le⟩ ⟨hz_pos.le, le_rfl⟩ hz_pos.le
  have hL0 : L 0 = Real.log ‖deriv f 0‖ := by simp [L]
  have hLr : L r = Real.log ‖deriv f z‖ := by simp [L, hru]
  have hAlo0 : A_lo 0 = 0 := by simp [A_lo]
  have hAhi0 : A_hi 0 = 0 := by simp [A_hi]
  have hf'0_pos : 0 < ‖deriv f 0‖ :=
    norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj (Metric.mem_ball_self zero_lt_one))
  have hf'z_pos : 0 < ‖deriv f z‖ :=
    norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj hz)
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  constructor
  · have hle : Real.log (((1 - r) / (1 + r) ^ 3) * ‖deriv f 0‖) ≤ Real.log ‖deriv f z‖ := by
      rw [Real.log_mul (by positivity) hf'0_pos.ne']
      dsimp only at hlo; rw [hL0, hLr, hAlo0] at hlo; dsimp only [A_lo] at hlo; linarith
    exact (Real.log_le_log_iff (by positivity) hf'z_pos).mp hle
  · have hle : Real.log ‖deriv f z‖ ≤ Real.log (((1 + r) / (1 - r) ^ 3) * ‖deriv f 0‖) := by
      rw [Real.log_mul (by positivity) hf'0_pos.ne']
      dsimp only at hhi; rw [hL0, hLr, hAhi0] at hhi; dsimp only [A_hi] at hhi; linarith
    exact (Real.log_le_log_iff hf'z_pos (by positivity)).mp hle

/-- Koebe Growth Theorem: `‖f z - f 0‖ ≤ (‖z‖ / (1 - ‖z‖)^2) * ‖deriv f 0‖` on `ball 0 1`. -/
lemma koebe_growth_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (‖z‖ / (1 - ‖z‖) ^ 2) * ‖deriv f 0‖ := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  set r : ℝ := ‖z‖
  set u : ℂ := z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos, div_self hz_pos.ne']
  have hru : (r : ℂ) * u = z := by
    dsimp only [u]; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
  have htu_mem : ∀ t ∈ Set.uIcc (0 : ℝ) r, (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := fun t ht => by
    rw [Set.uIcc_of_le hz_pos.le] at ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1, hu_norm, mul_one]
    exact ht.2.trans_lt hz_lt1
  have hftc : (∫ t in (0 : ℝ)..r, deriv f ((t : ℂ) * u) * u) = f z - f 0 := by
    have hhd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (fun s : ℝ => f ((s : ℂ) * u)) (deriv f ((t : ℂ) * u) * u) t := fun t ht => by
      have hf' := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (htu_mem t ht))).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
      have hc := (hf'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      refine hc.congr_deriv ?_; simp [mul_comm]
    have hcont : ContinuousOn (fun t : ℝ => deriv f ((t : ℂ) * u) * u) (Set.uIcc 0 r) :=
      ((hf.deriv Metric.isOpen_ball).continuousOn.comp
        ((Complex.continuous_ofReal.mul continuous_const).continuousOn) htu_mem).mul continuousOn_const
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hcont.intervalIntegrable
    simpa [hru] using h
  rw [← hftc]
  have hcont_g : ContinuousOn (fun t : ℝ => ((1 + t) / (1 - t) ^ 3) * ‖deriv f 0‖) (Set.uIcc 0 r) := by
    refine ((continuousOn_const.add continuousOn_id).div
      ((continuousOn_const.sub continuousOn_id).pow 3) fun t ht => ?_).mul continuousOn_const
    rw [Set.uIcc_of_le hz_pos.le] at ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    exact pow_ne_zero 3 h1mt.ne'
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := (0 : ℝ)) (b := r) hz_pos.le
    (f := fun t : ℝ => deriv f ((t : ℂ) * u) * u)
    (g := fun t : ℝ => ((1 + t) / (1 - t) ^ 3) * ‖deriv f 0‖)
    (ae_of_all _ fun t ht => by
      have htm : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht.1.le, hu_norm, mul_one]
        exact ht.2.trans_lt hz_lt1
      have hnt : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le, hu_norm, mul_one]
      rw [norm_mul, hu_norm, mul_one]
      have hkd := (koebe_distortion_deriv hf hinj htm).2
      rwa [hnt] at hkd)
    hcont_g.intervalIntegrable
  have hint_g : (∫ t in (0 : ℝ)..r, ((1 + t) / (1 - t) ^ 3) * ‖deriv f 0‖) =
      (r / (1 - r) ^ 2) * ‖deriv f 0‖ := by
    have hhd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (fun s : ℝ => (s / (1 - s) ^ 2) * ‖deriv f 0‖)
          (((1 + t) / (1 - t) ^ 3) * ‖deriv f 0‖) t := fun t ht => by
      rw [Set.uIcc_of_le hz_pos.le] at ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hden : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
        have hsub := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        refine (hsub.pow 2).congr_deriv ?_; simp [pow_one]
      have hq : HasDerivAt (fun s : ℝ => (s / (1 - s) ^ 2) * ‖deriv f 0‖)
          (((1 * (1 - t) ^ 2 - t * (-2 * (1 - t))) / ((1 - t) ^ 2) ^ 2) * ‖deriv f 0‖) t :=
        ((hasDerivAt_id t).div hden (pow_ne_zero 2 h1mt.ne')).mul_const ‖deriv f 0‖
      refine hq.congr_deriv ?_
      field_simp [h1mt.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hcont_g.intervalIntegrable]
    simp
  linarith

/-- Koebe 1/4 boundary distance lower bound: for `f` holomorphic and injective on `ball 0 1`,
at every `z ∈ ball 0 1`, `ball (f z) ((1/4) * (1 - ‖z‖^2) * ‖deriv f z‖) ⊆ f '' ball 0 1`. -/
lemma koebe_quarter_ball_subset {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Metric.ball (f z) ((1 / 4) * (1 - ‖z‖ ^ 2) * ‖deriv f z‖) ⊆ f '' Metric.ball 0 1 := by
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_ne : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1z_pos.ne'
  have hfz_ne : deriv f z ≠ 0 := holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj hz
  set c : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv f z
  have hc_ne : c ≠ 0 := mul_ne_zero h1z_ne hfz_ne
  let F : ℂ → ℂ := fun u => (f (diskMobius z u) - f z) / c
  have hφ_diff : DifferentiableOn ℂ (diskMobius z) (Metric.ball 0 1) := fun u hu =>
    (diskMobius_hasDerivAt hz' (by simpa [Metric.mem_ball, dist_zero_right] using hu)).differentiableAt.differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    ((hf.comp hφ_diff (diskMobius_bijOn hz').mapsTo).sub (differentiableOn_const _)).div_const c
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only [F] at heq
    have hfeq : f (diskMobius z u₁) = f (diskMobius z u₂) :=
      sub_left_inj.mp ((div_left_inj₀ hc_ne).mp heq)
    exact (diskMobius_bijOn hz').injOn hu₁ hu₂
      (hinj ((diskMobius_bijOn hz').mapsTo hu₁) ((diskMobius_bijOn hz').mapsTo hu₂) hfeq)
  have hφ0 : diskMobius z 0 = z := by simp [diskMobius]
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hF'0 : deriv F 0 = 1 := by
    have h1 := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [← hφ0] at h1
    have h2 := diskMobius_hasDerivAt hz' (by simp : ‖(0 : ℂ)‖ < 1)
    have hd : HasDerivAt F (deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / c) 0 := by
      simpa [hφ0] using ((h1.comp (0 : ℂ) h2).sub_const (f z)).div_const c
    rw [hd.deriv]; dsimp only [c]; field_simp [h1z_ne, hfz_ne]
  have hkq := koebe_quarter hF_diff hF_inj hF0 hF'0
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hc_norm : ‖c‖ = (1 - ‖z‖ ^ 2) * ‖deriv f z‖ := by
    dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1z_pos]
  have hmem : (w - f z) / c ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, hc_norm,
      div_lt_iff₀ (mul_pos h1z_pos (norm_pos_iff.mpr hfz_ne))]
    linarith
  obtain ⟨u, hu, hFu⟩ := hkq hmem
  refine ⟨diskMobius z u, (diskMobius_bijOn hz').mapsTo hu, ?_⟩
  dsimp only [F] at hFu
  exact sub_left_inj.mp ((div_left_inj₀ hc_ne).mp hFu)

/-- Koebe 1/4 distance lower bound in terms of `Metric.infDist`. -/
lemma koebe_infDist_lower {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1))
    (hne : (f '' Metric.ball 0 1)ᶜ.Nonempty)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 4) * (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ Metric.infDist (f z) (f '' Metric.ball 0 1)ᶜ := by
  rw [Metric.le_infDist hne]
  intro w hw
  by_contra hlt; push Not at hlt
  have hmem : w ∈ Metric.ball (f z) ((1 / 4) * (1 - ‖z‖ ^ 2) * ‖deriv f z‖) := by
    rw [Metric.mem_ball, dist_comm]; exact hlt
  exact hw (koebe_quarter_ball_subset hf hinj hz hmem)

/-- Schwarz lemma upper bound on any embedded ball `ball (f z) R ⊆ f '' ball 0 1`,
plus hyperbolic contraction on `ball (f z) R`. -/
lemma schwarz_ball_bounds {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {R : ℝ} (hR : 0 < R)
    (hsub : Metric.ball (f z) R ⊆ f '' Metric.ball 0 1) :
    R ≤ (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ∧
    ∀ y ∈ Metric.ball (f z) R,
      ‖diskMobius (-z) (Function.invFunOn f (Metric.ball 0 1) y)‖ ≤ ‖y - f z‖ / R := by
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hneg : ‖-z‖ < 1 := by rwa [norm_neg]
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hW_open : IsOpen (f '' Metric.ball 0 1) :=
    holo_isOpen_image Metric.isOpen_ball Metric.isOpen_ball subset_rfl hf hinj
  have hbij : Set.BijOn f (Metric.ball 0 1) (f '' Metric.ball 0 1) :=
    ⟨Set.mapsTo_image f _, hinj, Set.surjOn_image f _⟩
  obtain ⟨hbij_inv, hleft, _, _, hinv_diff, hinv_deriv⟩ :=
    holo_inv_differentiableOn Metric.isOpen_ball hW_open hf hbij
  set fInv := Function.invFunOn f (Metric.ball 0 1)
  let ψ : ℂ → ℂ := fun u => diskMobius (-z) (fInv (f z + (R : ℂ) * u))
  have hmaps_ball : Set.MapsTo (fun u : ℂ => f z + (R : ℂ) * u) (Metric.ball 0 1) (Metric.ball (f z) R) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
    nlinarith
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := by
    have hφ_diff : DifferentiableOn ℂ (diskMobius (-z)) (Metric.ball 0 1) := fun w hw =>
      (diskMobius_hasDerivAt hneg (by simpa [Metric.mem_ball, dist_zero_right] using hw)).differentiableAt.differentiableWithinAt
    have hlin_diff : DifferentiableOn ℂ (fun u : ℂ => f z + (R : ℂ) * u) (Metric.ball 0 1) :=
      (differentiableOn_const _).add (differentiableOn_id.const_mul (R : ℂ))
    exact hφ_diff.comp (hinv_diff.comp hlin_diff (hmaps_ball.mono_right hsub))
      (fun u hu => hbij_inv.mapsTo (hsub (hmaps_ball hu)))
  have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun u hu =>
    (diskMobius_bijOn hneg).mapsTo (hbij_inv.mapsTo (hsub (hmaps_ball hu)))
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    rw [mul_zero, add_zero, hleft z hz]
    simp [diskMobius]
  have hschwarz_norm : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖ψ u‖ ≤ ‖u‖ := fun u hu =>
    Complex.norm_le_norm_of_mapsTo_ball hψ_diff (hψ_maps.mono_right Metric.ball_subset_closedBall) hψ0
      (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  have hschwarz_deriv : ‖deriv ψ 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hψ_diff
      (by simpa [hψ0] using hψ_maps.mono_right Metric.ball_subset_closedBall) zero_lt_one
  have hψ_deriv0 : deriv ψ 0 = (R : ℂ) / (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv f z) := by
    have h1 : HasDerivAt (fun u : ℂ => f z + (R : ℂ) * u) (R : ℂ) 0 :=
      ((hasDerivAt_const (0 : ℂ) (f z)).add ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ))).congr_deriv (by ring)
    have hfz_mem : f z ∈ f '' Metric.ball 0 1 := ⟨z, hz, rfl⟩
    have h2 : HasDerivAt fInv (deriv f z)⁻¹ (f z) := by
      have := (hinv_diff.differentiableAt (hW_open.mem_nhds hfz_mem)).hasDerivAt
      rw [hinv_deriv (f z) hfz_mem, hleft z hz] at this
      exact this
    have h3 : HasDerivAt (diskMobius (-z)) (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) z := by
      have h := diskMobius_hasDerivAt hneg hz'
      have hden : 1 + starRingEnd ℂ (-z) * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_neg, neg_mul, ← sub_eq_add_neg, Complex.conj_mul']
        push_cast; rfl
      rw [norm_neg, hden] at h
      have h1z_ne : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1z_pos.ne'
      refine h.congr_deriv ?_
      field_simp [h1z_ne]
    have hcomp : HasDerivAt ψ (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((deriv f z)⁻¹ * (R : ℂ))) 0 := by
      have h2' : HasDerivAt fInv (deriv f z)⁻¹ (f z + (R : ℂ) * 0) := by rw [mul_zero, add_zero]; exact h2
      have h21 : HasDerivAt (fInv ∘ fun u : ℂ => f z + (R : ℂ) * u) ((deriv f z)⁻¹ * (R : ℂ)) 0 :=
        h2'.comp (0 : ℂ) h1
      have hval : (fInv ∘ fun u : ℂ => f z + (R : ℂ) * u) 0 = z := by
        simp only [Function.comp_apply, mul_zero, add_zero, hleft z hz]
      have h3' : HasDerivAt (diskMobius (-z)) (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹)
          ((fInv ∘ fun u : ℂ => f z + (R : ℂ) * u) 0) := by
        rwa [hval]
      exact h3'.comp (0 : ℂ) h21
    rw [hcomp.deriv]; ring
  constructor
  · rw [hψ_deriv0, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hR, abs_of_pos h1z_pos] at hschwarz_deriv
    have hfz_pos : 0 < ‖deriv f z‖ :=
      norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj hz)
    exact (div_le_one (mul_pos h1z_pos hfz_pos)).mp hschwarz_deriv
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    set u : ℂ := (y - f z) / (R : ℂ)
    have hu_mem : u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_lt_one hR]
      exact hy
    have hval : f z + (R : ℂ) * u = y := by
      dsimp only [u]; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']; ring
    have hle := hschwarz_norm u hu_mem
    dsimp only [ψ] at hle
    rw [hval] at hle
    dsimp only [u] at hle
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hle
    exact hle

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
