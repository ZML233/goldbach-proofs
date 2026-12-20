import Conjectures.BrownianBuriedPoints.Landing.RiemannMap
import Conjectures.BrownianBuriedPoints.Landing.PassReduction
import Conjectures.BrownianBuriedPoints.Landing.ThreeStage
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingMain

open Complex Set Topology Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_closure_iff
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open Conjectures.BrownianBuriedPoints.LandingAux
open Conjectures.BrownianBuriedPoints.LandingRiemannMap
open Conjectures.BrownianBuriedPoints.LandingMakarovMGF
open Conjectures.BrownianBuriedPoints.LandingHarmonicLaw
open Conjectures.BrownianBuriedPoints.LandingStolzCone
open Conjectures.BrownianBuriedPoints.LandingPassReduction
open Conjectures.BrownianBuriedPoints.LandingSliceBudget
open Conjectures.BrownianBuriedPoints.LandingThreeStage
open scoped ENNReal NNReal Real

noncomputable section

/-! ### 6. Constructors for `MakarovSliceData` (Case 1 Bounded & Case 2 Inverted) -/

private lemma cayleyInv_mem_uhp (θ : ℝ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyInv θ w ∈ uhp := by
  obtain ⟨z, hz, rfl⟩ := (cayley_bijOn θ).surjOn hw
  rwa [cayley_inv_left θ hz]

private lemma cayley_inv_right (θ : ℝ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayley θ (cayleyInv θ w) = w := by
  obtain ⟨z, hz, rfl⟩ := (cayley_bijOn θ).surjOn hw
  rw [cayley_inv_left θ hz]

private lemma cayleyInv_differentiableOn (θ : ℝ) :
    DifferentiableOn ℂ (cayleyInv θ) (Metric.ball 0 1) := by
  intro w hw
  have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hden : 1 + Complex.exp (-Complex.I * (θ : ℂ)) * w ≠ 0 := by
    intro h0
    have heq : Complex.exp (-Complex.I * (θ : ℂ)) * w = -1 := eq_neg_of_add_eq_zero_right h0
    have hnorm : ‖Complex.exp (-Complex.I * (θ : ℂ)) * w‖ = ‖w‖ := by
      rw [norm_mul, show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [heq, norm_neg, norm_one] at hnorm; linarith
  have hnum : DifferentiableAt ℂ (fun u : ℂ => Complex.I * (1 - Complex.exp (-Complex.I * (θ : ℂ)) * u)) w :=
    ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)).const_mul _
  have hbot : DifferentiableAt ℂ (fun u : ℂ => 1 + Complex.exp (-Complex.I * (θ : ℂ)) * u) w :=
    (differentiableAt_const _).add (differentiableAt_id.const_mul _)
  exact (hnum.div hbot hden).differentiableWithinAt

private lemma frontier_connectedComponentIn_subset {S : Set ℂ} (hS : IsClosed S) (x : ℂ) :
    frontier (connectedComponentIn Sᶜ x) ⊆ S := by
  intro q hq
  by_contra hq_notS
  have hΩ_open : IsOpen (connectedComponentIn Sᶜ x) := hS.isOpen_compl.connectedComponentIn
  have hq_open : IsOpen (connectedComponentIn Sᶜ q) := hS.isOpen_compl.connectedComponentIn
  have hq_mem : q ∈ connectedComponentIn Sᶜ q := mem_connectedComponentIn hq_notS
  obtain ⟨w, hw_cc, hw_Ω⟩ := mem_closure_iff.mp hq.1 (connectedComponentIn Sᶜ q) hq_open hq_mem
  have heq : connectedComponentIn Sᶜ q = connectedComponentIn Sᶜ x :=
    (connectedComponentIn_eq hw_cc).trans (connectedComponentIn_eq hw_Ω).symm
  exact hq.2 (hΩ_open.interior_eq.symm ▸ (heq ▸ hq_mem))

/-- **Case 1 constructor:** Builds `MakarovSliceData S x` when `connectedComponentIn Sᶜ x` is bounded. -/
def makarovSliceData_bounded {S : Set ℂ} (hS_comp : IsCompact S)
    {x : ℂ} (hbdd : Bornology.IsBounded (connectedComponentIn Sᶜ x))
    {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hψ : DifferentiableOn ℂ ψ (connectedComponentIn Sᶜ x))
    (hbij : Set.BijOn φ (Metric.ball 0 1) (connectedComponentIn Sᶜ x))
    (hleft : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w)
    (hright : ∀ w ∈ connectedComponentIn Sᶜ x, φ (ψ w) = w)
    {K : ℕ} {θ : ℝ} (hmak : MakarovGoodAt φ K θ) :
    MakarovSliceData S x := by
  set Ωx : Set ℂ := connectedComponentIn Sᶜ x
  have hΩ_open : IsOpen Ωx := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  have hfront_S : frontier Ωx ⊆ S := frontier_connectedComponentIn_subset hS_comp.isClosed x
  have hrad := makarovGoodAt_tendsto_radialLimit hΩ_open hφ hψ hbij hleft hmak
  have hψ_maps : ∀ w ∈ Ωx, ψ w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := hbij.surjOn hw
    rwa [hleft u hu]
  have hne_negI : ∀ z ∈ uhp, z ≠ -Complex.I := fun z hz h0 => by
    rw [h0] at hz; simp [uhp] at hz; linarith
  refine
    { U := Ωx
      hU_open := hΩ_open
      φ := φ
      ψ := ψ
      hφ := hφ
      hψ := hψ
      hbij := hbij
      hleft := hleft
      K := K
      θ := θ
      hmak := hmak
      z_p := -Complex.I
      Φ := fun z => φ (cayley θ z)
      Φ_inv := fun w => cayleyInv θ (ψ w)
      p := radialLimit φ θ
      hp_S := hfront_S hrad.2.1
      hΦ_holo := (hφ.comp (cayley_differentiableOn θ) (fun z hz => cayley_mem_ball θ hz)).mono Set.sdiff_subset
      hΦ_inv_cont := (cayleyInv_differentiableOn θ).continuousOn.comp hψ.continuousOn hψ_maps
      hΦ_bij := by
        refine ⟨fun z hz => hbij.mapsTo (cayley_mem_ball θ hz.1),
          fun z₁ hz₁ z₂ hz₂ hEq => (cayley_bijOn θ).injOn hz₁.1 hz₂.1
            (hbij.injOn (cayley_mem_ball θ hz₁.1) (cayley_mem_ball θ hz₂.1) hEq),
          fun w hw => ?_⟩
        obtain ⟨u, hu, rfl⟩ := hbij.surjOn hw
        exact ⟨cayleyInv θ u, ⟨cayleyInv_mem_uhp θ hu, hne_negI _ (cayleyInv_mem_uhp θ hu)⟩,
          by dsimp only; rw [cayley_inv_right θ hu]⟩
      hΦ_left := fun z hz => by rw [hleft _ (cayley_mem_ball θ hz.1), cayley_inv_left θ hz.1]
      hΦ_right := fun w hw => by rw [cayley_inv_right θ (hψ_maps w hw), hright w hw]
      α := 1
      hα_pos := zero_lt_one
      K_loc := K
      hK_loc := le_rfl
      hz_p_out := fun z hz _ => hne_negI z hz
      hΦ_dist_lo := fun ε hε0 hε1 j hj z hz_uhp hz_lo hz_hi hz_ang => by
        have hst := (stolz_slice_radius_bounds hΩ_open hφ hψ hbij hleft hmak hε0 hε1 hj hz_uhp hz_lo hz_hi hz_ang).1
        rw [one_mul]
        have h1 : (ε / Real.pi) ^ 16 ≤ (ε / Real.pi) ^ 7 :=
          pow_le_pow_of_le_one (div_nonneg hε0.le Real.pi_pos.le)
            ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])) (by norm_num)
        have h2 : Real.exp (-20) ≤ Real.exp (-3) / 4 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
          have h4 : (4 : ℝ) ≤ Real.exp 17 := by
            have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_269]
            rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 17).trans (pow_le_pow_left₀ (by norm_num) he 17)
          calc Real.exp (-20) * 4 ≤ Real.exp (-20) * Real.exp 17 :=
                mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
            _ = Real.exp (-3) := by rw [← Real.exp_add]; norm_num
        have h3 : Real.exp (-20) * (ε / Real.pi) ^ 16 ≤ Real.exp (-3) / 4 * (ε / Real.pi) ^ 7 :=
          mul_le_mul h2 h1 (pow_nonneg (div_nonneg hε0.le Real.pi_pos.le) 16) (by positivity)
        exact (mul_le_mul_of_nonneg_right h3 (dyadScale_pos hφ hbij.injOn θ j).le).trans hst
      hΦ_dist_hi := fun ε hε0 hε1 j hj z hz_uhp hz_lo hz_hi hz_ang => by
        have hst := (stolz_slice_radius_bounds hΩ_open hφ hψ hbij hleft hmak hε0 hε1 hj hz_uhp hz_lo hz_hi hz_ang).2
        rw [one_mul]
        have h1 : (Real.pi / ε) ^ 6 ≤ (Real.pi / ε) ^ 15 :=
          pow_le_pow_right₀ ((one_le_div hε0).mpr (by linarith [Real.pi_gt_three])) (by norm_num)
        have h2 : Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) ≤
            Real.exp (80000 * Real.log ((j : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) :=
          Real.exp_le_exp.mpr (by norm_num)
        have h3 := mul_le_mul h2 h1 (pow_nonneg (div_nonneg Real.pi_pos.le hε0.le) 6) (Real.exp_pos _).le
        exact hst.trans (mul_le_mul_of_nonneg_right h3 (dyadScale_pos hφ hbij.injOn θ j).le)
      hΦ_bdry := fun η hη => by
        let K_η : Set ℂ := {w ∈ Ωx | η ≤ Metric.infDist w S}
        have hK_eq : K_η = closure Ωx ∩ {w : ℂ | η ≤ Metric.infDist w S} := by
          ext w; simp only [K_η, Set.mem_ofPred_eq, Set.mem_inter_iff]
          refine ⟨fun h => ⟨subset_closure h.1, h.2⟩, fun ⟨hw_cl, hw_dist⟩ => ⟨?_, hw_dist⟩⟩
          have hw_notS : w ∉ S := fun hwS => by rw [Metric.infDist_zero_of_mem hwS] at hw_dist; linarith
          by_contra hnotΩ
          exact hw_notS (hfront_S ⟨hw_cl, by rwa [hΩ_open.interior_eq]⟩)
        have hK_comp : IsCompact K_η := by
          rw [hK_eq]
          exact hbdd.isCompact_closure.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt S))
        by_cases hne : K_η.Nonempty
        · obtain ⟨w₀, hw₀, hmax⟩ := hK_comp.exists_isMaxOn hne
            (continuous_norm.comp_continuousOn (hψ.continuousOn.mono fun _ h => h.1))
          have hr_lt : ‖ψ w₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hψ_maps w₀ hw₀.1
          refine ⟨‖ψ w₀‖, hr_lt, fun z hz hgt => ?_⟩
          by_contra hge; push Not at hge
          have hmem : φ (cayley θ z) ∈ K_η := ⟨hbij.mapsTo (cayley_mem_ball θ hz.1), hge⟩
          have hle : ‖ψ (φ (cayley θ z))‖ ≤ ‖ψ w₀‖ := hmax hmem
          rw [hleft _ (cayley_mem_ball θ hz.1)] at hle; linarith
        · refine ⟨0, zero_lt_one, fun z hz _ => ?_⟩
          by_contra hge; push Not at hge
          exact hne ⟨φ (cayley θ z), hbij.mapsTo (cayley_mem_ball θ hz.1), hge⟩ }

/-! #### Elementary half-disk ↔ UHP conformal map for Case 2 (Inverted) -/

private def halfDiskToUHP (v : ℂ) : ℂ := 4 * v / (1 - v) ^ 2

private def uhpToHalfDisk (w : ℂ) : ℂ :=
  (Complex.exp (Complex.log (1 + w) / 2) - 1) / (Complex.exp (Complex.log (1 + w) / 2) + 1)

private lemma halfDiskToUHP_im {v : ℂ} (_hv : ‖v‖ < 1) :
    (halfDiskToUHP v).im = 4 * (1 - ‖v‖ ^ 2) * v.im / ‖1 - v‖ ^ 4 := by
  unfold halfDiskToUHP
  rw [Complex.div_im, ← sub_div]
  have hden : Complex.normSq ((1 - v) ^ 2) = ‖1 - v‖ ^ 4 := by
    rw [← Complex.sq_norm, norm_pow, ← pow_mul]
  rw [hden]; congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma halfDiskToUHP_mem_uhp {v : ℂ} (hv_uhp : v ∈ uhp) (hv1 : ‖v‖ < 1) :
    halfDiskToUHP v ∈ uhp := by
  change 0 < (halfDiskToUHP v).im
  rw [halfDiskToUHP_im hv1]
  have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h, norm_one] at hv1; linarith)
  exact div_pos (mul_pos (mul_pos (by norm_num) (by nlinarith [norm_nonneg v])) hv_uhp)
    (pow_pos (norm_pos_iff.mpr h1v) 4)

private lemma halfDiskToUHP_hasDerivAt {v : ℂ} (h1v : 1 - v ≠ 0) :
    HasDerivAt halfDiskToUHP (4 * (1 + v) / (1 - v) ^ 3) v := by
  have hnum : HasDerivAt (fun u : ℂ => 4 * u) 4 v := by simpa using (hasDerivAt_id v).const_mul 4
  have hsub : HasDerivAt (fun u : ℂ => 1 - u) (-1) v := by simpa using (hasDerivAt_id v).const_sub 1
  have hbot : HasDerivAt (fun u : ℂ => (1 - u) ^ 2) (2 * (1 - v) ^ 1 * (-1)) v := hsub.pow 2
  exact (hnum.div hbot (pow_ne_zero 2 h1v)).congr_deriv (by field_simp [h1v]; ring)

private lemma uhpToHalfDisk_zeta_props {w : ℂ} (hw : w ∈ uhp) :
    let ζ := Complex.exp (Complex.log (1 + w) / 2)
    ζ ^ 2 = 1 + w ∧ 0 < ζ.re ∧ 0 < ζ.im := by
  intro ζ
  have h1w_im : 0 < (1 + w).im := by simpa [uhp] using hw
  have h1w_ne : 1 + w ≠ 0 := fun h0 => by rw [h0] at h1w_im; simp at h1w_im
  have hsq : ζ ^ 2 = 1 + w := by
    dsimp [ζ]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log h1w_ne]
  have harg_pos : 0 < Complex.arg (1 + w) := by
    have hsin : 0 < Real.sin (Complex.arg (1 + w)) := by
      rw [Complex.sin_arg]; exact div_pos h1w_im (norm_pos_iff.mpr h1w_ne)
    by_contra hle; push Not at hle
    have hnp : Real.sin (Complex.arg (1 + w)) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg (1 + w)).le
    linarith
  have harg_lt : Complex.arg (1 + w) < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi (1 + w)) fun heq => by
      have := (Complex.arg_eq_pi_iff.mp heq).2; linarith
  have hlog_im : (Complex.log (1 + w) / 2).im = Complex.arg (1 + w) / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  have hre : 0 < ζ.re := by
    dsimp [ζ]; rw [Complex.exp_re, hlog_im]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have him : 0 < ζ.im := by
    dsimp [ζ]; rw [Complex.exp_im, hlog_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  exact ⟨hsq, hre, him⟩

private lemma uhpToHalfDisk_mem {w : ℂ} (hw : w ∈ uhp) :
    uhpToHalfDisk w ∈ uhp ∧ ‖uhpToHalfDisk w‖ < 1 := by
  obtain ⟨_, hre, him⟩ := uhpToHalfDisk_zeta_props hw
  set ζ : ℂ := Complex.exp (Complex.log (1 + w) / 2)
  have hden : ζ + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  constructor
  · change 0 < ((ζ - 1) / (ζ + 1)).im
    rw [Complex.div_im, ← sub_div]
    have hnum : (ζ - 1).im * (ζ + 1).re - (ζ - 1).re * (ζ + 1).im = 2 * ζ.im := by simp; ring
    rw [hnum]; exact div_pos (by linarith) (Complex.normSq_pos.mpr hden)
  · unfold uhpToHalfDisk; change ‖(ζ - 1) / (ζ + 1)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
    have hsq_lt : ‖ζ - 1‖ ^ 2 < ‖ζ + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; linarith
    nlinarith [norm_nonneg (ζ - 1), norm_nonneg (ζ + 1)]

private lemma uhpToHalfDisk_diff : DifferentiableOn ℂ uhpToHalfDisk uhp := by
  intro w hw
  obtain ⟨_, hre, _⟩ := uhpToHalfDisk_zeta_props hw
  set ζ : ℂ := Complex.exp (Complex.log (1 + w) / 2)
  have h1w_im : 0 < (1 + w).im := by simpa [uhp] using hw
  have hden : ζ + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hd_log : DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 + u) / 2) w :=
    (((Complex.differentiableAt_log (Or.inr h1w_im.ne')).comp w
      ((differentiableAt_const _).add differentiableAt_id)).div_const 2)
  have hd_ζ : DifferentiableAt ℂ (fun u : ℂ => Complex.exp (Complex.log (1 + u) / 2)) w := hd_log.cexp
  exact ((hd_ζ.sub_const 1).div (hd_ζ.add_const 1) hden).differentiableWithinAt

private lemma halfDiskToUHP_uhpToHalfDisk {w : ℂ} (hw : w ∈ uhp) :
    halfDiskToUHP (uhpToHalfDisk w) = w := by
  obtain ⟨hsq, hre, _⟩ := uhpToHalfDisk_zeta_props hw
  set ζ : ℂ := Complex.exp (Complex.log (1 + w) / 2)
  have hden : ζ + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  unfold halfDiskToUHP uhpToHalfDisk
  have h1m : 1 - (ζ - 1) / (ζ + 1) = 2 / (ζ + 1) := by field_simp [hden]; ring
  rw [h1m]
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  calc 4 * ((ζ - 1) / (ζ + 1)) / (2 / (ζ + 1)) ^ 2 = (ζ - 1) * (ζ + 1) := by field_simp [hden, h2ne]; ring
    _ = ζ ^ 2 - 1 := by ring
    _ = w := by rw [hsq]; ring

private lemma uhpToHalfDisk_halfDiskToUHP {v : ℂ} (hv_uhp : v ∈ uhp) (hv1 : ‖v‖ < 1) :
    uhpToHalfDisk (halfDiskToUHP v) = v := by
  have hw_uhp : halfDiskToUHP v ∈ uhp := halfDiskToUHP_mem_uhp hv_uhp hv1
  obtain ⟨hsq, hζ_re, _⟩ := uhpToHalfDisk_zeta_props hw_uhp
  set ζ : ℂ := Complex.exp (Complex.log (1 + halfDiskToUHP v) / 2)
  have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h, norm_one] at hv1; linarith)
  set q₁ : ℂ := (1 + v) / (1 - v)
  have hq₁_sq : q₁ ^ 2 = 1 + halfDiskToUHP v := by
    dsimp [q₁, halfDiskToUHP]; field_simp [h1v]; ring
  have hq₁_re : 0 < q₁.re := by
    dsimp [q₁]; rw [Complex.div_re, ← add_div]
    have hnum : (1 + v).re * (1 - v).re + (1 + v).im * (1 - v).im = 1 - ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnum]; exact div_pos (by nlinarith [norm_nonneg v]) (Complex.normSq_pos.mpr h1v)
  have hζ_eq : ζ = q₁ := by
    have hmul0 : (ζ - q₁) * (ζ + q₁) = 0 := by
      calc (ζ - q₁) * (ζ + q₁) = ζ ^ 2 - q₁ ^ 2 := by ring
        _ = 0 := by rw [hsq, hq₁_sq, sub_self]
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso; have := congrArg Complex.re h2; simp at this; linarith
  unfold uhpToHalfDisk
  change (ζ - 1) / (ζ + 1) = v
  rw [hζ_eq]; dsimp [q₁]; field_simp [h1v]; ring

private def halfDiskPsi (r₀ : ℝ) (z : ℂ) : ℂ :=
  cayley 0 (halfDiskToUHP (z / (r₀ : ℂ)))

private lemma halfDiskPsi_mem {r₀ : ℝ} (hr₀_pos : 0 < r₀) {z : ℂ} (hz : z ∈ uhp) (hzn : ‖z‖ < r₀) :
    halfDiskPsi r₀ z ∈ Metric.ball (0 : ℂ) 1 := by
  have hv_uhp : z / (r₀ : ℂ) ∈ uhp := by
    change 0 < (z / (r₀ : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hz hr₀_pos
  have hv1 : ‖z / (r₀ : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, div_lt_one hr₀_pos]; exact hzn
  exact cayley_mem_ball 0 (halfDiskToUHP_mem_uhp hv_uhp hv1)

private lemma halfDiskPsi_hasDeriv {r₀ : ℝ} (hr₀_pos : 0 < r₀) {z : ℂ} (hz : z ∈ uhp) (hzn : ‖z‖ < r₀) :
    HasDerivAt (halfDiskPsi r₀) (deriv (cayley 0) (halfDiskToUHP (z / (r₀ : ℂ))) *
      (4 * (1 + z / (r₀ : ℂ)) / (1 - z / (r₀ : ℂ)) ^ 3 * (r₀ : ℂ)⁻¹)) z := by
  have hv_uhp : z / (r₀ : ℂ) ∈ uhp := by
    change 0 < (z / (r₀ : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hz hr₀_pos
  have hv1 : ‖z / (r₀ : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, div_lt_one hr₀_pos]; exact hzn
  have h1v : 1 - z / (r₀ : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h, norm_one] at hv1; linarith)
  have hd1 : HasDerivAt (fun u : ℂ => u / (r₀ : ℂ)) (r₀ : ℂ)⁻¹ z := by
    simpa using (hasDerivAt_id z).div_const (r₀ : ℂ)
  have hd2 : HasDerivAt (fun u : ℂ => halfDiskToUHP (u / (r₀ : ℂ)))
      (4 * (1 + z / (r₀ : ℂ)) / (1 - z / (r₀ : ℂ)) ^ 3 * (r₀ : ℂ)⁻¹) z :=
    HasDerivAt.comp (h₂ := halfDiskToUHP) (h := fun u : ℂ => u / (r₀ : ℂ)) z (halfDiskToUHP_hasDerivAt h1v) hd1
  have hc := cayley_hasDerivAt 0 (halfDiskToUHP_mem_uhp hv_uhp hv1); rw [← hc.deriv] at hc
  exact HasDerivAt.comp (h₂ := cayley 0) (h := fun u : ℂ => halfDiskToUHP (u / (r₀ : ℂ))) z hc hd2

private lemma halfDiskPsi_bounds {r₀ : ℝ} (hr₀_pos : 0 < r₀) {z : ℂ} (hz : z ∈ uhp) (hzn : ‖z‖ ≤ r₀ / 2) :
    (32 / 2187 : ℝ) / r₀ ≤ ‖deriv (halfDiskPsi r₀) z‖ ∧ ‖deriv (halfDiskPsi r₀) z‖ ≤ 96 / r₀ ∧
    ‖deriv (halfDiskPsi r₀) z‖ / (1 - ‖halfDiskPsi r₀ z‖ ^ 2) ≤ (3 / 2) / z.im ∧
    (2 / 3) * z.im ≤ (1 - ‖halfDiskPsi r₀ z‖ ^ 2) / ‖deriv (halfDiskPsi r₀) z‖ := by
  set v : ℂ := z / (r₀ : ℂ)
  have hv_uhp : v ∈ uhp := by change 0 < (z / (r₀ : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hz hr₀_pos
  have hv_le : ‖v‖ ≤ 1 / 2 := by
    dsimp [v]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, div_le_iff₀ hr₀_pos]; linarith
  have hv1 : ‖v‖ < 1 := by linarith
  have h1v_lo : 1 / 2 ≤ ‖1 - v‖ := by
    have := norm_sub_norm_le (1 : ℂ) v; rw [norm_one] at this; linarith
  have h1v_hi : ‖1 - v‖ ≤ 3 / 2 := by
    have := norm_sub_le (1 : ℂ) v; rw [norm_one] at this; linarith
  have h1pv_lo : 1 / 2 ≤ ‖1 + v‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-v); rw [norm_one, sub_neg_eq_add, norm_neg] at this; linarith
  have h1pv_hi : ‖1 + v‖ ≤ 3 / 2 := by
    have := norm_add_le (1 : ℂ) v; rw [norm_one] at this; linarith
  have h1m_lo : 3 / 4 ≤ 1 - ‖v‖ ^ 2 := by nlinarith only [hv_le, norm_nonneg v]
  have hs_uhp : halfDiskToUHP v ∈ uhp := halfDiskToUHP_mem_uhp hv_uhp hv1
  have hs_norm : ‖halfDiskToUHP v‖ ≤ 8 := by
    dsimp [halfDiskToUHP]; rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith only [hv_le, h1v_lo]
  have hI_s_lo : 1 ≤ ‖Complex.I + halfDiskToUHP v‖ := cayley_norm_denom_ge_one hs_uhp
  have hI_s_hi : ‖Complex.I + halfDiskToUHP v‖ ≤ 9 := by
    have := norm_add_le Complex.I (halfDiskToUHP v); rw [Complex.norm_I] at this; linarith
  have hd_eq : ‖deriv (halfDiskPsi r₀) z‖ = (2 / ‖Complex.I + halfDiskToUHP v‖ ^ 2) *
      (4 * ‖1 + v‖ / ‖1 - v‖ ^ 3 / r₀) := by
    rw [(halfDiskPsi_hasDeriv hr₀_pos hz (by linarith)).deriv, norm_mul, cayley_norm_deriv 0 hs_uhp,
      norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, ← div_eq_mul_inv]
  have h1 : (32 / 2187 : ℝ) / r₀ ≤ ‖deriv (halfDiskPsi r₀) z‖ := by
    rw [hd_eq]
    have ha : 2 / 81 ≤ 2 / ‖Complex.I + halfDiskToUHP v‖ ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hI_s_lo, hI_s_hi])
    have hb : 16 / 27 / r₀ ≤ 4 * ‖1 + v‖ / ‖1 - v‖ ^ 3 / r₀ := by
      refine div_le_div_of_nonneg_right ?_ hr₀_pos.le
      rw [div_le_div_iff₀ (by norm_num) (pow_pos (by linarith) 3)]
      have h3 : ‖1 - v‖ ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) h1v_hi 3
      nlinarith only [h1pv_lo, h3]
    calc (32 / 2187 : ℝ) / r₀ = (2 / 81) * (16 / 27 / r₀) := by ring
      _ ≤ _ := mul_le_mul ha hb (by positivity) (by positivity)
  have h2 : ‖deriv (halfDiskPsi r₀) z‖ ≤ 96 / r₀ := by
    rw [hd_eq]
    have ha : 2 / ‖Complex.I + halfDiskToUHP v‖ ^ 2 ≤ 2 :=
      div_le_self (by norm_num) (by nlinarith only [hI_s_lo])
    have hb : 4 * ‖1 + v‖ / ‖1 - v‖ ^ 3 / r₀ ≤ 48 / r₀ := by
      refine div_le_div_of_nonneg_right ?_ hr₀_pos.le
      rw [div_le_iff₀ (pow_pos (by linarith) 3)]
      have h3 : (1 / 2 : ℝ) ^ 3 ≤ ‖1 - v‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h1v_lo 3
      nlinarith only [h1pv_hi, h3]
    calc _ ≤ 2 * (48 / r₀) := mul_le_mul ha hb (by positivity) (by norm_num)
      _ = 96 / r₀ := by ring
  have hratio : ‖deriv (halfDiskPsi r₀) z‖ / (1 - ‖halfDiskPsi r₀ z‖ ^ 2) =
      (‖1 + v‖ * ‖1 - v‖) / (2 * (1 - ‖v‖ ^ 2) * z.im) := by
    have hhyp := cayley_hyperbolic_ratio 0 hs_uhp
    have hΨ_der : ‖deriv (halfDiskPsi r₀) z‖ = ‖deriv (cayley 0) (halfDiskToUHP v)‖ * (4 * ‖1 + v‖ / ‖1 - v‖ ^ 3 / r₀) := by
      rw [(halfDiskPsi_hasDeriv hr₀_pos hz (by linarith)).deriv, norm_mul, norm_mul, norm_div, norm_mul,
        Complex.norm_ofNat, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
        ← div_eq_mul_inv]
    rw [hΨ_der, mul_div_right_comm]
    change (‖deriv (cayley 0) (halfDiskToUHP v)‖ / (1 - ‖cayley 0 (halfDiskToUHP v)‖ ^ 2)) * _ = _
    rw [hhyp, halfDiskToUHP_im hv1]
    have hvim : v.im = z.im / r₀ := by dsimp [v]; rw [Complex.div_ofReal_im]
    rw [hvim]
    have h1v_pos : (0 : ℝ) < ‖1 - v‖ := by linarith
    have h1m_pos : (0 : ℝ) < 1 - ‖v‖ ^ 2 := by linarith
    have hzim_pos : (0 : ℝ) < z.im := hz
    field_simp [h1v_pos.ne', h1m_pos.ne', hzim_pos.ne', hr₀_pos.ne']
  have h3 : ‖deriv (halfDiskPsi r₀) z‖ / (1 - ‖halfDiskPsi r₀ z‖ ^ 2) ≤ (3 / 2) / z.im := by
    rw [hratio, div_le_div_iff₀ (mul_pos (mul_pos two_pos (by linarith)) hz) hz]
    have hprod : ‖1 + v‖ * ‖1 - v‖ ≤ 9 / 4 := by nlinarith only [h1pv_lo, h1pv_hi, h1v_lo, h1v_hi]
    nlinarith only [hprod, h1m_lo, show 0 < z.im from hz]
  have h4 : (2 / 3) * z.im ≤ (1 - ‖halfDiskPsi r₀ z‖ ^ 2) / ‖deriv (halfDiskPsi r₀) z‖ := by
    have h1mΨ : 0 < 1 - ‖halfDiskPsi r₀ z‖ ^ 2 := by
      have hm := halfDiskPsi_mem hr₀_pos hz (by linarith); rw [Metric.mem_ball, dist_zero_right] at hm
      nlinarith only [hm, norm_nonneg (halfDiskPsi r₀ z)]
    have hdΨ_pos : 0 < ‖deriv (halfDiskPsi r₀) z‖ := lt_of_lt_of_le (by positivity) h1
    have h3' := (div_le_div_iff₀ h1mΨ hz).mp h3
    rw [le_div_iff₀ hdΨ_pos]; linarith
  exact ⟨h1, h2, h3, h4⟩

set_option maxHeartbeats 4000000 in
/-- **Case 2 constructor:** Builds `MakarovSliceData S x` for an inverted unbounded component
`U = T '' (connectedComponentIn Sᶜ x) ∪ {0}` with `T(z) = c / (z - z₀)`. -/
def makarovSliceData_inverted {S : Set ℂ} (hS_comp : IsCompact S)
    {x z₀ : ℂ} (_hx : x ∉ S) (hz₀ : z₀ ∈ S) {c : ℝ} (hc : 0 < c)
    (hU_open : IsOpen ((fun z : ℂ => (c : ℂ) / (z - z₀)) '' connectedComponentIn Sᶜ x ∪ {0}))
    {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hψ : DifferentiableOn ℂ ψ ((fun z : ℂ => (c : ℂ) / (z - z₀)) '' connectedComponentIn Sᶜ x ∪ {0}))
    (hbij : Set.BijOn φ (Metric.ball 0 1) ((fun z : ℂ => (c : ℂ) / (z - z₀)) '' connectedComponentIn Sᶜ x ∪ {0}))
    (hleft : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w)
    (hright : ∀ w ∈ (fun z : ℂ => (c : ℂ) / (z - z₀)) '' connectedComponentIn Sᶜ x ∪ {0}, φ (ψ w) = w)
    {K : ℕ} {θ : ℝ} (hmak : MakarovGoodAt φ K θ) :
    MakarovSliceData S x := by
  set Ωx : Set ℂ := connectedComponentIn Sᶜ x
  let T : ℂ → ℂ := fun z => (c : ℂ) / (z - z₀)
  let Tinv : ℂ → ℂ := fun w => z₀ + (c : ℂ) / w
  set U : Set ℂ := T '' Ωx ∪ {0}
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hΩ_open : IsOpen Ωx := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  have hΩ_sub : Ωx ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hfront_Ω_S : frontier Ωx ⊆ S := frontier_connectedComponentIn_subset hS_comp.isClosed x
  have hT_inv : ∀ w : ℂ, w ≠ 0 → T (Tinv w) = w := fun w hw => by
    dsimp [T, Tinv]; rw [add_sub_cancel_left]; field_simp [hc_ne, hw]
  have hinv_T : ∀ w : ℂ, w ≠ z₀ → Tinv (T w) = w := fun w hw => by
    dsimp [T, Tinv]; field_simp [hc_ne, sub_ne_zero.mpr hw]; ring
  have hψ_maps : ∀ w ∈ U, ψ w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := hbij.surjOn hw; rwa [hleft u hu]
  have hrad := makarovGoodAt_tendsto_radialLimit hU_open hφ hψ hbij hleft hmak
  set q : ℂ := radialLimit φ θ
  have hq_ne0 : q ≠ 0 := fun h0 => hrad.2.1.2 (hU_open.interior_eq.symm ▸ (h0.symm ▸ Or.inr rfl))
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne0
  set p : ℂ := Tinv q
  have hp_S : p ∈ S := by
    by_contra hp_notS
    have hTp : T p = q := hT_inv q hq_ne0
    by_cases hpΩ : p ∈ Ωx
    · exact hrad.2.1.2 (hU_open.interior_eq.symm ▸ Or.inl ⟨p, hpΩ, hTp⟩)
    · have hcc_open : IsOpen (connectedComponentIn Sᶜ p) := hS_comp.isClosed.isOpen_compl.connectedComponentIn
      have hcc_mem : p ∈ connectedComponentIn Sᶜ p := mem_connectedComponentIn hp_notS
      have hTinv_cont : ContinuousAt Tinv q :=
        continuousAt_const.add (continuousAt_const.div continuousAt_id hq_ne0)
      obtain ⟨w, hw_nb, hw_U⟩ := mem_closure_iff.mp hrad.2.1.1
        (Tinv ⁻¹' connectedComponentIn Sᶜ p ∩ {w : ℂ | w ≠ 0})
        ((hTinv_cont.preimage_mem_nhds (hcc_open.mem_nhds hcc_mem)) |> fun _ => by
          have h1 : IsOpen (Tinv ⁻¹' connectedComponentIn Sᶜ p ∩ {w : ℂ | w ≠ 0}) := by
            rw [isOpen_iff_mem_nhds]
            rintro u ⟨hu1, hu2⟩
            have hcu : ContinuousAt Tinv u :=
              continuousAt_const.add (continuousAt_const.div continuousAt_id hu2)
            exact Filter.inter_mem (hcu.preimage_mem_nhds (hcc_open.mem_nhds hu1))
              (isOpen_ne.mem_nhds hu2)
          exact h1)
        ⟨hcc_mem, hq_ne0⟩
      rcases hw_U with ⟨v, hvΩ, rfl⟩ | h0
      · have hv_ne : v ≠ z₀ := fun h => hΩ_sub hvΩ (h ▸ hz₀)
        have hv_cc : v ∈ connectedComponentIn Sᶜ p := by
          have h1 : Tinv (T v) ∈ connectedComponentIn Sᶜ p := hw_nb.1
          rwa [hinv_T v hv_ne] at h1
        have heq : connectedComponentIn Sᶜ p = Ωx :=
          (connectedComponentIn_eq hv_cc).trans (connectedComponentIn_eq hvΩ).symm
        exact hpΩ (heq ▸ hcc_mem)
      · exact hw_nb.2 h0
  set w₀ : ℂ := ψ 0
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 := hψ_maps 0 (Or.inr rfl)
  set z_p : ℂ := cayleyInv θ w₀
  have hzp_uhp : z_p ∈ uhp := cayleyInv_mem_uhp θ hw₀_ball
  have hzp_pos : 0 < ‖z_p‖ := norm_pos_iff.mpr (fun h0 => by rw [h0] at hzp_uhp; simp [uhp] at hzp_uhp)
  let Φ : ℂ → ℂ := fun z => Tinv (φ (cayley θ z))
  let Φ_inv : ℂ → ℂ := fun w => cayleyInv θ (ψ (T w))
  have hφ_ne0 : ∀ z ∈ uhp \ {z_p}, φ (cayley θ z) ≠ 0 := fun z hz h0 => by
    have h1 : cayley θ z = w₀ := by
      have := congrArg ψ h0; rwa [hleft _ (cayley_mem_ball θ hz.1)] at this
    have h2 : z = z_p := by
      have := congrArg (cayleyInv θ) h1; rwa [cayley_inv_left θ hz.1] at this
    exact hz.2 h2
  have hΦ_holo : DifferentiableOn ℂ Φ (uhp \ {z_p}) := fun z hz => by
    have hd1 : DifferentiableAt ℂ (fun u => φ (cayley θ u)) z :=
      (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds (cayley_mem_ball θ hz.1))).comp z
        ((cayley_differentiableOn θ).differentiableAt (isOpen_uhp.mem_nhds hz.1))
    exact ((differentiableAt_const z₀).add ((differentiableAt_const (c : ℂ)).div hd1 (hφ_ne0 z hz))).differentiableWithinAt
  have hT_maps : ∀ w ∈ Ωx, T w ∈ U := fun w hw => Or.inl ⟨w, hw, rfl⟩
  have hT_cont : ContinuousOn T Ωx := fun w hw =>
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (fun (h : w = z₀) => hΩ_sub hw (h ▸ hz₀)))).continuousWithinAt
  have hΦ_inv_cont : ContinuousOn Φ_inv Ωx :=
    (cayleyInv_differentiableOn θ).continuousOn.comp
      (hψ.continuousOn.comp hT_cont hT_maps) (fun w hw => hψ_maps (T w) (hT_maps w hw))
  have hΦ_maps : ∀ z ∈ uhp \ {z_p}, Φ z ∈ Ωx := fun z hz => by
    rcases hbij.mapsTo (cayley_mem_ball θ hz.1) with ⟨v, hvΩ, hvEq⟩ | h0
    · have hv_ne : v ≠ z₀ := fun h => hΩ_sub hvΩ (h ▸ hz₀)
      dsimp only [Φ]; rw [← hvEq, hinv_T v hv_ne]; exact hvΩ
    · exact absurd h0 (hφ_ne0 z hz)
  have hΦ_left : ∀ z ∈ uhp \ {z_p}, Φ_inv (Φ z) = z := fun z hz => by
    dsimp only [Φ, Φ_inv]
    rw [hT_inv _ (hφ_ne0 z hz), hleft _ (cayley_mem_ball θ hz.1), cayley_inv_left θ hz.1]
  have hΦ_right : ∀ w ∈ Ωx, Φ (Φ_inv w) = w := fun w hw => by
    have hw_ne : w ≠ z₀ := fun h => hΩ_sub hw (h ▸ hz₀)
    dsimp only [Φ, Φ_inv]
    rw [cayley_inv_right θ (hψ_maps (T w) (hT_maps w hw)), hright (T w) (hT_maps w hw), hinv_T w hw_ne]
  have hΦ_bij : Set.BijOn Φ (uhp \ {z_p}) Ωx := by
    refine ⟨hΦ_maps, fun z₁ hz₁ z₂ hz₂ hEq => by
      have := congrArg Φ_inv hEq; rwa [hΦ_left z₁ hz₁, hΦ_left z₂ hz₂] at this,
      fun w hw => ?_⟩
    have hw_ne : w ≠ z₀ := fun h => hΩ_sub hw (h ▸ hz₀)
    have hTw_ne0 : T w ≠ 0 := div_ne_zero hc_ne (sub_ne_zero.mpr hw_ne)
    refine ⟨Φ_inv w, ⟨cayleyInv_mem_uhp θ (hψ_maps (T w) (hT_maps w hw)), fun hzp => ?_⟩, hΦ_right w hw⟩
    have h1 : ψ (T w) = w₀ := by
      have := congrArg (cayley θ) hzp
      rwa [cayley_inv_right θ (hψ_maps (T w) (hT_maps w hw)), cayley_inv_right θ hw₀_ball] at this
    have h2 : T w = 0 := by
      have := congrArg φ h1
      rwa [hright (T w) (hT_maps w hw), hright 0 (Or.inr rfl)] at this
    exact hTw_ne0 h2
  -- Half-disk conformal map `φ_tilde : ball 0 1 → Φ(H_{r₀}) ⊆ Ωx` with `r₀ := ‖z_p‖ / 2`!
  set r₀ : ℝ := ‖z_p‖ / 2
  have hr₀_pos : 0 < r₀ := half_pos hzp_pos
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  set α : ℝ := c / ‖q‖ ^ 2
  have hα_pos : 0 < α := div_pos hc (sq_pos_of_pos hq_pos)
  -- Pick `K_loc ≥ K` such that `2^{-K_loc} ≤ min (r₀ / 2) 1` and `‖φ(r e^{iθ}) - q‖ ≤ ‖q‖ / 2` on `[dyadR K_loc, 1)`!
  have hrq_ex : ∃ r_q : ℝ, r_q < 1 ∧
      ∀ r : ℝ, r_q < r → r < 1 → ‖φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - q‖ ≤ ‖q‖ / 2 := by
    have hev := hrad.1.eventually (Metric.closedBall_mem_nhds q (half_pos hq_pos))
    obtain ⟨a, ha_lt, ha_bd⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
    exact ⟨a, ha_lt, fun r h1 h2 => by simpa [Metric.mem_closedBall, dist_eq_norm] using ha_bd ⟨h1, h2⟩⟩
  let r_q : ℝ := Classical.choose hrq_ex
  have hrq_lt1 : r_q < 1 := (Classical.choose_spec hrq_ex).1
  have hrq_bd : ∀ r : ℝ, r_q < r → r < 1 →
      ‖φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - q‖ ≤ ‖q‖ / 2 :=
    (Classical.choose_spec hrq_ex).2
  have hK_loc_ex : ∃ K_loc : ℕ, K ≤ K_loc ∧ (2 : ℝ)⁻¹ ^ K_loc ≤ min (r₀ / 2) 1 ∧ r_q < dyadR K_loc := by
    have hpow_0 : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have h1 := hpow_0.eventually (gt_mem_nhds (lt_min (half_pos hr₀_pos) zero_lt_one))
    have h2 : Tendsto dyadR atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hpow_0).div (tendsto_const_nhds (x := (1 : ℝ)).add hpow_0) (by norm_num)
      rw [sub_zero, add_zero, div_one] at h
      exact h.congr (fun _ => rfl)
    have h3 := h2.eventually (Ioi_mem_nhds hrq_lt1)
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop K).and (h1.and h3)))
    exact ⟨N, (hN N le_rfl).1, (hN N le_rfl).2.1.le, (hN N le_rfl).2.2⟩
  let K_loc : ℕ := Classical.choose hK_loc_ex
  have hK_loc_spec := Classical.choose_spec hK_loc_ex
  have hK_loc : K ≤ K_loc := hK_loc_spec.1
  have hK_loc_r0 : (2 : ℝ)⁻¹ ^ K_loc ≤ r₀ / 2 := hK_loc_spec.2.1.trans (min_le_left _ _)
  have hK_loc_rq : r_q < dyadR K_loc := hK_loc_spec.2.2
  have haxis_norm_q : ∀ ρ : ℝ, 0 < ρ → ρ ≤ (2 : ℝ)⁻¹ ^ K_loc →
      ‖q‖ / 2 ≤ ‖φ (cayley θ (Complex.I * (ρ : ℂ)))‖ ∧
      ‖φ (cayley θ (Complex.I * (ρ : ℂ)))‖ ≤ 3 * ‖q‖ / 2 := fun ρ hρ0 hρ_le => by
    rw [cayley_vertical θ hρ0]
    set r : ℝ := (1 - ρ) / (1 + ρ)
    have hr_lt1 : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
    have hr_ge : dyadR K_loc ≤ r := by
      dsimp [dyadR, r]
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith only [hρ0, hρ_le]
    have hdiff := hrq_bd r (hK_loc_rq.trans_le hr_ge) hr_lt1
    have htri1 := norm_sub_norm_le q (φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    rw [norm_sub_rev] at htri1
    have htri2 := norm_add_le (φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - q) q
    rw [sub_add_cancel] at htri2
    exact ⟨by linarith, by linarith⟩
  -- Univalent map `φ_tilde : ball 0 1 → Ωx` and `Ψ : H_{r₀} → ball 0 1`
  let φ_tilde : ℂ → ℂ := fun u => Φ ((r₀ : ℂ) * uhpToHalfDisk (cayleyInv 0 u))
  let Ψ : ℂ → ℂ := halfDiskPsi r₀
  have hru_dom : ∀ u ∈ Metric.ball (0 : ℂ) 1, (r₀ : ℂ) * uhpToHalfDisk (cayleyInv 0 u) ∈ uhp \ {z_p} := by
    intro u hu
    obtain ⟨hmem_uhp, hmem_norm⟩ := uhpToHalfDisk_mem (cayleyInv_mem_uhp 0 hu)
    refine ⟨by change 0 < ((r₀ : ℂ) * uhpToHalfDisk (cayleyInv 0 u)).im; rw [Complex.im_ofReal_mul]; exact mul_pos hr₀_pos hmem_uhp,
      fun heq => ?_⟩
    have hn : ‖(r₀ : ℂ) * uhpToHalfDisk (cayleyInv 0 u)‖ < r₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      exact (mul_lt_mul_of_pos_left hmem_norm hr₀_pos).trans_eq (mul_one r₀)
    rw [heq] at hn; dsimp [r₀] at hn; linarith
  have hφt_diff : DifferentiableOn ℂ φ_tilde (Metric.ball 0 1) := fun u hu => by
    have hd1 : DifferentiableAt ℂ (cayleyInv 0) u :=
      (cayleyInv_differentiableOn 0).differentiableAt (Metric.isOpen_ball.mem_nhds hu)
    have hd2 : DifferentiableAt ℂ (fun y => uhpToHalfDisk (cayleyInv 0 y)) u :=
      DifferentiableAt.comp (g := uhpToHalfDisk) (f := cayleyInv 0) u
        (uhpToHalfDisk_diff.differentiableAt (isOpen_uhp.mem_nhds (cayleyInv_mem_uhp 0 hu))) hd1
    have hd3 : DifferentiableAt ℂ (fun y => (r₀ : ℂ) * uhpToHalfDisk (cayleyInv 0 y)) u :=
      hd2.const_mul (r₀ : ℂ)
    have hopen_dom : IsOpen (uhp \ {z_p}) := isOpen_uhp.sdiff isClosed_singleton
    exact (DifferentiableAt.comp (g := Φ) (f := fun y => (r₀ : ℂ) * uhpToHalfDisk (cayleyInv 0 y)) u
      (hΦ_holo.differentiableAt (hopen_dom.mem_nhds (hru_dom u hu))) hd3).differentiableWithinAt
  have hφt_inj : Set.InjOn φ_tilde (Metric.ball 0 1) := fun u₁ hu₁ u₂ hu₂ hEq => by
    have h1 := hΦ_bij.injOn (hru_dom u₁ hu₁) (hru_dom u₂ hu₂) hEq
    have h2 : uhpToHalfDisk (cayleyInv 0 u₁) = uhpToHalfDisk (cayleyInv 0 u₂) := mul_left_cancel₀ hr₀_ne h1
    have h3 : cayleyInv 0 u₁ = cayleyInv 0 u₂ := by
      have := congrArg halfDiskToUHP h2
      rwa [halfDiskToUHP_uhpToHalfDisk (cayleyInv_mem_uhp 0 hu₁),
        halfDiskToUHP_uhpToHalfDisk (cayleyInv_mem_uhp 0 hu₂)] at this
    have := congrArg (cayley 0) h3
    rwa [cayley_inv_right 0 hu₁, cayley_inv_right 0 hu₂] at this
  have hΨ_mem : ∀ z ∈ uhp, ‖z‖ < r₀ → Ψ z ∈ Metric.ball (0 : ℂ) 1 := fun _ hz hzn =>
    halfDiskPsi_mem hr₀_pos hz hzn
  have hφt_Ψ : ∀ z ∈ uhp, ‖z‖ < r₀ → φ_tilde (Ψ z) = Φ z := fun z hz hzn => by
    have hv_uhp : z / (r₀ : ℂ) ∈ uhp := by
      change 0 < (z / (r₀ : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hz hr₀_pos
    have hv1 : ‖z / (r₀ : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, div_lt_one hr₀_pos]; exact hzn
    dsimp only [φ_tilde, Ψ, halfDiskPsi]
    rw [cayley_inv_left 0 (halfDiskToUHP_mem_uhp hv_uhp hv1),
      uhpToHalfDisk_halfDiskToUHP hv_uhp hv1, mul_div_cancel₀ _ hr₀_ne]
  have hΨ_hasDeriv : ∀ z ∈ uhp, ‖z‖ < r₀ →
      HasDerivAt Ψ (deriv (cayley 0) (halfDiskToUHP (z / (r₀ : ℂ))) *
        (4 * (1 + z / (r₀ : ℂ)) / (1 - z / (r₀ : ℂ)) ^ 3 * (r₀ : ℂ)⁻¹)) z := fun _ hz hzn =>
    halfDiskPsi_hasDeriv hr₀_pos hz hzn
  have hΨ_bounds : ∀ z ∈ uhp, ‖z‖ ≤ r₀ / 2 →
      (32 / 2187 : ℝ) / r₀ ≤ ‖deriv Ψ z‖ ∧ ‖deriv Ψ z‖ ≤ 96 / r₀ ∧
      ‖deriv Ψ z‖ / (1 - ‖Ψ z‖ ^ 2) ≤ (3 / 2) / z.im ∧
      (2 / 3) * z.im ≤ (1 - ‖Ψ z‖ ^ 2) / ‖deriv Ψ z‖ := fun _ hz hzn =>
    halfDiskPsi_bounds hr₀_pos hz hzn
  -- Apply `exists_log_deriv_bloch` to `φ_tilde` and get arc derivative distortion for `Φ`!
  have hg_ex := exists_log_deriv_bloch hφt_diff hφt_inj
  let g : ℂ → ℂ := Classical.choose hg_ex
  have hg_spec := Classical.choose_spec hg_ex
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hg_spec.1
  have hg_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, (g z).re = Real.log ‖deriv φ_tilde z‖ := hg_spec.2.2.1
  have hg_bloch : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ 6 / (1 - ‖z‖ ^ 2) := hg_spec.2.2.2.1
  have hΦ_deriv_chain : ∀ z ∈ uhp, ‖z‖ < r₀ →
      deriv Φ z = deriv φ_tilde (Ψ z) * deriv Ψ z := fun z hz hzn => by
    have h1 : HasDerivAt (fun u => φ_tilde (Ψ u)) (deriv φ_tilde (Ψ z) * deriv Ψ z) z :=
      HasDerivAt.comp (h₂ := φ_tilde) (h := Ψ) z
        (hφt_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hΨ_mem z hz hzn))).hasDerivAt
        (by have hd := hΨ_hasDeriv z hz hzn; rwa [← hd.deriv] at hd)
    have hopen : IsOpen (uhp ∩ Metric.ball (0 : ℂ) r₀) := isOpen_uhp.inter Metric.isOpen_ball
    have hev : (fun u => φ_tilde (Ψ u)) =ᶠ[𝓝 z] Φ :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hz, by simpa [Metric.mem_ball, dist_zero_right] using hzn⟩)
        fun u hu => hφt_Ψ u hu.1 (by simpa [Metric.mem_ball, dist_zero_right] using hu.2)
    exact (hev.deriv_eq).symm.trans h1.deriv
  have hΦ_arc_deriv : ∀ (ε ρ φ_ang : ℝ), 0 < ε → ε ≤ 1 → 0 < ρ → ρ ≤ r₀ / 2 → |φ_ang| ≤ Real.pi / 2 - ε →
      Real.exp (-9) * (ε / Real.pi) ^ 15 * ‖deriv Φ (Complex.I * (ρ : ℂ))‖ ≤ ‖deriv Φ (uhpPolar ρ φ_ang)‖ ∧
      ‖deriv Φ (uhpPolar ρ φ_ang)‖ ≤ Real.exp 9 * (Real.pi / ε) ^ 15 * ‖deriv Φ (Complex.I * (ρ : ℂ))‖ := by
    intro ε ρ φ_ang hε0 hε1 hρ0 hρ_le hφ_bd
    have hε_pi : ε < Real.pi / 2 := by linarith [Real.pi_gt_three]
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
    let G : ℝ → ℂ := fun s => g (Ψ (uhpPolar ρ (sgn * s)))
    let G' : ℝ → ℂ := fun s =>
      deriv g (Ψ (uhpPolar ρ (sgn * s))) *
        (deriv Ψ (uhpPolar ρ (sgn * s)) * (Complex.I * uhpPolar ρ (sgn * s))) * (sgn : ℂ)
    have hG_der : ∀ s ∈ Set.Icc (0 : ℝ) a, HasDerivAt G (G' s) s := fun s hs => by
      have hmem : |sgn * s| ≤ Real.pi / 2 - ε := by rw [hsgn_abs s hs.1]; exact hs.2.trans hφ_bd
      have hup : uhpPolar ρ (sgn * s) ∈ uhp := uhpPolar_mem_uhp hρ0 (hmem.trans_lt (by linarith))
      have hnorm_lt : ‖uhpPolar ρ (sgn * s)‖ < r₀ := by rw [uhpPolar_norm hρ0.le]; linarith
      let P : ℂ → ℂ := fun w => Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * ((sgn : ℂ) * w))
      let F : ℂ → ℂ := fun w => Ψ (P w)
      have hP_eq : P (s : ℂ) = uhpPolar ρ (sgn * s) := by dsimp [P]; unfold uhpPolar; push_cast; ring
      have hd0 : HasDerivAt (fun w : ℂ => Complex.I * ((sgn : ℂ) * w)) (Complex.I * (sgn : ℂ)) (s : ℂ) := by
        simpa using ((hasDerivAt_id (s : ℂ)).const_mul (sgn : ℂ)).const_mul Complex.I
      have hd1 : HasDerivAt P (Complex.I * P (s : ℂ) * (sgn : ℂ)) (s : ℂ) :=
        ((hd0.cexp).const_mul (Complex.I * (ρ : ℂ))).congr_deriv (by dsimp [P]; ring)
      have hdΨ : HasDerivAt Ψ (deriv Ψ (P (s : ℂ))) (P (s : ℂ)) := by
        have h := hΨ_hasDeriv _ hup hnorm_lt; rw [← h.deriv] at h; rwa [← hP_eq] at h
      have hd2 : HasDerivAt F (deriv Ψ (P (s : ℂ)) * (Complex.I * P (s : ℂ) * (sgn : ℂ))) (s : ℂ) :=
        HasDerivAt.comp (h₂ := Ψ) (h := P) (s : ℂ) hdΨ hd1
      have hdg : HasDerivAt g (deriv g (F (s : ℂ))) (F (s : ℂ)) := by
        have h := (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hΨ_mem _ hup hnorm_lt))).hasDerivAt
        dsimp only [F]; rwa [← hP_eq] at h
      have hd3 : HasDerivAt (fun w : ℂ => g (F w))
          (deriv g (F (s : ℂ)) * (deriv Ψ (P (s : ℂ)) * (Complex.I * P (s : ℂ) * (sgn : ℂ)))) (s : ℂ) :=
        HasDerivAt.comp (h₂ := g) (h := F) (s : ℂ) hdg hd2
      have hfun_eq : (fun u : ℝ => g (F (u : ℂ))) = G := by
        ext u; simp only [G, F, P, uhpPolar, Complex.ofReal_mul]
      have hd4 : HasDerivAt G _ s := hfun_eq ▸ hd3.comp_ofReal
      exact hd4.congr_deriv (by dsimp [G', F]; rw [hP_eq]; ring)
    have hG'_norm : ∀ s ∈ Set.Icc (0 : ℝ) a, ‖G' s‖ ≤ (9 * Real.pi / 2) / (Real.pi / 2 - s) := fun s hs => by
      have hmem : |sgn * s| ≤ Real.pi / 2 - ε := by rw [hsgn_abs s hs.1]; exact hs.2.trans hφ_bd
      have hup : uhpPolar ρ (sgn * s) ∈ uhp := uhpPolar_mem_uhp hρ0 (hmem.trans_lt (by linarith))
      have hnorm_le : ‖uhpPolar ρ (sgn * s)‖ ≤ r₀ / 2 := by rw [uhpPolar_norm hρ0.le]; exact hρ_le
      have hbl := hg_bloch _ (hΨ_mem _ hup (by linarith))
      have hψ3 := (hΨ_bounds _ hup hnorm_le).2.2.1
      have hcos_pos : 0 < Real.cos (sgn * s) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hmem).1], by linarith [(abs_le.mp hmem).2]⟩
      have hcos_lb : (2 / Real.pi) * (Real.pi / 2 - s) ≤ Real.cos (sgn * s) := by
        rw [← Real.cos_abs, hsgn_abs s hs.1, ← Real.sin_pi_div_two_sub]
        exact Real.mul_le_sin (by linarith [hs.2]) (by linarith [hs.1])
      dsimp [G']
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, uhpPolar_norm hρ0.le,
        Complex.norm_real, Real.norm_eq_abs, show |sgn| = 1 by dsimp [sgn]; split_ifs <;> norm_num, mul_one]
      have hstep1 : ‖deriv g (Ψ (uhpPolar ρ (sgn * s)))‖ * (‖deriv Ψ (uhpPolar ρ (sgn * s))‖ * ρ) ≤
          9 / Real.cos (sgn * s) := by
        calc ‖deriv g (Ψ (uhpPolar ρ (sgn * s)))‖ * (‖deriv Ψ (uhpPolar ρ (sgn * s))‖ * ρ)
            ≤ (6 / (1 - ‖Ψ (uhpPolar ρ (sgn * s))‖ ^ 2)) * (‖deriv Ψ (uhpPolar ρ (sgn * s))‖ * ρ) :=
              mul_le_mul_of_nonneg_right hbl (by positivity)
          _ = 6 * ρ * (‖deriv Ψ (uhpPolar ρ (sgn * s))‖ / (1 - ‖Ψ (uhpPolar ρ (sgn * s))‖ ^ 2)) := by ring
          _ ≤ 6 * ρ * ((3 / 2) / (uhpPolar ρ (sgn * s)).im) := mul_le_mul_of_nonneg_left hψ3 (by positivity)
          _ = 9 / Real.cos (sgn * s) := by rw [uhpPolar_im]; field_simp [hρ0.ne', hcos_pos.ne']; ring
      calc _ ≤ 9 / Real.cos (sgn * s) := hstep1
        _ ≤ 9 / ((2 / Real.pi) * (Real.pi / 2 - s)) :=
            div_le_div_of_nonneg_left (by norm_num)
              (mul_pos (div_pos two_pos Real.pi_pos) (by linarith [hs.2])) hcos_lb
        _ = (9 * Real.pi / 2) / (Real.pi / 2 - s) := by
            field_simp [Real.pi_pos.ne', (show Real.pi / 2 - s ≠ 0 by linarith [hs.2])]
    have hG'_cont : ContinuousOn G' (Set.Icc 0 a) := by
      have hup_c : ContinuousOn (fun s : ℝ => uhpPolar ρ (sgn * s)) (Set.Icc 0 a) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))).continuousOn
      have hopen_H : IsOpen (uhp ∩ Metric.ball (0 : ℂ) r₀) := isOpen_uhp.inter Metric.isOpen_ball
      have hΨ_diff : DifferentiableOn ℂ Ψ (uhp ∩ Metric.ball (0 : ℂ) r₀) := fun z hz =>
        (hΨ_hasDeriv z hz.1 (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)).differentiableAt.differentiableWithinAt
      have hmem_H : ∀ s ∈ Set.Icc (0 : ℝ) a, uhpPolar ρ (sgn * s) ∈ uhp ∩ Metric.ball (0 : ℂ) r₀ := fun s hs =>
        ⟨uhpPolar_mem_uhp hρ0 (by rw [hsgn_abs s hs.1]; linarith [hs.2]),
         by rw [Metric.mem_ball, dist_zero_right, uhpPolar_norm hρ0.le]; linarith⟩
      have hΨ_c : ContinuousOn (fun s : ℝ => Ψ (uhpPolar ρ (sgn * s))) (Set.Icc 0 a) :=
        hΨ_diff.continuousOn.comp hup_c hmem_H
      have hdg_c : ContinuousOn (fun s : ℝ => deriv g (Ψ (uhpPolar ρ (sgn * s)))) (Set.Icc 0 a) :=
        (hg_diff.deriv Metric.isOpen_ball).continuousOn.comp hΨ_c fun s hs =>
          hΨ_mem _ (hmem_H s hs).1 (by simpa [Metric.mem_ball, dist_zero_right] using (hmem_H s hs).2)
      have hdΨ_c : ContinuousOn (fun s : ℝ => deriv Ψ (uhpPolar ρ (sgn * s))) (Set.Icc 0 a) :=
        (hΨ_diff.deriv hopen_H).continuousOn.comp hup_c hmem_H
      exact (hdg_c.mul (hdΨ_c.mul (continuousOn_const.mul hup_c))).mul continuousOn_const
    have hcont_ub : ContinuousOn (fun s : ℝ => (9 * Real.pi / 2) / (Real.pi / 2 - s)) (Set.Icc 0 a) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun s hs =>
        ne_of_gt (sub_pos.mpr (lt_of_le_of_lt (hs.2.trans ha_le) (sub_lt_self _ hε0)))
    have hint_ub : ∫ s in (0 : ℝ)..a, (9 * Real.pi / 2) / (Real.pi / 2 - s) =
        (9 * Real.pi / 2) * Real.log ((Real.pi / 2) / (Real.pi / 2 - a)) := by
      let F : ℝ → ℝ := fun s => -(9 * Real.pi / 2) * Real.log (Real.pi / 2 - s)
      have hF_der : ∀ s ∈ Set.uIcc (0 : ℝ) a, HasDerivAt F ((9 * Real.pi / 2) / (Real.pi / 2 - s)) s := by
        intro s hs; rw [Set.uIcc_of_le ha_nn] at hs
        have hne : Real.pi / 2 - s ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_le_of_lt (hs.2.trans ha_le) (sub_lt_self _ hε0)))
        have hd1 : HasDerivAt (fun u : ℝ => Real.pi / 2 - u) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub (Real.pi / 2)
        exact ((hd1.log hne).const_mul (-(9 * Real.pi / 2))).congr_deriv (by field_simp [hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_der (hcont_ub.intervalIntegrable_of_Icc ha_nn)]
      have hld : Real.log ((Real.pi / 2) / (Real.pi / 2 - a)) =
          Real.log (Real.pi / 2) - Real.log (Real.pi / 2 - a) :=
        Real.log_div (by positivity) (by linarith only [ha_le, hε0])
      dsimp [F]; rw [sub_zero, hld]; ring
    have hg_diff_bd : ‖G a - G 0‖ ≤ 15 * Real.log (Real.pi / ε) := by
      have h1 := complex_ftc_norm_le ha_nn hG_der hG'_cont (hcont_ub.intervalIntegrable_of_Icc ha_nn) hG'_norm
      rw [hint_ub] at h1
      have hlog_le : Real.log ((Real.pi / 2) / (Real.pi / 2 - a)) ≤ Real.log (Real.pi / ε) :=
        Real.log_le_log (div_pos (by positivity) (by linarith))
          ((div_le_div_of_nonneg_left (by positivity) hε0 (by linarith)).trans
            (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hε0.le))
      have hlog_nn : 0 ≤ Real.log (Real.pi / ε) :=
        Real.log_nonneg ((one_le_div hε0).mpr (by linarith [Real.pi_gt_three]))
      have hcoef : 9 * Real.pi / 2 ≤ 15 := by linarith [Real.pi_lt_d2]
      calc ‖G a - G 0‖ ≤ (9 * Real.pi / 2) * Real.log ((Real.pi / 2) / (Real.pi / 2 - a)) := h1
        _ ≤ (9 * Real.pi / 2) * Real.log (Real.pi / ε) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ ≤ 15 * Real.log (Real.pi / ε) := mul_le_mul_of_nonneg_right hcoef hlog_nn
    have hup_a : uhpPolar ρ φ_ang ∈ uhp := uhpPolar_mem_uhp hρ0 (hφ_bd.trans_lt (by linarith))
    have hup_0 : Complex.I * (ρ : ℂ) ∈ uhp := by change 0 < (Complex.I * (ρ : ℂ)).im; simpa using hρ0
    have hna : ‖uhpPolar ρ φ_ang‖ ≤ r₀ / 2 := by rw [uhpPolar_norm hρ0.le]; exact hρ_le
    have hn0 : ‖Complex.I * (ρ : ℂ)‖ ≤ r₀ / 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]; exact hρ_le
    have hda_pos : 0 < ‖deriv φ_tilde (Ψ (uhpPolar ρ φ_ang))‖ :=
      norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφt_diff hφt_inj (hΨ_mem _ hup_a (by linarith)))
    have hd0_pos : 0 < ‖deriv φ_tilde (Ψ (Complex.I * (ρ : ℂ)))‖ :=
      norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφt_diff hφt_inj (hΨ_mem _ hup_0 (by linarith)))
    have hlog_φt : |Real.log (‖deriv φ_tilde (Ψ (uhpPolar ρ φ_ang))‖ / ‖deriv φ_tilde (Ψ (Complex.I * (ρ : ℂ)))‖)| ≤
        15 * Real.log (Real.pi / ε) := by
      rw [Real.log_div hda_pos.ne' hd0_pos.ne', ← hg_re _ (hΨ_mem _ hup_a (by linarith)),
        ← hg_re _ (hΨ_mem _ hup_0 (by linarith)), ← Complex.sub_re]
      have heq : g (Ψ (uhpPolar ρ φ_ang)) - g (Ψ (Complex.I * (ρ : ℂ))) = G a - G 0 := by
        simp [G, hsgn_mul, uhpPolar_zero]
      rw [heq]; exact (Complex.abs_re_le_norm _).trans hg_diff_bd
    have hpow15 : Real.exp (15 * Real.log (Real.pi / ε)) = (Real.pi / ε) ^ 15 := by
      rw [show (15 : ℝ) * Real.log (Real.pi / ε) = ((15 : ℕ) : ℝ) * Real.log (Real.pi / ε) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos (div_pos Real.pi_pos hε0) 15)]
    have h6561 : (96 : ℝ) / (32 / 2187) ≤ Real.exp 9 := by
      have he : (2.69 : ℝ) < Real.exp 1 := exp_one_gt_269
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (96 : ℝ) / (32 / 2187) = 6561 := by norm_num
        _ ≤ (2.69 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
    have hΨa := hΨ_bounds _ hup_a hna
    have hΨ0 := hΨ_bounds _ hup_0 hn0
    have hΨ_ratio_hi : ‖deriv Ψ (uhpPolar ρ φ_ang)‖ ≤ Real.exp 9 * ‖deriv Ψ (Complex.I * (ρ : ℂ))‖ := by
      calc ‖deriv Ψ (uhpPolar ρ φ_ang)‖ ≤ 96 / r₀ := hΨa.2.1
        _ = (96 / (32 / 2187)) * ((32 / 2187) / r₀) := by ring
        _ ≤ Real.exp 9 * ‖deriv Ψ (Complex.I * (ρ : ℂ))‖ :=
            mul_le_mul h6561 hΨ0.1 (by positivity) (Real.exp_pos _).le
    have hΨ_ratio_lo : Real.exp (-9) * ‖deriv Ψ (Complex.I * (ρ : ℂ))‖ ≤ ‖deriv Ψ (uhpPolar ρ φ_ang)‖ := by
      have h1 : ‖deriv Ψ (Complex.I * (ρ : ℂ))‖ ≤ Real.exp 9 * ‖deriv Ψ (uhpPolar ρ φ_ang)‖ := by
        calc ‖deriv Ψ (Complex.I * (ρ : ℂ))‖ ≤ 96 / r₀ := hΨ0.2.1
          _ = (96 / (32 / 2187)) * ((32 / 2187) / r₀) := by ring
          _ ≤ Real.exp 9 * ‖deriv Ψ (uhpPolar ρ φ_ang)‖ :=
              mul_le_mul h6561 hΨa.1 (by positivity) (Real.exp_pos _).le
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-9)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
    rw [hΦ_deriv_chain _ hup_a (by linarith), hΦ_deriv_chain _ hup_0 (by linarith), norm_mul, norm_mul]
    constructor
    · have h1 := Real.exp_le_exp.mpr (abs_le.mp hlog_φt).1
      rw [Real.exp_log (div_pos hda_pos hd0_pos), Real.exp_neg, hpow15, ← inv_pow, inv_div] at h1
      have h2 := (le_div_iff₀ hd0_pos).mp h1
      calc Real.exp (-9) * (ε / Real.pi) ^ 15 * (‖deriv φ_tilde (Ψ (Complex.I * (ρ : ℂ)))‖ * ‖deriv Ψ (Complex.I * (ρ : ℂ))‖)
          = ((ε / Real.pi) ^ 15 * ‖deriv φ_tilde (Ψ (Complex.I * (ρ : ℂ)))‖) *
              (Real.exp (-9) * ‖deriv Ψ (Complex.I * (ρ : ℂ))‖) := by ring
        _ ≤ ‖deriv φ_tilde (Ψ (uhpPolar ρ φ_ang))‖ * ‖deriv Ψ (uhpPolar ρ φ_ang)‖ :=
            mul_le_mul h2 hΨ_ratio_lo (by positivity) (by positivity)
    · have h1 := Real.exp_le_exp.mpr (abs_le.mp hlog_φt).2
      rw [Real.exp_log (div_pos hda_pos hd0_pos), hpow15] at h1
      have h2 := (div_le_iff₀ hd0_pos).mp h1
      calc ‖deriv φ_tilde (Ψ (uhpPolar ρ φ_ang))‖ * ‖deriv Ψ (uhpPolar ρ φ_ang)‖
          ≤ ((Real.pi / ε) ^ 15 * ‖deriv φ_tilde (Ψ (Complex.I * (ρ : ℂ)))‖) *
              (Real.exp 9 * ‖deriv Ψ (Complex.I * (ρ : ℂ))‖) :=
            mul_le_mul h2 hΨ_ratio_hi (norm_nonneg _) (by positivity)
        _ = Real.exp 9 * (Real.pi / ε) ^ 15 * (‖deriv φ_tilde (Ψ (Complex.I * (ρ : ℂ)))‖ * ‖deriv Ψ (Complex.I * (ρ : ℂ))‖) := by ring
  -- Vertical axis derivative comparison: `‖deriv Φ (I * ρ)‖ ≍ α * ‖deriv φ (dyadR j * e^{iθ})‖`!
  have hΦ_axis_deriv : ∀ (j : ℕ), K_loc ≤ j → ∀ ρ : ℝ, (2 : ℝ)⁻¹ ^ (j + 1) ≤ ρ → ρ ≤ (2 : ℝ)⁻¹ ^ j →
      Real.exp (-5) * (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) ≤
        ‖deriv Φ (Complex.I * (ρ : ℂ))‖ ∧
      ‖deriv Φ (Complex.I * (ρ : ℂ))‖ ≤
        Real.exp 6 * (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) := by
    intro j hjK ρ hρ_lo hρ_hi
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
    have hρ_loc : ρ ≤ (2 : ℝ)⁻¹ ^ K_loc := hρ_hi.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hjK)
    have hρ_le1 : ρ ≤ 1 := hρ_loc.trans (hK_loc_spec.2.1.trans (min_le_right _ _))
    have hup : Complex.I * (ρ : ℂ) ∈ uhp := by change 0 < (Complex.I * (ρ : ℂ)).im; simpa using hρ0
    have hz_dom : Complex.I * (ρ : ℂ) ∈ uhp \ {z_p} := ⟨hup, fun heq => by
      have hn : ‖Complex.I * (ρ : ℂ)‖ = ρ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
      have h1 : ρ ≤ r₀ / 2 := hρ_loc.trans hK_loc_r0
      rw [heq] at hn; dsimp [r₀] at h1; linarith⟩
    have hφ_ne : φ (cayley θ (Complex.I * (ρ : ℂ))) ≠ 0 := hφ_ne0 _ hz_dom
    have hder_Φ : deriv Φ (Complex.I * (ρ : ℂ)) =
        -((c : ℂ) * (deriv φ (cayley θ (Complex.I * (ρ : ℂ))) * deriv (cayley θ) (Complex.I * (ρ : ℂ)))) /
          (φ (cayley θ (Complex.I * (ρ : ℂ)))) ^ 2 := by
      have hd1 : HasDerivAt (fun u => φ (cayley θ u))
          (deriv φ (cayley θ (Complex.I * (ρ : ℂ))) * deriv (cayley θ) (Complex.I * (ρ : ℂ))) (Complex.I * (ρ : ℂ)) :=
        HasDerivAt.comp (h₂ := φ) (h := cayley θ) (Complex.I * (ρ : ℂ))
          (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds (cayley_mem_ball θ hup))).hasDerivAt
          (by have hc := cayley_hasDerivAt θ hup; rwa [← hc.deriv] at hc)
      have hd2 : HasDerivAt Φ
          (-((c : ℂ) * (deriv φ (cayley θ (Complex.I * (ρ : ℂ))) * deriv (cayley θ) (Complex.I * (ρ : ℂ)))) /
            (φ (cayley θ (Complex.I * (ρ : ℂ)))) ^ 2) (Complex.I * (ρ : ℂ)) :=
        ((hasDerivAt_const (Complex.I * (ρ : ℂ)) z₀).add
          ((hasDerivAt_const (Complex.I * (ρ : ℂ)) (c : ℂ)).div hd1 hφ_ne)).congr_deriv (by field_simp [hφ_ne]; ring)
      exact hd2.deriv
    have hnorm_Φ : ‖deriv Φ (Complex.I * (ρ : ℂ))‖ =
        (c / ‖φ (cayley θ (Complex.I * (ρ : ℂ)))‖ ^ 2) *
          ‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖ * (2 / (1 + ρ) ^ 2) := by
      rw [hder_Φ, norm_div, norm_neg, norm_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, cayley_norm_deriv θ hup]
      have hden_norm : ‖Complex.I + Complex.I * (ρ : ℂ)‖ = 1 + ρ := by
        rw [show Complex.I + Complex.I * (ρ : ℂ) = Complex.I * (((1 + ρ : ℝ) : ℂ)) by push_cast; ring,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [hden_norm]; ring
    obtain ⟨hφ_lo, hφ_hi⟩ := haxis_norm_q ρ hρ0 hρ_loc
    have hrad_b := radial_block_distortion_bound hφ hbij.injOn θ j hρ_lo hρ_hi
    have hdρ_pos : 0 < ‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖ :=
      norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn (cayley_mem_ball θ hup))
    have hmem_j : (dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [← cayley_vertical_dyad θ j]
      refine cayley_mem_ball θ ?_
      change 0 < (Complex.I * (((2 : ℝ)⁻¹ ^ j : ℝ) : ℂ)).im
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; simp
    have hdj_pos : 0 < ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ :=
      norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hmem_j)
    have hd_lo : Real.exp (-3) * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
        ‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖ := by
      have h1 := Real.exp_le_exp.mpr (abs_le.mp hrad_b).1
      rw [Real.exp_log (div_pos hdρ_pos hdj_pos)] at h1; exact (le_div_iff₀ hdj_pos).mp h1
    have hd_hi : ‖deriv φ (cayley θ (Complex.I * (ρ : ℂ)))‖ ≤
        Real.exp 3 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
      have h1 := Real.exp_le_exp.mpr (abs_le.mp hrad_b).2
      rw [Real.exp_log (div_pos hdρ_pos hdj_pos)] at h1; exact (div_le_iff₀ hdj_pos).mp h1
    have hc_lo : (4 / 9 : ℝ) * α ≤ c / ‖φ (cayley θ (Complex.I * (ρ : ℂ)))‖ ^ 2 := by
      dsimp [α]; rw [show (4 / 9 : ℝ) * (c / ‖q‖ ^ 2) = c / ((3 * ‖q‖ / 2) ^ 2) by ring]
      exact div_le_div_of_nonneg_left hc.le (sq_pos_of_pos (by linarith only [hφ_lo, hq_pos])) (by nlinarith only [hφ_lo, hφ_hi, hq_pos])
    have hc_hi : c / ‖φ (cayley θ (Complex.I * (ρ : ℂ)))‖ ^ 2 ≤ 4 * α := by
      dsimp [α]; rw [show 4 * (c / ‖q‖ ^ 2) = c / ((‖q‖ / 2) ^ 2) by ring]
      exact div_le_div_of_nonneg_left hc.le (sq_pos_of_pos (by linarith only [hq_pos])) (by nlinarith only [hφ_lo, hq_pos])
    have h2_lo : (1 / 2 : ℝ) ≤ 2 / (1 + ρ) ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith only [hρ0, hρ_le1]
    have h2_hi : 2 / (1 + ρ) ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hρ0]
    have he2 : (9 / 2 : ℝ) ≤ Real.exp 2 := by
      have he : (2.69 : ℝ) ≤ Real.exp 1 := exp_one_gt_269.le
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith only [he]
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_269]
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3).trans (pow_le_pow_left₀ (by norm_num) he 3)
    rw [hnorm_Φ]
    constructor
    · have hcoef : Real.exp (-5) ≤ (4 / 9 : ℝ) * Real.exp (-3) * (1 / 2) := by
        have h1 : Real.exp (-2) ≤ 2 / 9 := by
          rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by norm_num; linarith)
        calc Real.exp (-5) = Real.exp (-2) * Real.exp (-3) := by rw [← Real.exp_add]; norm_num
          _ ≤ (2 / 9) * Real.exp (-3) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (4 / 9 : ℝ) * Real.exp (-3) * (1 / 2) := by ring
      calc Real.exp (-5) * (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
          ≤ ((4 / 9 : ℝ) * Real.exp (-3) * (1 / 2)) * (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = ((4 / 9 : ℝ) * α) * (Real.exp (-3) * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul hc_lo hd_lo (by positivity) (by positivity)) h2_lo (by norm_num) (by positivity)
    · have hcoef : (4 * Real.exp 3 * 2 : ℝ) ≤ Real.exp 6 := by
        calc 4 * Real.exp 3 * 2 = 8 * Real.exp 3 := by ring
          _ ≤ Real.exp 3 * Real.exp 3 := mul_le_mul_of_nonneg_right he3 (Real.exp_pos _).le
          _ = Real.exp 6 := by rw [← Real.exp_add]; norm_num
      calc _ ≤ (4 * α) * (Real.exp 3 * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) * 2 :=
            mul_le_mul (mul_le_mul hc_hi hd_hi (norm_nonneg _) (by positivity)) h2_hi (by positivity) (by positivity)
        _ = (4 * Real.exp 3 * 2) * (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  refine
    { U := U
      hU_open := hU_open
      φ := φ
      ψ := ψ
      hφ := hφ
      hψ := hψ
      hbij := hbij
      hleft := hleft
      K := K
      θ := θ
      hmak := hmak
      z_p := z_p
      Φ := Φ
      Φ_inv := Φ_inv
      p := p
      hp_S := hp_S
      hΦ_holo := hΦ_holo
      hΦ_inv_cont := hΦ_inv_cont
      hΦ_bij := hΦ_bij
      hΦ_left := hΦ_left
      hΦ_right := hΦ_right
      α := α
      hα_pos := hα_pos
      K_loc := K_loc
      hK_loc := hK_loc
      hz_p_out := fun z _ hle heq => by
        rw [heq] at hle; have h1 := hle.trans hK_loc_r0; dsimp [r₀] at h1; linarith
      hΦ_dist_lo := fun ε hε0 hε1 j hjK z hz_uhp hz_lo hz_hi hz_ang => by
        have hε_pi : ε < Real.pi / 2 := by linarith [Real.pi_gt_three]
        set ρ : ℝ := ‖z‖
        have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hz_lo
        have hρ_le : ρ ≤ r₀ / 2 := hz_hi.trans ((pow_le_pow_of_le_one (by positivity) (by norm_num) hjK).trans hK_loc_r0)
        set φ_ang : ℝ := Complex.arg (-Complex.I * z)
        have hφ_bd : |φ_ang| ≤ Real.pi / 2 - ε := abs_arg_le_of_sin_mul_norm_le hz_uhp hε0 hε_pi hz_ang
        have hz_pol : uhpPolar ρ φ_ang = z := uhpPolar_eq_self hz_uhp
        -- Koebe lower bound on `φ_tilde` at `Ψ z`:
        have hp_compl : p ∈ (φ_tilde '' Metric.ball (0 : ℂ) 1)ᶜ := by
          rintro ⟨u, hu, hEq⟩
          have hmemΩ : φ_tilde u ∈ Ωx := hΦ_maps _ (hru_dom u hu)
          rw [hEq] at hmemΩ; exact hΩ_sub hmemΩ hp_S
        have hkb := (koebe_infDist_lower hφt_diff hφt_inj ⟨p, hp_compl⟩ (hΨ_mem z hz_uhp (by linarith))).trans
          (Metric.infDist_le_dist_of_mem hp_compl)
        rw [hφt_Ψ z hz_uhp (by linarith), dist_eq_norm] at hkb
        have hdΨ_pos : 0 < ‖deriv Ψ z‖ := lt_of_lt_of_le (by positivity) (hΨ_bounds z hz_uhp hρ_le).1
        have hΨ_inv := (hΨ_bounds z hz_uhp hρ_le).2.2.2
        have hchain : ‖deriv Φ z‖ = ‖deriv φ_tilde (Ψ z)‖ * ‖deriv Ψ z‖ := by
          rw [hΦ_deriv_chain z hz_uhp (by linarith), norm_mul]
        have h16 : (1 / 6 : ℝ) * z.im * ‖deriv Φ z‖ ≤ ‖Φ z - p‖ := by
          calc (1 / 6 : ℝ) * z.im * ‖deriv Φ z‖
              = (1 / 4 : ℝ) * ((2 / 3) * z.im) * (‖deriv φ_tilde (Ψ z)‖ * ‖deriv Ψ z‖) := by rw [hchain]; ring
            _ ≤ (1 / 4 : ℝ) * ((1 - ‖Ψ z‖ ^ 2) / ‖deriv Ψ z‖) * (‖deriv φ_tilde (Ψ z)‖ * ‖deriv Ψ z‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΨ_inv (by norm_num)) (by positivity)
            _ = (1 / 4 : ℝ) * (1 - ‖Ψ z‖ ^ 2) * ‖deriv φ_tilde (Ψ z)‖ := by field_simp [hdΨ_pos.ne']
            _ ≤ ‖Φ z - p‖ := hkb
        have harc_lo := (hΦ_arc_deriv ε ρ φ_ang hε0 hε1 hρ0 hρ_le hφ_bd).1
        rw [hz_pol] at harc_lo
        have hax_lo := (hΦ_axis_deriv j hjK ρ hz_lo hz_hi).1
        have hsin_lb : (2 / Real.pi) * ε ≤ Real.sin ε := Real.mul_le_sin hε0.le hε_pi.le
        have him_lb : (ε / Real.pi) * (2 : ℝ)⁻¹ ^ j ≤ z.im := by
          have hsin_nn : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith [Real.pi_pos])
          have h1 : (2 / Real.pi) * ε * (2 : ℝ)⁻¹ ^ (j + 1) ≤ Real.sin ε * ρ :=
            mul_le_mul hsin_lb hz_lo (by positivity) hsin_nn
          rw [show (2 / Real.pi) * ε * (2 : ℝ)⁻¹ ^ (j + 1) = (ε / Real.pi) * (2 : ℝ)⁻¹ ^ j by rw [pow_succ]; ring] at h1
          linarith
        have h6_exp : Real.exp (-6) ≤ 1 / 6 := by
          rw [Real.exp_neg]; refine (inv_le_comm₀ (Real.exp_pos 6) (by norm_num)).mpr ?_
          rw [show ((1 : ℝ) / 6)⁻¹ = (6 : ℝ) by norm_num]
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_269]
          rw [show Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
          exact (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ 6).trans (pow_le_pow_left₀ (by norm_num) he 6)
        have hderiv_lo : Real.exp (-14) * (ε / Real.pi) ^ 15 *
            (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) ≤ ‖deriv Φ z‖ := by
          calc Real.exp (-14) * (ε / Real.pi) ^ 15 * (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
              = Real.exp (-9) * (ε / Real.pi) ^ 15 * (Real.exp (-5) * (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)) := by
                rw [show Real.exp (-14) = Real.exp (-9) * Real.exp (-5) by rw [← Real.exp_add]; norm_num]; ring
            _ ≤ Real.exp (-9) * (ε / Real.pi) ^ 15 * ‖deriv Φ (Complex.I * (ρ : ℂ))‖ :=
                mul_le_mul_of_nonneg_left hax_lo (mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg hε0.le Real.pi_pos.le) 15))
            _ ≤ ‖deriv Φ z‖ := harc_lo
        calc Real.exp (-20) * (ε / Real.pi) ^ 16 * (α * dyadScale φ θ j)
            = Real.exp (-6) * ((ε / Real.pi) * (2 : ℝ)⁻¹ ^ j) *
                (Real.exp (-14) * (ε / Real.pi) ^ 15 * (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)) := by
              unfold dyadScale
              rw [show Real.exp (-20) = Real.exp (-6) * Real.exp (-14) by rw [← Real.exp_add]; norm_num, pow_succ]; ring
          _ ≤ (1 / 6) * z.im * ‖deriv Φ z‖ := by
              have hA := mul_le_mul h6_exp him_lb (mul_nonneg (div_nonneg hε0.le Real.pi_pos.le) (by positivity)) (by norm_num)
              exact mul_le_mul hA hderiv_lo
                (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg hε0.le Real.pi_pos.le) 15)) (by positivity))
                (mul_nonneg (by norm_num) (show 0 < z.im from hz_uhp).le)
          _ ≤ ‖Φ z - p‖ := h16
      hΦ_dist_hi := fun ε hε0 hε1 j hjK z hz_uhp hz_lo hz_hi hz_ang => by
        have hε_pi : ε < Real.pi / 2 := by linarith [Real.pi_gt_three]
        set ρ : ℝ := ‖z‖
        have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hz_lo
        have hρ_loc : ρ ≤ (2 : ℝ)⁻¹ ^ K_loc := hz_hi.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hjK)
        have hρ_le : ρ ≤ r₀ / 2 := hρ_loc.trans hK_loc_r0
        let φ_ang : ℝ := Complex.arg (-Complex.I * z)
        have hφ_bd : |φ_ang| ≤ Real.pi / 2 - ε := abs_arg_le_of_sin_mul_norm_le hz_uhp hε0 hε_pi hz_ang
        have hz_pol : uhpPolar ρ φ_ang = z := uhpPolar_eq_self hz_uhp
        have hax_hi := (hΦ_axis_deriv j hjK ρ hz_lo hz_hi).2
        -- Arc piece via `complex_mvt_norm_le` on `t ↦ Φ (uhpPolar ρ t)`!
        let C_arc : ℝ := Real.exp 15 * (Real.pi / ε) ^ 15 * (α * dyadScale φ θ j)
        have hC_nn : 0 ≤ C_arc := mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg Real.pi_pos.le hε0.le) 15))
          (mul_nonneg hα_pos.le (dyadScale_pos hφ hbij.injOn θ j).le)
        have harc_der : ∀ t : ℝ, |t| ≤ Real.pi / 2 - ε →
            HasDerivAt (fun s : ℝ => Φ (uhpPolar ρ s))
              (deriv Φ (uhpPolar ρ t) * (Complex.I * uhpPolar ρ t)) t := fun t ht => by
          have hup : uhpPolar ρ t ∈ uhp := uhpPolar_mem_uhp hρ0 (ht.trans_lt (by linarith))
          have hdom : uhpPolar ρ t ∈ uhp \ {z_p} := ⟨hup, fun heq => by
            have hn := uhpPolar_norm hρ0.le t; have h1 := hρ_le; rw [heq] at hn; dsimp [r₀] at h1; linarith⟩
          let P : ℂ → ℂ := fun w => Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * w)
          have hd1 : HasDerivAt P (Complex.I * P (t : ℂ)) (t : ℂ) := by
            have h0 : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I (t : ℂ) := by
              simpa using (hasDerivAt_id (t : ℂ)).const_mul Complex.I
            exact ((h0.cexp).const_mul (Complex.I * (ρ : ℂ))).congr_deriv (by dsimp [P]; ring)
          have hΦ_d : HasDerivAt Φ (deriv Φ (P (t : ℂ))) (P (t : ℂ)) :=
            (hΦ_holo.differentiableAt ((isOpen_uhp.sdiff isClosed_singleton).mem_nhds hdom)).hasDerivAt
          have hd2 : HasDerivAt (fun w : ℂ => Φ (P w)) (deriv Φ (P (t : ℂ)) * (Complex.I * P (t : ℂ))) (t : ℂ) :=
            HasDerivAt.comp (h₂ := Φ) (h := P) (t : ℂ) hΦ_d hd1
          exact hd2.comp_ofReal
        have harc_bd : ∀ t : ℝ, |t| ≤ Real.pi / 2 - ε →
            ‖deriv Φ (uhpPolar ρ t) * (Complex.I * uhpPolar ρ t)‖ ≤ C_arc := fun t ht => by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, uhpPolar_norm hρ0.le]
          have h1 := (hΦ_arc_deriv ε ρ t hε0 hε1 hρ0 hρ_le ht).2
          calc ‖deriv Φ (uhpPolar ρ t)‖ * ρ
              ≤ (Real.exp 9 * (Real.pi / ε) ^ 15 * ‖deriv Φ (Complex.I * (ρ : ℂ))‖) * (2 : ℝ)⁻¹ ^ j :=
                mul_le_mul h1 hz_hi hρ0.le (by positivity)
            _ ≤ (Real.exp 9 * (Real.pi / ε) ^ 15 *
                  (Real.exp 6 * (α * ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖))) * (2 : ℝ)⁻¹ ^ j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax_hi
                  (mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg Real.pi_pos.le hε0.le) 15))) (by positivity)
            _ = C_arc := by
                dsimp [C_arc]; unfold dyadScale
                rw [show Real.exp 15 = Real.exp 9 * Real.exp 6 by rw [← Real.exp_add]; norm_num]; ring
        have harc_piece : ‖Φ z - Φ (Complex.I * (ρ : ℂ))‖ ≤ (Real.pi / 2) * C_arc := by
          have hmvt : ‖Φ z - Φ (Complex.I * (ρ : ℂ))‖ ≤ C_arc * |φ_ang| := by
            rw [← hz_pol, ← uhpPolar_zero]
            let f_arc : ℝ → ℂ := fun s => Φ (uhpPolar ρ s)
            let f'_arc : ℝ → ℂ := fun t => deriv Φ (uhpPolar ρ t) * (Complex.I * uhpPolar ρ t)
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
          calc ‖Φ z - Φ (Complex.I * (ρ : ℂ))‖ ≤ C_arc * |φ_ang| := hmvt
            _ ≤ C_arc * (Real.pi / 2) := mul_le_mul_of_nonneg_left (hφ_bd.trans (by linarith only [hε0])) hC_nn
            _ = (Real.pi / 2) * C_arc := mul_comm _ _
        -- Axis + tail piece `‖Φ (I * ρ) - p‖` via `stolz_slice_radius_bounds` with `ε = 1`!
        have hup_0 : Complex.I * (ρ : ℂ) ∈ uhp := by change 0 < (Complex.I * (ρ : ℂ)).im; simpa using hρ0
        have hn0 : ‖Complex.I * (ρ : ℂ)‖ = ρ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
        have hst1 := (stolz_slice_radius_bounds hU_open hφ hψ hbij hleft hmak zero_lt_one le_rfl
          (hK_loc.trans hjK) hup_0 (by rw [hn0]; exact hz_lo) (by rw [hn0]; exact hz_hi)
          (by rw [hn0]; simp; exact mul_le_of_le_one_left hρ0.le (Real.sin_le_one 1))).2
        have hφ0_lo := (haxis_norm_q ρ hρ0 hρ_loc).1
        have hφ0_ne : φ (cayley θ (Complex.I * (ρ : ℂ))) ≠ 0 := norm_pos_iff.mp (by linarith)
        have haxis_tail : ‖Φ (Complex.I * (ρ : ℂ)) - p‖ ≤
            2 * Real.pi ^ 6 * Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) *
              (α * dyadScale φ θ j) := by
          have halg : Φ (Complex.I * (ρ : ℂ)) - p =
              (c : ℂ) * (q - φ (cayley θ (Complex.I * (ρ : ℂ)))) /
                (φ (cayley θ (Complex.I * (ρ : ℂ))) * q) := by
            dsimp only [Φ, p, Tinv]; field_simp [hφ0_ne, hq_ne0]; ring
          rw [halg, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
            norm_sub_rev]
          have hcoef : c / (‖φ (cayley θ (Complex.I * (ρ : ℂ)))‖ * ‖q‖) ≤ 2 * α := by
            dsimp [α]; rw [show 2 * (c / ‖q‖ ^ 2) = c / ((‖q‖ / 2) * ‖q‖) by ring]
            exact div_le_div_of_nonneg_left hc.le (mul_pos (half_pos hq_pos) hq_pos)
              (mul_le_mul_of_nonneg_right hφ0_lo hq_pos.le)
          have h1 : c * ‖φ (cayley θ (Complex.I * (ρ : ℂ))) - q‖ / (‖φ (cayley θ (Complex.I * (ρ : ℂ)))‖ * ‖q‖) ≤
              2 * α * ‖φ (cayley θ (Complex.I * (ρ : ℂ))) - q‖ := by
            rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
          calc _ ≤ 2 * α * (Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) *
                (Real.pi / 1) ^ 6 * dyadScale φ θ j) :=
                h1.trans (mul_le_mul_of_nonneg_left hst1 (by positivity))
            _ = 2 * Real.pi ^ 6 * Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) *
                (α * dyadScale φ θ j) := by rw [div_one]; ring
        -- Combine arc + axis_tail!
        have htri : ‖Φ z - p‖ ≤ ‖Φ z - Φ (Complex.I * (ρ : ℂ))‖ + ‖Φ (Complex.I * (ρ : ℂ)) - p‖ := by
          have := norm_add_le (Φ z - Φ (Complex.I * (ρ : ℂ))) (Φ (Complex.I * (ρ : ℂ)) - p)
          rwa [sub_add_sub_cancel] at this
        have hpi_ge1 : 1 ≤ (Real.pi / ε) ^ 15 :=
          one_le_pow₀ ((one_le_div hε0).mpr (by linarith [Real.pi_gt_three]))
        have hE_ge1 : 1 ≤ Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) :=
          Real.one_le_exp (add_nonneg (mul_nonneg (by norm_num)
            (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]))) (by positivity))
        have hsum_coef : (Real.pi / 2) * Real.exp 15 + 2 * Real.pi ^ 6 ≤ Real.exp ((10 : ℝ) ^ 13) := by
          have he15 : Real.exp 15 ≤ 3 ^ 15 := by
            have he1 : Real.exp 1 ≤ 3 := by linarith [exp_one_lt_277]
            rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 15
          have hpi6 : Real.pi ^ 6 ≤ 4 ^ 6 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 6
          have hlin : (10 : ℝ) ^ 13 + 1 ≤ Real.exp ((10 : ℝ) ^ 13) := Real.add_one_le_exp _
          have h1 : (Real.pi / 2) * Real.exp 15 ≤ 2 * (3 : ℝ) ^ 15 :=
            mul_le_mul (by linarith [Real.pi_lt_four]) he15 (Real.exp_pos _).le (by norm_num)
          calc (Real.pi / 2) * Real.exp 15 + 2 * Real.pi ^ 6
              ≤ 2 * (3 : ℝ) ^ 15 + 2 * (4 : ℝ) ^ 6 := add_le_add h1 (mul_le_mul_of_nonneg_left hpi6 (by norm_num))
            _ ≤ (10 : ℝ) ^ 13 + 1 := by norm_num
            _ ≤ Real.exp ((10 : ℝ) ^ 13) := hlin
        have hds_nn : 0 ≤ α * dyadScale φ θ j := mul_nonneg hα_pos.le (dyadScale_pos hφ hbij.injOn θ j).le
        calc ‖Φ z - p‖ ≤ (Real.pi / 2) * C_arc +
              2 * Real.pi ^ 6 * Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) * (α * dyadScale φ θ j) :=
              htri.trans (add_le_add harc_piece haxis_tail)
          _ ≤ ((Real.pi / 2) * Real.exp 15 + 2 * Real.pi ^ 6) *
              Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) *
              (Real.pi / ε) ^ 15 * (α * dyadScale φ θ j) := by
              dsimp [C_arc]
              have hA : (Real.pi / 2) * (Real.exp 15 * (Real.pi / ε) ^ 15 * (α * dyadScale φ θ j)) ≤
                  (Real.pi / 2) * Real.exp 15 * Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) *
                    (Real.pi / ε) ^ 15 * (α * dyadScale φ θ j) := by
                have hnn : 0 ≤ (Real.pi / 2) * Real.exp 15 * (Real.pi / ε) ^ 15 * (α * dyadScale φ θ j) :=
                  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
                    (pow_nonneg (div_nonneg Real.pi_pos.le hε0.le) 15)) hds_nn
                have h1 := mul_le_mul_of_nonneg_left hE_ge1 hnn
                linarith only [h1]
              have hB : 2 * Real.pi ^ 6 * Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) * (α * dyadScale φ θ j) ≤
                  2 * Real.pi ^ 6 * Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) *
                    (Real.pi / ε) ^ 15 * (α * dyadScale φ θ j) := by
                have hnn : 0 ≤ 2 * Real.pi ^ 6 * Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) * (α * dyadScale φ θ j) :=
                  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg Real.pi_pos.le 6)) (Real.exp_pos _).le) hds_nn
                have h1 := mul_le_mul_of_nonneg_left hpi_ge1 hnn
                linarith only [h1]
              linarith only [hA, hB]
          _ ≤ Real.exp ((10 : ℝ) ^ 13) * Real.exp (80000 * Real.log ((j : ℝ) + 2) + 3 * (10 : ℝ) ^ 13) *
              (Real.pi / ε) ^ 15 * (α * dyadScale φ θ j) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsum_coef (Real.exp_pos _).le)
                (pow_nonneg (div_nonneg Real.pi_pos.le hε0.le) 15)) hds_nn
          _ = Real.exp (80000 * Real.log ((j : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) *
              (Real.pi / ε) ^ 15 * (α * dyadScale φ θ j) := by
              rw [← Real.exp_add]; congr 2; ring
      hΦ_bdry := fun η hη => by
        let K_η : Set ℂ := {w ∈ Ωx | η ≤ Metric.infDist w S}
        let M_η : Set ℂ := T '' K_η ∪ {0}
        have hM_sub_U : M_η ⊆ U := Set.union_subset_union_left _ (Set.image_mono fun _ h => h.1)
        have hM_bdd : Bornology.IsBounded M_η := by
          rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
          refine ⟨c / η, ?_⟩
          rintro u (⟨w, hw, rfl⟩ | rfl)
          · rw [Metric.mem_closedBall, dist_zero_right]
            have hdw : η ≤ ‖w - z₀‖ := by
              rw [← dist_eq_norm]; exact hw.2.trans (Metric.infDist_le_dist_of_mem hz₀)
            dsimp [T]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
            exact div_le_div_of_nonneg_left hc.le hη hdw
          · rw [Metric.mem_closedBall, dist_self]; positivity
        have hM_closed : IsClosed M_η := by
          rw [← closure_subset_iff_isClosed]
          intro u hu
          by_cases hu0 : u = 0
          · exact Or.inr hu0
          · left
            rw [closure_union, isClosed_singleton.closure_eq] at hu
            have hu_cl : u ∈ closure (T '' K_η) := hu.resolve_right hu0
            have hw_cl : Tinv u ∈ closure K_η := by
              rw [mem_closure_iff]
              intro O hO hmemO
              obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.mp hu_cl (Tinv ⁻¹' O ∩ {v : ℂ | v ≠ 0})
                (by
                  rw [isOpen_iff_mem_nhds]
                  rintro a ⟨ha1, ha2⟩
                  exact Filter.inter_mem
                    ((continuousAt_const.add (continuousAt_const.div continuousAt_id ha2)).preimage_mem_nhds (hO.mem_nhds ha1))
                    (isOpen_ne.mem_nhds ha2))
                ⟨hmemO, hu0⟩
              rcases hv2 with ⟨w, hwK, rfl⟩
              have hw_ne : w ≠ z₀ := fun h => hΩ_sub hwK.1 (h ▸ hz₀)
              exact ⟨w, by have h1 : Tinv (T w) ∈ O := hv1.1; rwa [hinv_T w hw_ne] at h1, hwK⟩
            have hw_dist : η ≤ Metric.infDist (Tinv u) S :=
              closure_minimal (fun _ h => by dsimp only [K_η] at h; exact h.2)
                (isClosed_le continuous_const (Metric.continuous_infDist_pt S)) hw_cl
            have hw_notS : Tinv u ∉ S := fun hS => by rw [Metric.infDist_zero_of_mem hS] at hw_dist; linarith
            have hw_clΩ : Tinv u ∈ closure Ωx := closure_mono (fun _ h => by dsimp only [K_η] at h; exact h.1) hw_cl
            have hw_Ω : Tinv u ∈ Ωx := by
              by_contra hnotΩ; exact hw_notS (hfront_Ω_S ⟨hw_clΩ, by rwa [hΩ_open.interior_eq]⟩)
            exact ⟨Tinv u, ⟨hw_Ω, hw_dist⟩, hT_inv u hu0⟩
        have hM_comp : IsCompact M_η := Metric.isCompact_of_isClosed_isBounded hM_closed hM_bdd
        obtain ⟨u₀, hu₀, hmax⟩ := hM_comp.exists_isMaxOn ⟨0, Or.inr rfl⟩
          (continuous_norm.comp_continuousOn (hψ.continuousOn.mono hM_sub_U))
        have hr_lt : ‖ψ u₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hψ_maps u₀ (hM_sub_U hu₀)
        refine ⟨‖ψ u₀‖, hr_lt, fun z hz hgt => ?_⟩
        by_contra hge; push Not at hge
        have hmemK : Φ z ∈ K_η := ⟨hΦ_maps z hz, hge⟩
        have hmemM : φ (cayley θ z) ∈ M_η := Or.inl ⟨Φ z, hmemK, hT_inv _ (hφ_ne0 z hz)⟩
        have hle : ‖ψ (φ (cayley θ z))‖ ≤ ‖ψ u₀‖ := hmax hmemM
        rw [hleft _ (cayley_mem_ball θ hz.1)] at hle; linarith }


end

end Conjectures.BrownianBuriedPoints.LandingMain

open Conjectures.BrownianBuriedPoints.LandingAux
open Conjectures.BrownianBuriedPoints.LandingRiemannMap
open Conjectures.BrownianBuriedPoints.LandingHarmonicLaw
open Conjectures.BrownianBuriedPoints.LandingPassReduction
open Conjectures.BrownianBuriedPoints.LandingSliceBudget
open Conjectures.BrownianBuriedPoints.LandingThreeStage
open Conjectures.BrownianBuriedPoints.LandingMain

theorem Conjectures.BrownianBuriedPoints.Landing : (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let Y (y : ℂ) (f : Ω) (t : ℝ) := y + X f t
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set ℂ, IsCompact S → IsConnected S → ¬S.Subsingleton →
    ∀ x : ℂ, x ∉ S → ∀ᶠ f in MeasureTheory.ae μ,
    let p := Y x f (sInf {t : ℝ | 0 ≤ t ∧ Y x f t ∈ S})
    ∃ δ : ℝ, 0 < δ ∧ ∀ s R : ℝ, 0 < s → s < δ → s < R → R ≤ Metric.diam S / 4 →
    let l := Real.log (R/s)
    10 ≤ l → ∀ c : ℂ, dist c p ≤ s → ∀ y : ℂ,
    let A (U : Set ℂ) := μ.real {g | ∃ t : ℝ, 0 ≤ t ∧ Y y g t ∈ U ∧ Disjoint (Y y g '' Set.Ico 0 t) S}
    let D := C * Real.exp (-l + C * Real.sqrt (l * Real.log (2 + Real.log (1/s))))
    (R/8 ≤ dist y c → A (Metric.closedBall c (8*s)) ≤ D) ∧
    (dist y c ≤ 8*s → A (Metric.sphere c (R/2)) ≤ D)
    ∧ let pass (u v : ℝ) := μ.real {g | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
    dist (Y y g a) c = u ∧ dist (Y y g b) c = v ∧
    (∀ t ∈ Set.Ico 0 b, dist (Y y g t) c ≠ v) ∧
    (∀ t ∈ Set.Ioo a b, dist (Y y g t) c ≠ u ∧ Y y g t ∉ S)}
    (dist y c ≤ s → pass s R ≤ D) ∧ (R ≤ dist y c → pass R s ≤ D)) := by
  dsimp only
  intro P hP hB
  have : MeasureTheory.IsProbabilityMeasure P := hP
  refine ⟨C_threeStage + 10, by dsimp [C_threeStage]; norm_num, fun S hS_comp hS_conn hS_ns x hx => ?_⟩
  have hC₀_ge1 : (1 : ℝ) ≤ C_threeStage := by dsimp [C_threeStage]; norm_num
  have hYeq : ∀ y g, Y y g = fun t => y + ((g.1 t.toNNReal : ℂ) + (g.2 t.toNNReal : ℂ) * Complex.I) := fun _ _ => rfl
  by_cases hbdd : Bornology.IsBounded (connectedComponentIn Sᶜ x)
  · obtain ⟨hU_open, hU_conn, hU_ne, hunb⟩ :=
      bounded_component_unbounded_compl hS_comp hS_conn hx hbdd
    obtain ⟨φ, ψ, hφ, hψ, hbij, _, hleft, hright, hφ0⟩ :=
      riemann_mapping_theorem hU_open hU_conn hU_ne hunb (mem_connectedComponentIn hx)
    filter_upwards [ae_landingPt_makarov_bounded hB hS_comp hS_conn hS_ns hx hφ hψ hbij hleft hφ0]
      with f ⟨θ, _, ⟨K, hmak⟩, hland⟩
    let d : MakarovSliceData S x :=
      makarovSliceData_bounded hS_comp hbdd hφ hψ hbij hleft hright hmak
    obtain ⟨δ₀, R₀, hδ₀, hR₀, hR₀_diam, hloc⟩ :=
      threeStage_local_AEvent_bounds hB hS_comp hS_conn hS_ns d
    have hfour := landing_all_four_of_local_AEvent hB hS_comp.isClosed hC₀_ge1 hδ₀ hR₀ hR₀_diam hloc
    have hdp : d.p = landingPt S x f := hland.symm
    simpa only [hdp, landingPt, hitTime, AEvent, passEvent, landingBound, hYeq, Y,
      Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase.X] using hfour
  · obtain ⟨z₁, hz₁⟩ := hS_conn.nonempty
    obtain ⟨hU_open, hU_conn, hU_ne, hunb⟩ :=
      inverted_component_unbounded_compl hS_comp hS_conn hS_ns hx hbdd hz₁ zero_lt_one
    have hTx_U : ((1 : ℝ) : ℂ) / (x - z₁) ∈
        (fun z : ℂ => ((1 : ℝ) : ℂ) / (z - z₁)) '' connectedComponentIn Sᶜ x ∪ {0} :=
      Or.inl ⟨x, mem_connectedComponentIn hx, rfl⟩
    obtain ⟨φ, ψ, hφ, hψ, hbij, _, hleft, hright, hφ0⟩ :=
      riemann_mapping_theorem hU_open hU_conn hU_ne hunb hTx_U
    filter_upwards [ae_landingPt_makarov_inverted hB hS_comp hS_conn hS_ns hx hz₁ zero_lt_one
      hU_open hφ hψ hbij hleft hφ0] with f ⟨θ, _, ⟨K, hmak⟩, hne_z₁, hTland⟩
    let d : MakarovSliceData S x :=
      makarovSliceData_inverted hS_comp hx hz₁ zero_lt_one hU_open hφ hψ hbij hleft hright hmak
    obtain ⟨δ₀, R₀, hδ₀, hR₀, hR₀_diam, hloc⟩ :=
      threeStage_local_AEvent_bounds hB hS_comp hS_conn hS_ns d
    have hfour := landing_all_four_of_local_AEvent hB hS_comp.isClosed hC₀_ge1 hδ₀ hR₀ hR₀_diam hloc
    have hdp : d.p = landingPt S x f := by
      change z₁ + ((1 : ℝ) : ℂ) / Conjectures.BrownianBuriedPoints.LandingMakarovMGF.radialLimit φ θ = landingPt S x f
      rw [← hTland, Complex.ofReal_one, one_div_one_div, add_sub_cancel]
    simpa only [hdp, landingPt, hitTime, AEvent, passEvent, landingBound, hYeq, Y,
      Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase.X] using hfour
