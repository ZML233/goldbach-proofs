import Conjectures.BrownianBuriedPoints.Landing.StolzCone
import Conjectures.BrownianBuriedPoints.Landing.CarlemanAnnulus
import Mathlib.Analysis.Real.Pi.Bounds
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingSliceBudget

open Complex Set Topology Filter Metric MeasureTheory ProbabilityTheory
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceHarmonicMVP
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open Conjectures.BrownianBuriedPoints.LandingAux
open Conjectures.BrownianBuriedPoints.LandingMakarovMGF
open Conjectures.BrownianBuriedPoints.LandingHarmonicLaw
open Conjectures.BrownianBuriedPoints.LandingStolzCone
open Conjectures.BrownianBuriedPoints.LandingCarlemanAnnulus
open scoped ENNReal NNReal Real

noncomputable section

/-! ### 1. Affine-invariant Carleman annulus crossing bounds -/

private lemma scaleMap_comp_inv {c : ℝ≥0} (hc : c ≠ 0) (f : F) :
    scaleMap c⁻¹ (scaleMap c f) = f := by
  ext t
  change (Real.sqrt ((c⁻¹ : ℝ≥0) : ℝ))⁻¹ * ((Real.sqrt (c : ℝ))⁻¹ * f (c * (c⁻¹ * t))) = f t
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hsq : Real.sqrt ((c⁻¹ : ℝ≥0) : ℝ) = (Real.sqrt (c : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, Real.sqrt_inv]
  rw [hsq, inv_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc_pos).ne', one_mul,
    ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private def scaleMap2_equiv {c : ℝ≥0} (hc : c ≠ 0) : Ω ≃ᵐ Ω where
  toFun := scaleMap2 c
  invFun := scaleMap2 c⁻¹
  left_inv f := Prod.ext (scaleMap_comp_inv hc f.1) (scaleMap_comp_inv hc f.2)
  right_inv f := by
    have hci : c⁻¹ ≠ 0 := inv_ne_zero hc
    have h1 := scaleMap_comp_inv hci f.1
    have h2 := scaleMap_comp_inv hci f.2
    rw [inv_inv] at h1 h2
    exact Prod.ext h1 h2
  measurable_toFun := measurable_scaleMap2 c
  measurable_invFun := measurable_scaleMap2 c⁻¹

/-- Angular slice measure at center `p` and log-radius `u = log ‖w - p‖`. -/
def sliceAngleAt (p : ℂ) (V : Set ℂ) (u : ℝ) : ℝ :=
  sliceAngle ((fun w : ℂ => w - p) '' V) u

lemma sliceAngleAt_nonneg (p : ℂ) (V : Set ℂ) (u : ℝ) : 0 ≤ sliceAngleAt p V u :=
  sliceAngle_nonneg _ _

lemma sliceAngleAt_le_two_pi (p : ℂ) (V : Set ℂ) (u : ℝ) : sliceAngleAt p V u ≤ 2 * Real.pi :=
  sliceAngle_le_two_pi _ _

lemma sliceAngleAt_mono (p : ℂ) {V₁ V₂ : Set ℂ} (hsub : V₁ ⊆ V₂) (u : ℝ) :
    sliceAngleAt p V₁ u ≤ sliceAngleAt p V₂ u :=
  sliceAngle_mono (Set.image_mono hsub) u

lemma isOpen_sub_image (p : ℂ) {V : Set ℂ} (hV : IsOpen V) :
    IsOpen ((fun w : ℂ => w - p) '' V) := by
  have heq : (fun w : ℂ => w - p) '' V = (fun z : ℂ => z + p) ⁻¹' V := by
    ext z; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, h⟩ => by rw [← h, sub_add_cancel]; exact hw,
      fun hz => ⟨z + p, hz, add_sub_cancel_right z p⟩⟩
  rw [heq]; exact hV.preimage (continuous_id.add continuous_const)

lemma measurable_sliceAngleAt (p : ℂ) {V : Set ℂ} (hV : IsOpen V) :
    Measurable (sliceAngleAt p V) :=
  measurable_sliceAngle (isOpen_sub_image p hV)

lemma sliceAngleAt_disjoint_add (p : ℂ) {V₁ V₂ : Set ℂ} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hdisj : Disjoint V₁ V₂) (u : ℝ) :
    sliceAngleAt p V₁ u + sliceAngleAt p V₂ u ≤ 2 * Real.pi := by
  refine sliceAngle_disjoint_add (isOpen_sub_image p hV₁) (isOpen_sub_image p hV₂) ?_ u
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, h2⟩
  have heq : w₁ = w₂ := sub_left_inj.mp h2.symm
  exact Set.disjoint_left.mp hdisj hw₁ (heq ▸ hw₂)

lemma sliceAngle_scaleShift_eq (p : ℂ) {r : ℝ} (hr : 0 < r) (V : Set ℂ) (t : ℝ) :
    sliceAngle ((fun w : ℂ => (w - p) / (r : ℂ)) '' V) t = sliceAngleAt p V (t + Real.log r) := by
  unfold sliceAngleAt sliceAngle
  congr 2; ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine and_congr_right fun _ => ?_
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hE : E (t + Real.log r, θ) = (r : ℂ) * E (t, θ) := by
    unfold E
    rw [show ((t + Real.log r : ℝ) : ℂ) + (θ : ℂ) * Complex.I =
        ((Real.log r : ℝ) : ℂ) + ((t : ℂ) + (θ : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  constructor
  · rintro ⟨w, hw, hEq⟩
    exact ⟨w, hw, by rw [hE, ← hEq]; field_simp [hr_ne]⟩
  · rintro ⟨w, hw, hEq⟩
    exact ⟨w, hw, by rw [hEq, hE]; field_simp [hr_ne]⟩

lemma intervalIntegral_sliceAngleAt_integrable (p : ℂ) {V : Set ℂ} (hV : IsOpen V)
    {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => Real.pi / (sliceAngleAt p V u + 1 / l)) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => Real.pi * l) intervalIntegrable_const ?_ ?_
  · exact (measurable_const.div ((measurable_sliceAngleAt p hV).add measurable_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u => by
      dsimp only; have hsa := sliceAngleAt_nonneg p V u; rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le (by positivity))]
      have hden : 1 / l ≤ sliceAngleAt p V u + 1 / l := by linarith [sliceAngleAt_nonneg p V u]
      calc Real.pi / (sliceAngleAt p V u + 1 / l) ≤ Real.pi / (1 / l) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
        _ = Real.pi * l := by field_simp [hl.ne']

lemma annulus_outward_crossing_carleman_scaled {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {p : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hl : 10 ≤ Real.log (r₂ / r₁))
    {S' K : Set ℂ} (hS'_conn : IsConnected S')
    (hS'_in : (S' ∩ Metric.closedBall p r₁).Nonempty)
    (hS'_out : (S' ∩ (Metric.ball p r₂)ᶜ).Nonempty)
    (hK_closed : IsClosed K) (hS'_sub_K : S' ⊆ K)
    {z : ℂ} (hz : dist z p ≤ r₁) :
    let l := Real.log (r₂ / r₁)
    (P.prod P).real {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ r₂ ≤ dist (Y z f t) p ∧
        ∀ s ∈ Set.Icc (0 : ℝ) t, Y z f s ∉ K} ≤
      4096 * l * Real.exp (-∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
        Real.pi / (sliceAngleAt p ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) u + 1 / l)) := by
  intro l
  let T : ℂ → ℂ := fun w => (w - p) / (r₁ : ℂ)
  let Tinv : ℂ → ℂ := fun w => p + (r₁ : ℂ) * w
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hT_cont : Continuous T := (continuous_id.sub continuous_const).div_const _
  have hTinv_cont : Continuous Tinv := continuous_const.add (continuous_const.mul continuous_id)
  have hTTinv : ∀ w, T (Tinv w) = w := fun w => by dsimp [T, Tinv]; rw [add_sub_cancel_left]; field_simp [hr₁_ne]
  have hTinvT : ∀ w, Tinv (T w) = w := fun w => by dsimp [T, Tinv]; field_simp [hr₁_ne]; ring
  have hnorm_T : ∀ w, ‖T w‖ = dist w p / r₁ := fun w => by
    dsimp [T]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁, dist_eq_norm]
  have hexpl : Real.exp l = r₂ / r₁ := Real.exp_log (div_pos (hr₁.trans hr₁₂) hr₁)
  have hS0_conn : IsConnected (T '' S') := hS'_conn.image T hT_cont.continuousOn
  have hS0_in : (T '' S' ∩ Metric.closedBall (0 : ℂ) 1).Nonempty := by
    rcases hS'_in with ⟨w, hwS, hwB⟩
    refine ⟨T w, ⟨w, hwS, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_T]
    exact (div_le_one hr₁).mpr (Metric.mem_closedBall.mp hwB)
  have hS0_out : (T '' S' ∩ (Metric.ball (0 : ℂ) (Real.exp l))ᶜ).Nonempty := by
    rcases hS'_out with ⟨w, hwS, hwO⟩
    refine ⟨T w, ⟨w, hwS, rfl⟩, ?_⟩
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, hnorm_T, hexpl] at hwO ⊢
    exact div_le_div_of_nonneg_right hwO hr₁.le
  have hK0_closed : IsClosed (T '' K) := by
    have heq : T '' K = Tinv ⁻¹' K := by
      ext w; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, h⟩ => by rw [← h, hTinvT]; exact hu, fun h => ⟨Tinv w, h, hTTinv w⟩⟩
    rw [heq]; exact hK_closed.preimage hTinv_cont
  have hz0 : ‖T z‖ ≤ 1 := by rw [hnorm_T]; exact (div_le_one hr₁).mpr hz
  have hcarl := annulus_outward_crossing_carleman hB hl hS0_conn hS0_in hS0_out hK0_closed
    (Set.image_mono hS'_sub_K) hz0
  set c : ℝ≥0 := (r₁ ^ 2).toNNReal
  have hc_val : (c : ℝ) = r₁ ^ 2 := Real.coe_toNNReal _ (sq_nonneg r₁)
  have hc_ne : c ≠ 0 := by intro h0; have := congrArg NNReal.toReal h0; rw [hc_val] at this; nlinarith
  have hmp := measurePreserving_scaleMap2 (P := P) hB.toIsPreBrownianReal hc_ne
  let Ev := {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ r₂ ≤ dist (Y z f t) p ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, Y z f s ∉ K}
  have hpre_eq : scaleMap2 c ⁻¹' AnnulusAvoidOut (T '' K) l (T z) = Ev := by
    ext f
    simp only [Set.mem_preimage, AnnulusAvoidOut, Ev, Set.mem_ofPred_eq]
    have hYsc : ∀ u : ℝ, 0 ≤ u → Y (T z) (scaleMap2 c f) u = T (Y z f (r₁ ^ 2 * u)) := fun u hu => by
      dsimp only [Y, T]; rw [X_scaleMap2 c f hu, hc_val, Real.sqrt_sq hr₁.le]; field_simp [hr₁_ne]; ring
    constructor
    · rintro ⟨u, hu0, huR, huK⟩
      refine ⟨r₁ ^ 2 * u, by positivity, ?_, fun s hs hsK => ?_⟩
      · rw [hYsc u hu0, hnorm_T, hexpl] at huR
        exact (div_le_div_iff_of_pos_right hr₁).mp huR
      · have hs' : 0 ≤ s / r₁ ^ 2 := div_nonneg hs.1 (sq_nonneg r₁)
        have hle' : s / r₁ ^ 2 ≤ u := (div_le_iff₀ (sq_pos_of_pos hr₁)).mpr (by linarith [hs.2])
        have h1 := huK (s / r₁ ^ 2) ⟨hs', hle'⟩
        rw [hYsc _ hs', mul_div_cancel₀ s (sq_pos_of_pos hr₁).ne'] at h1
        exact h1 ⟨Y z f s, hsK, rfl⟩
    · rintro ⟨t, ht0, htR, htK⟩
      refine ⟨t / r₁ ^ 2, div_nonneg ht0 (sq_nonneg r₁), ?_, fun u hu => ?_⟩
      · rw [hYsc _ (div_nonneg ht0 (sq_nonneg r₁)), mul_div_cancel₀ t (sq_pos_of_pos hr₁).ne', hnorm_T, hexpl]
        exact div_le_div_of_nonneg_right htR hr₁.le
      · rintro ⟨w, hwK, hEq⟩
        rw [hYsc u hu.1] at hEq
        have hweq : w = Y z f (r₁ ^ 2 * u) := by
          have := congrArg Tinv hEq; rwa [hTinvT, hTinvT] at this
        have hle : r₁ ^ 2 * u ≤ t := by
          have := (le_div_iff₀ (sq_pos_of_pos hr₁)).mp hu.2; linarith
        exact htK (r₁ ^ 2 * u) ⟨mul_nonneg (sq_nonneg r₁) hu.1, hle⟩ (hweq ▸ hwK)
  have hmeas_eq : (P.prod P).real Ev = (P.prod P).real (AnnulusAvoidOut (T '' K) l (T z)) := by
    rw [← hpre_eq, Measure.real, Measure.real,
      hmp.measure_preimage_emb (scaleMap2_equiv hc_ne).measurableEmbedding]
  have hset_eq : {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ (T '' K) =
      T '' ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_image, hexpl]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnotK⟩
      refine ⟨Tinv w, ⟨⟨?_, ?_⟩, fun hK => hnotK ⟨Tinv w, hK, hTTinv w⟩⟩, hTTinv w⟩
      · have := hnorm_T (Tinv w); rw [hTTinv] at this; rw [this] at h1; exact (one_lt_div hr₁).mp h1
      · have := hnorm_T (Tinv w); rw [hTTinv] at this; rw [this] at h2; exact (div_lt_div_iff_of_pos_right hr₁).mp h2
    · rintro ⟨u, ⟨⟨h1, h2⟩, hnotK⟩, rfl⟩
      refine ⟨⟨by rw [hnorm_T]; exact (one_lt_div hr₁).mpr h1,
        by rw [hnorm_T]; exact div_lt_div_of_pos_right h2 hr₁⟩, ?_⟩
      rintro ⟨v, hvK, hEq⟩
      have hvu : v = u := by have := congrArg Tinv hEq; rwa [hTinvT, hTinvT] at this
      exact hnotK (hvu ▸ hvK)
  have hint_eq : (∫ t in (5 / 2 : ℝ)..(l - 5 / 2),
        Real.pi / (sliceAngle ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ (T '' K)) t + 1 / l)) =
      ∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
        Real.pi / (sliceAngleAt p ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) u + 1 / l) := by
    rw [hset_eq]
    have hcongr : ∀ t : ℝ, sliceAngle (T '' ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K)) t =
        sliceAngleAt p ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) (t + Real.log r₁) := fun t =>
      sliceAngle_scaleShift_eq p hr₁ _ t
    simp_rw [hcongr]
    rw [intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ => Real.pi / (sliceAngleAt p ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) u + 1 / l))]
    congr 1
    · ring
    · dsimp [l]; rw [Real.log_div (hr₁.trans hr₁₂).ne' hr₁.ne']; ring
  rw [hmeas_eq, ← hint_eq]
  exact hcarl

lemma annulus_inward_crossing_carleman_scaled {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {p : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hl : 10 ≤ Real.log (r₂ / r₁))
    {S' K : Set ℂ} (hS'_conn : IsConnected S')
    (hS'_in : (S' ∩ Metric.closedBall p r₁).Nonempty)
    (hS'_out : (S' ∩ (Metric.ball p r₂)ᶜ).Nonempty)
    (hK_closed : IsClosed K) (hS'_sub_K : S' ⊆ K)
    {z : ℂ} (hz : r₂ ≤ dist z p) :
    let l := Real.log (r₂ / r₁)
    (P.prod P).real {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ dist (Y z f t) p ≤ r₁ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) t, Y z f s ∉ K} ≤
      4096 * l * Real.exp (-∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
        Real.pi / (sliceAngleAt p ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) u + 1 / l)) := by
  intro l
  let T : ℂ → ℂ := fun w => (w - p) / (r₁ : ℂ)
  let Tinv : ℂ → ℂ := fun w => p + (r₁ : ℂ) * w
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hT_cont : Continuous T := (continuous_id.sub continuous_const).div_const _
  have hTinv_cont : Continuous Tinv := continuous_const.add (continuous_const.mul continuous_id)
  have hTTinv : ∀ w, T (Tinv w) = w := fun w => by dsimp [T, Tinv]; rw [add_sub_cancel_left]; field_simp [hr₁_ne]
  have hTinvT : ∀ w, Tinv (T w) = w := fun w => by dsimp [T, Tinv]; field_simp [hr₁_ne]; ring
  have hnorm_T : ∀ w, ‖T w‖ = dist w p / r₁ := fun w => by
    dsimp [T]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁, dist_eq_norm]
  have hexpl : Real.exp l = r₂ / r₁ := Real.exp_log (div_pos (hr₁.trans hr₁₂) hr₁)
  have hS0_conn : IsConnected (T '' S') := hS'_conn.image T hT_cont.continuousOn
  have hS0_in : (T '' S' ∩ Metric.closedBall (0 : ℂ) 1).Nonempty := by
    rcases hS'_in with ⟨w, hwS, hwB⟩
    refine ⟨T w, ⟨w, hwS, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_T]
    exact (div_le_one hr₁).mpr (Metric.mem_closedBall.mp hwB)
  have hS0_out : (T '' S' ∩ (Metric.ball (0 : ℂ) (Real.exp l))ᶜ).Nonempty := by
    rcases hS'_out with ⟨w, hwS, hwO⟩
    refine ⟨T w, ⟨w, hwS, rfl⟩, ?_⟩
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, hnorm_T, hexpl] at hwO ⊢
    exact div_le_div_of_nonneg_right hwO hr₁.le
  have hK0_closed : IsClosed (T '' K) := by
    have heq : T '' K = Tinv ⁻¹' K := by
      ext w; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, h⟩ => by rw [← h, hTinvT]; exact hu, fun h => ⟨Tinv w, h, hTTinv w⟩⟩
    rw [heq]; exact hK_closed.preimage hTinv_cont
  have hz0 : Real.exp l ≤ ‖T z‖ := by rw [hnorm_T, hexpl]; exact div_le_div_of_nonneg_right hz hr₁.le
  have hcarl := annulus_inward_crossing_carleman hB hl hS0_conn hS0_in hS0_out hK0_closed
    (Set.image_mono hS'_sub_K) hz0
  set c : ℝ≥0 := (r₁ ^ 2).toNNReal
  have hc_val : (c : ℝ) = r₁ ^ 2 := Real.coe_toNNReal _ (sq_nonneg r₁)
  have hc_ne : c ≠ 0 := by intro h0; have := congrArg NNReal.toReal h0; rw [hc_val] at this; nlinarith
  have hmp := measurePreserving_scaleMap2 (P := P) hB.toIsPreBrownianReal hc_ne
  let Ev := {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ dist (Y z f t) p ≤ r₁ ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, Y z f s ∉ K}
  have hpre_eq : scaleMap2 c ⁻¹' AnnulusAvoidIn (T '' K) l (T z) = Ev := by
    ext f
    simp only [Set.mem_preimage, AnnulusAvoidIn, Ev, Set.mem_ofPred_eq]
    have hYsc : ∀ u : ℝ, 0 ≤ u → Y (T z) (scaleMap2 c f) u = T (Y z f (r₁ ^ 2 * u)) := fun u hu => by
      dsimp only [Y, T]; rw [X_scaleMap2 c f hu, hc_val, Real.sqrt_sq hr₁.le]; field_simp [hr₁_ne]; ring
    constructor
    · rintro ⟨u, hu0, huR, huK⟩
      refine ⟨r₁ ^ 2 * u, by positivity, ?_, fun s hs hsK => ?_⟩
      · rw [hYsc u hu0, hnorm_T] at huR
        exact (div_le_one hr₁).mp huR
      · have hs' : 0 ≤ s / r₁ ^ 2 := div_nonneg hs.1 (sq_nonneg r₁)
        have hle' : s / r₁ ^ 2 ≤ u := (div_le_iff₀ (sq_pos_of_pos hr₁)).mpr (by linarith [hs.2])
        have h1 := huK (s / r₁ ^ 2) ⟨hs', hle'⟩
        rw [hYsc _ hs', mul_div_cancel₀ s (sq_pos_of_pos hr₁).ne'] at h1
        exact h1 ⟨Y z f s, hsK, rfl⟩
    · rintro ⟨t, ht0, htR, htK⟩
      refine ⟨t / r₁ ^ 2, div_nonneg ht0 (sq_nonneg r₁), ?_, fun u hu => ?_⟩
      · rw [hYsc _ (div_nonneg ht0 (sq_nonneg r₁)), mul_div_cancel₀ t (sq_pos_of_pos hr₁).ne', hnorm_T]
        exact (div_le_one hr₁).mpr htR
      · rintro ⟨w, hwK, hEq⟩
        rw [hYsc u hu.1] at hEq
        have hweq : w = Y z f (r₁ ^ 2 * u) := by
          have := congrArg Tinv hEq; rwa [hTinvT, hTinvT] at this
        have hle : r₁ ^ 2 * u ≤ t := by
          have := (le_div_iff₀ (sq_pos_of_pos hr₁)).mp hu.2; linarith
        exact htK (r₁ ^ 2 * u) ⟨mul_nonneg (sq_nonneg r₁) hu.1, hle⟩ (hweq ▸ hwK)
  have hmeas_eq : (P.prod P).real Ev = (P.prod P).real (AnnulusAvoidIn (T '' K) l (T z)) := by
    rw [← hpre_eq, Measure.real, Measure.real,
      hmp.measure_preimage_emb (scaleMap2_equiv hc_ne).measurableEmbedding]
  have hset_eq : {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ (T '' K) =
      T '' ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_image, hexpl]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnotK⟩
      refine ⟨Tinv w, ⟨⟨?_, ?_⟩, fun hK => hnotK ⟨Tinv w, hK, hTTinv w⟩⟩, hTTinv w⟩
      · have := hnorm_T (Tinv w); rw [hTTinv] at this; rw [this] at h1; exact (one_lt_div hr₁).mp h1
      · have := hnorm_T (Tinv w); rw [hTTinv] at this; rw [this] at h2; exact (div_lt_div_iff_of_pos_right hr₁).mp h2
    · rintro ⟨u, ⟨⟨h1, h2⟩, hnotK⟩, rfl⟩
      refine ⟨⟨by rw [hnorm_T]; exact (one_lt_div hr₁).mpr h1,
        by rw [hnorm_T]; exact div_lt_div_of_pos_right h2 hr₁⟩, ?_⟩
      rintro ⟨v, hvK, hEq⟩
      have hvu : v = u := by have := congrArg Tinv hEq; rwa [hTinvT, hTinvT] at this
      exact hnotK (hvu ▸ hvK)
  have hint_eq : (∫ t in (5 / 2 : ℝ)..(l - 5 / 2),
        Real.pi / (sliceAngle ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ (T '' K)) t + 1 / l)) =
      ∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
        Real.pi / (sliceAngleAt p ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) u + 1 / l) := by
    rw [hset_eq]
    have hcongr : ∀ t : ℝ, sliceAngle (T '' ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K)) t =
        sliceAngleAt p ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) (t + Real.log r₁) := fun t =>
      sliceAngle_scaleShift_eq p hr₁ _ t
    simp_rw [hcongr]
    rw [intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ => Real.pi / (sliceAngleAt p ({w : ℂ | r₁ < dist w p ∧ dist w p < r₂} \ K) u + 1 / l))]
    congr 1
    · ring
    · dsimp [l]; rw [Real.log_div (hr₁.trans hr₁₂).ne' hr₁.ne']; ring
  rw [hmeas_eq, ← hint_eq]
  exact hcarl

/-! ### 2. Unified conformal slice package (`MakarovSliceData`) for Case 1 and Case 2 -/

/-- Unified conformal parameterization of `connectedComponentIn Sᶜ x` from `uhp \ {z_p}` with
Makarov-good Stolz slice radius bounds around `p ∈ S`. -/
structure MakarovSliceData (S : Set ℂ) (x : ℂ) where
  U : Set ℂ
  hU_open : IsOpen U
  φ : ℂ → ℂ
  ψ : ℂ → ℂ
  hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)
  hψ : DifferentiableOn ℂ ψ U
  hbij : Set.BijOn φ (Metric.ball 0 1) U
  hleft : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w
  K : ℕ
  θ : ℝ
  hmak : MakarovGoodAt φ K θ
  z_p : ℂ
  Φ : ℂ → ℂ
  Φ_inv : ℂ → ℂ
  p : ℂ
  hp_S : p ∈ S
  hΦ_holo : DifferentiableOn ℂ Φ (uhp \ {z_p})
  hΦ_inv_cont : ContinuousOn Φ_inv (connectedComponentIn Sᶜ x)
  hΦ_bij : Set.BijOn Φ (uhp \ {z_p}) (connectedComponentIn Sᶜ x)
  hΦ_left : ∀ z ∈ uhp \ {z_p}, Φ_inv (Φ z) = z
  hΦ_right : ∀ w ∈ connectedComponentIn Sᶜ x, Φ (Φ_inv w) = w
  α : ℝ
  hα_pos : 0 < α
  K_loc : ℕ
  hK_loc : K ≤ K_loc
  hz_p_out : ∀ z ∈ uhp, ‖z‖ ≤ (2 : ℝ)⁻¹ ^ K_loc → z ≠ z_p
  hΦ_dist_lo : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (j : ℕ), K_loc ≤ j → ∀ z ∈ uhp,
    (2 : ℝ)⁻¹ ^ (j + 1) ≤ ‖z‖ → ‖z‖ ≤ (2 : ℝ)⁻¹ ^ j → Real.sin ε * ‖z‖ ≤ z.im →
    Real.exp (-20) * (ε / Real.pi) ^ 16 * (α * dyadScale φ θ j) ≤ ‖Φ z - p‖
  hΦ_dist_hi : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (j : ℕ), K_loc ≤ j → ∀ z ∈ uhp,
    (2 : ℝ)⁻¹ ^ (j + 1) ≤ ‖z‖ → ‖z‖ ≤ (2 : ℝ)⁻¹ ^ j → Real.sin ε * ‖z‖ ≤ z.im →
    ‖Φ z - p‖ ≤ Real.exp (80000 * Real.log ((j : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) *
      (Real.pi / ε) ^ 15 * (α * dyadScale φ θ j)
  hΦ_bdry : ∀ η > 0, ∃ r_bd < 1, ∀ z ∈ uhp \ {z_p}, r_bd < ‖cayley θ z‖ → Metric.infDist (Φ z) S < η

def dScale {S : Set ℂ} {x : ℂ} (d : MakarovSliceData S x) (j : ℕ) : ℝ :=
  d.α * dyadScale d.φ d.θ j

lemma dScale_pos {S : Set ℂ} {x : ℂ} (d : MakarovSliceData S x) (j : ℕ) : 0 < dScale d j :=
  mul_pos d.hα_pos (dyadScale_pos d.hφ d.hbij.injOn d.θ j)

lemma isOpen_image_Φ {S : Set ℂ} {x : ℂ} (hS : IsClosed S) (d : MakarovSliceData S x)
    {W : Set ℂ} (hW_open : IsOpen W) (hW_sub : W ⊆ uhp \ {d.z_p}) :
    IsOpen (d.Φ '' W) := by
  have hΩ_open : IsOpen (connectedComponentIn Sᶜ x) := hS.isOpen_compl.connectedComponentIn
  have heq : d.Φ '' W = connectedComponentIn Sᶜ x ∩ d.Φ_inv ⁻¹' W := by
    ext w; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨z, hzW, rfl⟩
      exact ⟨d.hΦ_bij.mapsTo (hW_sub hzW), by rw [d.hΦ_left z (hW_sub hzW)]; exact hzW⟩
    · rintro ⟨hwΩ, hwW⟩
      exact ⟨d.Φ_inv w, hwW, d.hΦ_right w hwΩ⟩
  rw [heq]
  exact isOpen_iff_mem_nhds.mpr fun w hw =>
    Filter.inter_mem (hΩ_open.mem_nhds hw.1)
      ((d.hΦ_inv_cont.continuousAt (hΩ_open.mem_nhds hw.1)).preimage_mem_nhds (hW_open.mem_nhds hw.2))

lemma dScale_ratio_log_bound {S : Set ℂ} {x : ℂ} (d : MakarovSliceData S x)
    {j_a j_b : ℕ} (hK : d.K ≤ j_b) (hab : j_a < j_b) :
    |Real.log (dScale d j_a / dScale d j_b) - ((j_b - j_a : ℕ) : ℝ) * Real.log 2| ≤
      200 * Real.sqrt (((j_b - j_a + 1 : ℕ) : ℝ) * Real.log ((j_b : ℝ) + 2)) := by
  have h1 := d.hmak j_b hK j_a hab
  have hda : 0 < ‖deriv d.φ ((dyadR j_a : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖ := by
    have hm : (dyadR j_a : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [← cayley_vertical_dyad d.θ j_a]
      refine cayley_mem_ball d.θ ?_
      change 0 < (Complex.I * (((2 : ℝ)⁻¹ ^ j_a : ℝ) : ℂ)).im
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; simp
    exact norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball d.hφ d.hbij.injOn hm)
  have hdb : 0 < ‖deriv d.φ ((dyadR j_b : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖ := by
    have hm : (dyadR j_b : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [← cayley_vertical_dyad d.θ j_b]
      refine cayley_mem_ball d.θ ?_
      change 0 < (Complex.I * (((2 : ℝ)⁻¹ ^ j_b : ℝ) : ℂ)).im
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; simp
    exact norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball d.hφ d.hbij.injOn hm)
  have hrat : dScale d j_a / dScale d j_b =
      (‖deriv d.φ ((dyadR j_b : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖ /
        ‖deriv d.φ ((dyadR j_a : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖)⁻¹ * (2 : ℝ) ^ (j_b - j_a) := by
    unfold dScale dyadScale
    have hpow : (2 : ℝ)⁻¹ ^ j_a / (2 : ℝ)⁻¹ ^ j_b = (2 : ℝ) ^ (j_b - j_a) := by
      rw [inv_pow, inv_pow]
      field_simp [(show (2 : ℝ) ^ j_a ≠ 0 by positivity), (show (2 : ℝ) ^ j_b ≠ 0 by positivity)]
      rw [← pow_add, Nat.add_sub_of_le hab.le]
    rw [inv_div]
    calc d.α * (‖deriv d.φ ((dyadR j_a : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖ * (2 : ℝ)⁻¹ ^ j_a) /
          (d.α * (‖deriv d.φ ((dyadR j_b : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖ * (2 : ℝ)⁻¹ ^ j_b))
        = (‖deriv d.φ ((dyadR j_a : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖ /
            ‖deriv d.φ ((dyadR j_b : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖) *
            ((2 : ℝ)⁻¹ ^ j_a / (2 : ℝ)⁻¹ ^ j_b) := by
          field_simp [d.hα_pos.ne', hda.ne', hdb.ne', (show (2 : ℝ)⁻¹ ^ j_b ≠ 0 by positivity)]
      _ = _ := by rw [hpow]
  rw [hrat, Real.log_mul (inv_ne_zero (div_pos hdb hda).ne') (by positivity), Real.log_inv, Real.log_pow]
  have heq : -Real.log (‖deriv d.φ ((dyadR j_b : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖ /
      ‖deriv d.φ ((dyadR j_a : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖) +
      ((j_b - j_a : ℕ) : ℝ) * Real.log 2 - ((j_b - j_a : ℕ) : ℝ) * Real.log 2 =
      -Real.log (‖deriv d.φ ((dyadR j_b : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖ /
        ‖deriv d.φ ((dyadR j_a : ℂ) * Complex.exp (Complex.I * (d.θ : ℂ)))‖) := by ring
  rw [heq, abs_neg]
  exact h1

lemma dScale_monotone_defect {S : Set ℂ} {x : ℂ} (d : MakarovSliceData S x)
    {j_a j_b : ℕ} (hK : d.K ≤ j_b) (hab : j_a ≤ j_b) :
    Real.log (dScale d j_b) ≤ Real.log (dScale d j_a) + 40000 * Real.log ((j_b : ℝ) + 2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have : 0 ≤ Real.log ((j_a : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j_a])
    linarith
  · have h1 := (abs_le.mp (dScale_ratio_log_bound d hK hlt)).1
    rw [Real.log_div (dScale_pos d j_a).ne' (dScale_pos d j_b).ne'] at h1
    set m : ℝ := ((j_b - j_a : ℕ) : ℝ)
    set L : ℝ := Real.log ((j_b : ℝ) + 2)
    have hL_pos : 0 < L := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j_b])
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h : (1 - (1 / 2 : ℝ)) ≤ -Real.log (1 / 2) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num); linarith
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
    have ham : 200 * Real.sqrt ((m + 1) * L) ≤ (1 / 2) * (m + 1) + 20000 * L := by
      have hsq := sq_nonneg (Real.sqrt ((m + 1) / 2) - 200 * Real.sqrt (L / 2))
      have hm1 : 0 ≤ m + 1 := by positivity
      have hprod : Real.sqrt ((m + 1) / 2) * Real.sqrt (L / 2) = Real.sqrt ((m + 1) * L) / 2 := by
        rw [← Real.sqrt_mul (by positivity), show (m + 1) / 2 * (L / 2) = (m + 1) * L / 4 by ring,
          Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
      rw [sub_sq, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at hsq
      nlinarith
    have hcast : (((j_b - j_a + 1 : ℕ) : ℝ)) = m + 1 := by push_cast [m]; ring
    rw [hcast] at h1
    have hm_ge1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 1 ≤ j_b - j_a)
    have hL_ge : (1 / 2 : ℝ) ≤ L := hlog2_ge.trans (Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) j_b]))
    nlinarith

lemma exists_K_good {S : Set ℂ} {x : ℂ} (d : MakarovSliceData S x) (hdiam : 0 < Metric.diam S) :
    ∃ K_good : ℕ, max d.K_loc 1000 ≤ K_good ∧
      ∀ j ≥ K_good,
        (1 / 2) * (j : ℝ) * Real.log 2 ≤ Real.log (1 / dScale d j) ∧
        Real.log (1 / dScale d j) ≤ 2 * (j : ℝ) * Real.log 2 ∧
        dScale d j < min (Metric.diam S / 4) (1 / 10) := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
  -- `Real.log (j + 2) ≤ 4 * (j + 2)^(1/4)`, so `200 * sqrt ((j+1) * log (j+2))` is `o(j)`!
  -- Elementary bound: `log (j + 2) ≤ 4 * sqrt (sqrt (j + 2))` via `log x ≤ x - 1` applied to `x = (j+2)^(1/4)`!
  have hlog_rt : ∀ j : ℕ, Real.log ((j : ℝ) + 2) ≤ 4 * Real.sqrt (Real.sqrt ((j : ℝ) + 2)) := fun j => by
    have hpos : 0 < (j : ℝ) + 2 := by positivity
    set y : ℝ := Real.sqrt (Real.sqrt ((j : ℝ) + 2))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos)
    have hy4 : y ^ 4 = (j : ℝ) + 2 := by
      dsimp [y]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
    have h1 : Real.log ((j : ℝ) + 2) = 4 * Real.log y := by rw [← hy4, Real.log_pow]; ring
    have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    linarith
  set M₀ : ℝ := |Real.log (dScale d 0)| + |Real.log (min (Metric.diam S / 4) (1 / 10))| + 100
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (M₀ * 100) ((10 : ℝ) ^ 14))
  set K_good : ℕ := max (max d.K_loc 1000) N₀
  refine ⟨K_good, le_max_left _ _, fun j hj => ?_⟩
  have hj_K : d.K ≤ j := d.hK_loc.trans ((le_max_left d.K_loc 1000).trans ((le_max_left _ N₀).trans hj))
  have hj_pos : 0 < j := by omega
  have hj_ge_N₀ : (N₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_max_right _ N₀).trans hj
  have hj_ge_1000 : (1000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_max_right d.K_loc 1000).trans ((le_max_left _ N₀).trans hj)
  have hrat := dScale_ratio_log_bound d hj_K hj_pos
  rw [Nat.sub_zero, Real.log_div (dScale_pos d 0).ne' (dScale_pos d j).ne'] at hrat
  have h1_d : Real.log (1 / dScale d j) = -Real.log (dScale d j) := by rw [one_div, Real.log_inv]
  -- Bound `200 * sqrt ((j + 1) * log (j + 2)) ≤ (1 / 8) * j * log 2` for `j ≥ 10^14`!
  have hj_big : (10 : ℝ) ^ 14 ≤ (j : ℝ) := (le_max_right _ _).trans (hN₀.le.trans hj_ge_N₀)
  have herr_small : 200 * Real.sqrt (((j + 1 : ℕ) : ℝ) * Real.log ((j : ℝ) + 2)) ≤ (1 / 8) * (j : ℝ) * Real.log 2 := by
    have hj2_le : (j : ℝ) + 2 ≤ 2 * (j : ℝ) := by linarith
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by push_cast; linarith
    have hrt4 : Real.sqrt (Real.sqrt ((j : ℝ) + 2)) ≤ (j : ℝ) / (10 : ℝ) ^ 10 := by
      have h1 : (j : ℝ) + 2 ≤ ((j : ℝ) / (10 : ℝ) ^ 10) ^ 4 := by
        rw [div_pow]
        rw [le_div_iff₀ (by positivity)]
        have h3 : (10 : ℝ) ^ 14 * (10 : ℝ) ^ 14 * (10 : ℝ) ^ 14 ≤ (j : ℝ) ^ 3 := by
          calc (10 : ℝ) ^ 14 * (10 : ℝ) ^ 14 * (10 : ℝ) ^ 14 = ((10 : ℝ) ^ 14) ^ 3 := by ring
            _ ≤ (j : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hj_big 3
        have h4 : 2 * (10 : ℝ) ^ 40 ≤ (j : ℝ) ^ 3 := by
          have : (2 : ℝ) * (10 : ℝ) ^ 40 ≤ (10 : ℝ) ^ 14 * (10 : ℝ) ^ 14 * (10 : ℝ) ^ 14 := by norm_num
          linarith
        have h5 : ((j : ℝ) + 2) * (10 : ℝ) ^ 40 ≤ (2 * (j : ℝ)) * (10 : ℝ) ^ 40 := by nlinarith
        nlinarith [show (j : ℝ) ^ 4 = (j : ℝ) * (j : ℝ) ^ 3 by ring,
          show ((10 : ℝ) ^ 10) ^ 4 = (10 : ℝ) ^ 40 by norm_num]
      have h2 : Real.sqrt ((j : ℝ) + 2) ≤ ((j : ℝ) / (10 : ℝ) ^ 10) ^ 2 := by
        calc Real.sqrt ((j : ℝ) + 2) ≤ Real.sqrt (((j : ℝ) / (10 : ℝ) ^ 10) ^ 4) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt ((((j : ℝ) / (10 : ℝ) ^ 10) ^ 2) ^ 2) := by ring_nf
          _ = ((j : ℝ) / (10 : ℝ) ^ 10) ^ 2 := Real.sqrt_sq (by positivity)
      calc Real.sqrt (Real.sqrt ((j : ℝ) + 2)) ≤ Real.sqrt (((j : ℝ) / (10 : ℝ) ^ 10) ^ 2) := Real.sqrt_le_sqrt h2
        _ = (j : ℝ) / (10 : ℝ) ^ 10 := Real.sqrt_sq (by positivity)
    have hlog_le : Real.log ((j : ℝ) + 2) ≤ 4 * ((j : ℝ) / (10 : ℝ) ^ 10) := (hlog_rt j).trans (by linarith)
    have hprod_le : ((j + 1 : ℕ) : ℝ) * Real.log ((j : ℝ) + 2) ≤ (8 / (10 : ℝ) ^ 10) * (j : ℝ) ^ 2 := by
      calc ((j + 1 : ℕ) : ℝ) * Real.log ((j : ℝ) + 2)
          ≤ (2 * (j : ℝ)) * (4 * ((j : ℝ) / (10 : ℝ) ^ 10)) :=
            mul_le_mul hj1_le hlog_le (Real.log_nonneg (by linarith)) (by positivity)
        _ = (8 / (10 : ℝ) ^ 10) * (j : ℝ) ^ 2 := by ring
    have hsq : Real.sqrt (((j + 1 : ℕ) : ℝ) * Real.log ((j : ℝ) + 2)) ≤ (j : ℝ) / 10000 := by
      calc Real.sqrt (((j + 1 : ℕ) : ℝ) * Real.log ((j : ℝ) + 2))
          ≤ Real.sqrt (((j : ℝ) / 10000) ^ 2) := by
            apply Real.sqrt_le_sqrt
            have : (8 / (10 : ℝ) ^ 10) ≤ (1 / 10000) ^ 2 := by norm_num
            calc ((j + 1 : ℕ) : ℝ) * Real.log ((j : ℝ) + 2) ≤ (8 / (10 : ℝ) ^ 10) * (j : ℝ) ^ 2 := hprod_le
              _ ≤ (1 / 10000) ^ 2 * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
              _ = ((j : ℝ) / 10000) ^ 2 := by ring
        _ = (j : ℝ) / 10000 := Real.sqrt_sq (by positivity)
    nlinarith
  have hM₀_le : M₀ ≤ (1 / 8) * (j : ℝ) * Real.log 2 := by
    have : M₀ * 100 ≤ (j : ℝ) := (le_max_left _ _).trans (hN₀.le.trans hj_ge_N₀)
    nlinarith
  have hlog0_bd : |Real.log (dScale d 0)| ≤ M₀ := by
    dsimp [M₀]; linarith [abs_nonneg (Real.log (min (Metric.diam S / 4) (1 / 10)))]
  have hmin_pos : 0 < min (Metric.diam S / 4) (1 / 10) := lt_min (by positivity) (by norm_num)
  have hlogmin_bd : |Real.log (min (Metric.diam S / 4) (1 / 10))| ≤ M₀ := by
    dsimp [M₀]; linarith [abs_nonneg (Real.log (dScale d 0))]
  have hlo : (1 / 2) * (j : ℝ) * Real.log 2 ≤ Real.log (1 / dScale d j) := by
    rw [h1_d]; linarith [(abs_le.mp hrat).1, (abs_le.mp hlog0_bd).1, (abs_le.mp hlog0_bd).2]
  have hhi : Real.log (1 / dScale d j) ≤ 2 * (j : ℝ) * Real.log 2 := by
    rw [h1_d]; linarith [(abs_le.mp hrat).2, (abs_le.mp hlog0_bd).1, (abs_le.mp hlog0_bd).2]
  refine ⟨hlo, hhi, ?_⟩
  have hlt_log : Real.log (dScale d j) < Real.log (min (Metric.diam S / 4) (1 / 10)) := by
    rw [h1_d] at hlo
    have h1 := (abs_le.mp hlogmin_bd).1
    have hj_pos_log : 0 < (j : ℝ) * Real.log 2 := by nlinarith
    linarith
  exact (Real.log_lt_log_iff (dScale_pos d j) hmin_pos).mp hlt_log

/-! ### 3. Link 1 (Stolz angular upper bound) & Link 2 (Complement angular lower bound) -/

/-- Boundary regularity at the inner arc `‖q‖ = 2^{-j_b}` of `stolzCone j_a j_b (2 * ε)` inside
`D = d.Φ '' stolzCone j_a (j_b + 1) ε`: exit prob into `O_in = d.Φ '' {‖z‖ < 2^{-j_b}}` tends to `1`. -/
private lemma stolz_inner_arc_tendsto_one {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS : IsClosed S) {x : ℂ} (d : MakarovSliceData S x)
    {j_a j_b : ℕ} (hKa : d.K_loc ≤ j_a) (hab : j_a < j_b) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    {q : ℂ} (hq_front : q ∈ frontier (stolzCone j_a j_b (2 * ε))) (hq_norm : ‖q‖ = (2 : ℝ)⁻¹ ^ j_b) :
    let D := d.Φ '' stolzCone j_a (j_b + 1) ε
    let O_in := d.Φ '' {z ∈ stolzCone j_a (j_b + 1) ε | ‖z‖ < (2 : ℝ)⁻¹ ^ j_b}
    ∀ δ : ℝ, 0 < δ → ∃ r > 0, ∀ z ∈ stolzCone j_a j_b (2 * ε), dist z q < r →
      1 - δ ≤ (P.prod P).real (ReachOpenInOpen D O_in (d.Φ z)) := by
  intro D O_in δ hδ
  have hε_pi : 2 * ε < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hq_cl := closure_stolzCone_subset j_a j_b (2 * ε) hq_front.1
  have hq_uhp : q ∈ uhp := closure_stolzCone_subset_uhp j_a j_b (by positivity) hε_pi hq_front.1
  have hq_in_D_pre : q ∈ stolzCone j_a (j_b + 1) ε := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hq_norm, pow_succ]
      have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j_b := by positivity
      linarith
    · rw [hq_norm]; exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
    · have hsin_lt : Real.sin ε < Real.sin (2 * ε) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hqn_pos : 0 < ‖q‖ := by rw [hq_norm]; positivity
      exact (mul_lt_mul_of_pos_right hsin_lt hqn_pos).trans_le hq_cl.2.2
  have hcone_sub_dom : stolzCone j_a (j_b + 1) ε ⊆ uhp \ {d.z_p} := fun z hz => by
    have hz_uhp : z ∈ uhp := by
      change 0 < z.im
      have hsn : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_gt_three])
      have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz.1.le
      exact (mul_pos hsn hzn).trans hz.2.2
    have hz_le : ‖z‖ ≤ (2 : ℝ)⁻¹ ^ d.K_loc :=
      hz.2.1.le.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hKa)
    exact ⟨hz_uhp, d.hz_p_out z hz_uhp hz_le⟩
  have hD_open : IsOpen D := isOpen_image_Φ hS d (isOpen_stolzCone _ _ _) hcone_sub_dom
  have hO_pre_open : IsOpen {z ∈ stolzCone j_a (j_b + 1) ε | ‖z‖ < (2 : ℝ)⁻¹ ^ j_b} :=
    (isOpen_stolzCone _ _ _).inter (isOpen_lt continuous_norm continuous_const)
  have hO_open : IsOpen O_in :=
    isOpen_image_Φ hS d hO_pre_open (fun _ hz => hcone_sub_dom hz.1)
  -- `d.Φ` is holomorphic & injective on open `stolzCone j_a (j_b + 1) ε`, so `a := deriv d.Φ q ≠ 0`!
  have hq_dom : q ∈ uhp \ {d.z_p} := hcone_sub_dom hq_in_D_pre
  have hΦ_diff_cone : DifferentiableOn ℂ d.Φ (stolzCone j_a (j_b + 1) ε) :=
    d.hΦ_holo.mono hcone_sub_dom
  have ha_ne : deriv d.Φ q ≠ 0 :=
    holo_deriv_ne_zero_of_injOn (isOpen_stolzCone _ _ _) hΦ_diff_cone
      (d.hΦ_bij.injOn.mono hcone_sub_dom) hq_in_D_pre
  have ha_pos : 0 < ‖deriv d.Φ q‖ := norm_pos_iff.mpr ha_ne
  -- Local linear approximation around `q`: `‖d.Φ u - d.Φ q - deriv d.Φ q * (u - q)‖ ≤ (‖deriv d.Φ q‖ / 8) * ‖u - q‖`
  have hhasd : HasDerivAt d.Φ (deriv d.Φ q) q :=
    (hΦ_diff_cone.differentiableAt ((isOpen_stolzCone _ _ _).mem_nhds hq_in_D_pre)).hasDerivAt
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp (isOpen_stolzCone j_a (j_b + 1) ε) q hq_in_D_pre
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := Metric.isOpen_iff.mp hD_open (d.Φ q) ⟨q, hq_in_D_pre, rfl⟩
  have hderiv_err : ∃ ρ₃ > 0, ∀ u ∈ Metric.ball q ρ₃,
      ‖d.Φ u - d.Φ q - deriv d.Φ q * (u - q)‖ ≤ (‖deriv d.Φ q‖ / 8) * ‖u - q‖ := by
    have hlo := (hasDerivAt_iff_isLittleO.mp hhasd).bound (show 0 < ‖deriv d.Φ q‖ / 8 by positivity)
    obtain ⟨ρ₃, hρ₃, hball₃⟩ := Metric.eventually_nhds_iff.mp hlo
    refine ⟨ρ₃, hρ₃, fun u hu => ?_⟩
    simpa [smul_eq_mul, mul_comm, norm_mul] using hball₃ (Metric.mem_ball.mp hu)
  rcases hderiv_err with ⟨ρ₃, hρ₃_pos, hρ₃_err⟩
  have hΦinv_hasd : HasDerivAt d.Φ_inv (deriv d.Φ q)⁻¹ (d.Φ q) := by
    have hcont_at : ContinuousAt d.Φ_inv (d.Φ q) :=
      d.hΦ_inv_cont.continuousAt ((hS.isOpen_compl.connectedComponentIn).mem_nhds (d.hΦ_bij.mapsTo hq_dom))
    have hleft_ev : ∀ᶠ y in 𝓝 (d.Φ q), d.Φ (d.Φ_inv y) = y := by
      filter_upwards [(hS.isOpen_compl.connectedComponentIn).mem_nhds (d.hΦ_bij.mapsTo hq_dom)] with y hy
      exact d.hΦ_right y hy
    have hq_eq : d.Φ_inv (d.Φ q) = q := d.hΦ_left q hq_dom
    exact HasDerivAt.of_local_left_inverse hcont_at (by rwa [hq_eq]) ha_ne hleft_ev
  obtain ⟨ρ₄, hρ₄_pos, hρ₄_err⟩ : ∃ ρ₄ > 0, ∀ y ∈ Metric.ball (d.Φ q) ρ₄,
      ‖d.Φ_inv y - q - (deriv d.Φ q)⁻¹ * (y - d.Φ q)‖ ≤ (1 / (8 * ‖deriv d.Φ q‖)) * ‖y - d.Φ q‖ := by
    have hlo := (hasDerivAt_iff_isLittleO.mp hΦinv_hasd).bound (show 0 < 1 / (8 * ‖deriv d.Φ q‖) by positivity)
    rw [d.hΦ_left q hq_dom] at hlo
    obtain ⟨ρ₄, hρ₄, hball₄⟩ := Metric.eventually_nhds_iff.mp hlo
    refine ⟨ρ₄, hρ₄, fun y hy => ?_⟩
    simpa [smul_eq_mul, mul_comm, norm_mul] using hball₄ (Metric.mem_ball.mp hy)
  obtain ⟨c₀, hc₀_pos, hc₀_lt1, hscale⟩ := exitProb_scale_decay hB
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (show 1 - c₀ < 1 by linarith)
  have hqn_pos : 0 < ‖q‖ := by rw [hq_norm]; positivity
  set ρ_lim : ℝ := min (min ρ₁ ρ₃) (‖q‖ / 4)
  have hρ_lim_pos : 0 < ρ_lim := lt_min (lt_min hρ₁_pos hρ₃_pos) (by positivity)
  set r_top : ℝ := min (min (ρ₂ / 8) (ρ₄ / 4)) (‖deriv d.Φ q‖ * ρ_lim / 4)
  have hr_top_pos : 0 < r_top := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  set r₀ : ℝ := r_top / ((8 : ℝ) ^ M + 1)
  have hr₀_pos : 0 < r₀ := div_pos hr_top_pos (by positivity)
  have h8Mr₀_lt : (8 : ℝ) ^ M * r₀ < r_top := by
    dsimp [r₀]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  let sk : ℕ → ℝ := fun k => 2 * ((8 : ℝ) ^ k * r₀) / ‖deriv d.Φ q‖
  let uk : ℕ → ℂ := fun k => q - ((sk k / ‖q‖ : ℝ) : ℂ) * q
  let w : ℕ → ℂ := fun k => d.Φ (uk k)
  have hsk_bd : ∀ k < M, 0 < sk k ∧ sk k < ρ_lim / 2 := fun k hk => by
    have hRk : (8 : ℝ) ^ k * r₀ < r_top :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk.le) hr₀_pos.le).trans_lt h8Mr₀_lt
    have h1 : (8 : ℝ) ^ k * r₀ < ‖deriv d.Φ q‖ * ρ_lim / 4 := hRk.trans_le (min_le_right _ _)
    refine ⟨by dsimp [sk]; positivity, ?_⟩
    dsimp [sk]; rw [div_lt_iff₀ ha_pos]; linarith
  have huk_dist : ∀ k < M, ‖uk k - q‖ = sk k := fun k hk => by
    have h1 : uk k - q = -(((sk k / ‖q‖ : ℝ) : ℂ) * q) := by dsimp [uk]; ring
    rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (hsk_bd k hk).1 hqn_pos), div_mul_cancel₀ _ hqn_pos.ne']
  have huk_norm : ∀ k < M, ‖uk k‖ = ‖q‖ - sk k := fun k hk => by
    have hsk_lt_q : sk k < ‖q‖ := by
      have : ρ_lim ≤ ‖q‖ / 4 := min_le_right _ _; linarith [(hsk_bd k hk).2]
    have h1 : uk k = (((1 - sk k / ‖q‖ : ℝ) : ℂ)) * q := by dsimp [uk]; push_cast; ring
    have hpos : 0 < 1 - sk k / ‖q‖ := by rw [sub_pos, div_lt_one hqn_pos]; exact hsk_lt_q
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, sub_mul, one_mul,
      div_mul_cancel₀ _ hqn_pos.ne']
  have hw_dist : ∀ k < M, dist (w k) (d.Φ q) ≤ 3 * ((8 : ℝ) ^ k * r₀) := fun k hk => by
    rw [dist_eq_norm]
    have huk_b3 : uk k ∈ Metric.ball q ρ₃ := by
      rw [Metric.mem_ball, dist_eq_norm, huk_dist k hk]
      have : ρ_lim ≤ ρ₃ := (min_le_left _ _).trans (min_le_right _ _); linarith [(hsk_bd k hk).2]
    have herr := hρ₃_err (uk k) huk_b3
    have htri : ‖d.Φ (uk k) - d.Φ q‖ ≤ ‖deriv d.Φ q * (uk k - q)‖ + ‖d.Φ (uk k) - d.Φ q - deriv d.Φ q * (uk k - q)‖ := by
      calc ‖d.Φ (uk k) - d.Φ q‖ = ‖deriv d.Φ q * (uk k - q) + (d.Φ (uk k) - d.Φ q - deriv d.Φ q * (uk k - q))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_mul, huk_dist k hk] at htri
    rw [huk_dist k hk] at herr
    have hmul : ‖deriv d.Φ q‖ * sk k = 2 * ((8 : ℝ) ^ k * r₀) := by dsimp [sk]; field_simp [ha_pos.ne']
    dsimp only [w]
    have hpos8 : (0 : ℝ) < (8 : ℝ) ^ k * r₀ := by positivity
    have herr2 : ‖d.Φ (uk k) - d.Φ q - deriv d.Φ q * (uk k - q)‖ ≤ (8 : ℝ) ^ k * r₀ / 4 := by
      have : ‖deriv d.Φ q‖ / 8 * sk k = (8 : ℝ) ^ k * r₀ / 4 := by linarith only [hmul]
      linarith only [herr, this]
    linarith only [htri, herr2, hmul, hpos8]
  have hw_ball_O : ∀ k < M, Metric.ball (w k) ((8 : ℝ) ^ k * r₀ / 4) ⊆ O_in := by
    intro k hk y hy
    have hRk : (8 : ℝ) ^ k * r₀ < r_top :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk.le) hr₀_pos.le).trans_lt h8Mr₀_lt
    have hy_dq : dist y (d.Φ q) < 4 * ((8 : ℝ) ^ k * r₀) := by
      calc dist y (d.Φ q) ≤ dist y (w k) + dist (w k) (d.Φ q) := dist_triangle _ _ _
        _ < (8 : ℝ) ^ k * r₀ / 4 + 3 * ((8 : ℝ) ^ k * r₀) := add_lt_add_of_lt_of_le (Metric.mem_ball.mp hy) (hw_dist k hk)
        _ < 4 * ((8 : ℝ) ^ k * r₀) := by linarith [show (0 : ℝ) < (8 : ℝ) ^ k * r₀ by positivity]
    have hy_b2 : y ∈ Metric.ball (d.Φ q) ρ₂ := by
      rw [Metric.mem_ball]
      have : r_top ≤ ρ₂ / 8 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have hy_b4 : y ∈ Metric.ball (d.Φ q) ρ₄ := by
      rw [Metric.mem_ball]
      have : r_top ≤ ρ₄ / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hy_D : y ∈ D := hρ₂_sub hy_b2
    have hy_Ω : y ∈ connectedComponentIn Sᶜ x := by
      rcases hy_D with ⟨z, hz, rfl⟩; exact d.hΦ_bij.mapsTo (hcone_sub_dom hz)
    set u : ℂ := d.Φ_inv y
    have hΦu : d.Φ u = y := d.hΦ_right y hy_Ω
    have huk_b3 : uk k ∈ Metric.ball q ρ₃ := by
      rw [Metric.mem_ball, dist_eq_norm, huk_dist k hk]
      have : ρ_lim ≤ ρ₃ := (min_le_left _ _).trans (min_le_right _ _); linarith [(hsk_bd k hk).2]
    have herr3 := hρ₃_err (uk k) huk_b3
    rw [huk_dist k hk] at herr3
    have herr4 := hρ₄_err y hy_b4
    have hmul : ‖deriv d.Φ q‖ * sk k = 2 * ((8 : ℝ) ^ k * r₀) := by dsimp [sk]; field_simp [ha_pos.ne']
    have hdiff_lin : ‖(deriv d.Φ q)⁻¹ * (y - d.Φ q) - (uk k - q)‖ < sk k / 4 := by
      have hfac : (deriv d.Φ q)⁻¹ * (y - d.Φ q) - (uk k - q) =
          (deriv d.Φ q)⁻¹ * ((y - w k) + (w k - d.Φ q - deriv d.Φ q * (uk k - q))) := by
        field_simp [ha_ne]; ring
      rw [hfac, norm_mul, norm_inv]
      have htri : ‖(y - w k) + (w k - d.Φ q - deriv d.Φ q * (uk k - q))‖ < (8 : ℝ) ^ k * r₀ / 2 := by
        have hyw : ‖y - w k‖ < (8 : ℝ) ^ k * r₀ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        calc ‖(y - w k) + (w k - d.Φ q - deriv d.Φ q * (uk k - q))‖
            ≤ ‖y - w k‖ + ‖w k - d.Φ q - deriv d.Φ q * (uk k - q)‖ := norm_add_le _ _
          _ < (8 : ℝ) ^ k * r₀ / 4 + (‖deriv d.Φ q‖ / 8) * sk k := add_lt_add_of_lt_of_le hyw herr3
          _ = (8 : ℝ) ^ k * r₀ / 2 := by linarith
      calc ‖deriv d.Φ q‖⁻¹ * ‖(y - w k) + (w k - d.Φ q - deriv d.Φ q * (uk k - q))‖
          < ‖deriv d.Φ q‖⁻¹ * ((8 : ℝ) ^ k * r₀ / 2) := mul_lt_mul_of_pos_left htri (inv_pos.mpr ha_pos)
        _ = sk k / 4 := by dsimp [sk]; field_simp [ha_pos.ne']; ring
    have hu_uk : ‖u - uk k‖ < sk k / 2 := by
      have hsplit : u - uk k = (u - q - (deriv d.Φ q)⁻¹ * (y - d.Φ q)) + ((deriv d.Φ q)⁻¹ * (y - d.Φ q) - (uk k - q)) := by ring
      have h4le : ‖u - q - (deriv d.Φ q)⁻¹ * (y - d.Φ q)‖ ≤ sk k / 4 := by
        have hy_norm : ‖y - d.Φ q‖ < 4 * ((8 : ℝ) ^ k * r₀) := by rwa [← dist_eq_norm]
        calc ‖u - q - (deriv d.Φ q)⁻¹ * (y - d.Φ q)‖
            ≤ 1 / (8 * ‖deriv d.Φ q‖) * ‖y - d.Φ q‖ := herr4
          _ ≤ 1 / (8 * ‖deriv d.Φ q‖) * (4 * ((8 : ℝ) ^ k * r₀)) :=
              mul_le_mul_of_nonneg_left hy_norm.le (by positivity)
          _ = sk k / 4 := by dsimp [sk]; field_simp [ha_pos.ne']; ring
      calc ‖u - uk k‖ ≤ ‖u - q - (deriv d.Φ q)⁻¹ * (y - d.Φ q)‖ + ‖(deriv d.Φ q)⁻¹ * (y - d.Φ q) - (uk k - q)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ < sk k / 4 + sk k / 4 := add_lt_add_of_le_of_lt h4le hdiff_lin
        _ = sk k / 2 := by ring
    have hu_cone : u ∈ stolzCone j_a (j_b + 1) ε := by
      apply hρ₁_sub; rw [Metric.mem_ball, dist_eq_norm]
      have : ρ_lim ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
      calc ‖u - q‖ ≤ ‖u - uk k‖ + ‖uk k - q‖ := by
            have hsp : u - q = (u - uk k) + (uk k - q) := by ring
            rw [hsp]; exact norm_add_le _ _
        _ < sk k / 2 + sk k := add_lt_add_of_lt_of_le hu_uk (huk_dist k hk).le
        _ < ρ₁ := by linarith [(hsk_bd k hk).2]
    have hu_norm_lt : ‖u‖ < (2 : ℝ)⁻¹ ^ j_b := by
      rw [← hq_norm]
      calc ‖u‖ ≤ ‖uk k‖ + ‖u - uk k‖ := by
            simpa only [add_sub_cancel] using norm_add_le (uk k) (u - uk k)
        _ < (‖q‖ - sk k) + sk k / 2 := by rw [huk_norm k hk]; linarith
        _ < ‖q‖ := by linarith [(hsk_bd k hk).1]
    exact ⟨u, ⟨hu_cone, hu_norm_lt⟩, hΦu⟩
  -- Apply `exitProb_scale_decay` to `Ev y := (ReachOpenInOpen D O_in y)ᶜ`
  let Ev : ℂ → Set Ω := fun y => (ReachOpenInOpen D O_in y)ᶜ
  have hball_M_sub_D : Metric.ball (d.Φ q) ((8 : ℝ) ^ M * r₀) ⊆ D :=
    (Metric.ball_subset_ball (by
      have : r_top ≤ ρ₂ / 8 := (min_le_left _ _).trans (min_le_left _ _); linarith)).trans hρ₂_sub
  have hdec := hscale M (d.Φ q) r₀ hr₀_pos w hw_dist Ev
    ((Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter
      (measurableSet_reachOpenInOpen hD_open hO_open).compl)
    (fun k hk y _ f hhit hstay hfEv => by
      apply hfEv
      have h7_le : 7 * ((8 : ℝ) ^ k * r₀) ≤ (8 : ℝ) ^ M * r₀ := by
        have h1 : (8 : ℝ) ^ (k + 1) ≤ (8 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)
        rw [pow_succ] at h1
        have h2 : 7 * (8 : ℝ) ^ k ≤ (8 : ℝ) ^ M := by linarith only [h1, pow_nonneg (show (0 : ℝ) ≤ 8 by norm_num) k]
        calc 7 * ((8 : ℝ) ^ k * r₀) = (7 * (8 : ℝ) ^ k) * r₀ := by ring
          _ ≤ (8 : ℝ) ^ M * r₀ := mul_le_mul_of_nonneg_right h2 hr₀_pos.le
      refine ⟨((8 : ℝ) ^ k * r₀) ^ 2, sq_nonneg _, hw_ball_O k hk (by simpa [Y, Metric.mem_ball, dist_eq_norm] using hhit),
        fun s hs => hball_M_sub_D (Metric.mem_ball.mpr ((hstay s hs).trans_le h7_le))⟩)
    (fun y _ t₀ f hstay hfEv hsh => by
      apply hfEv
      rcases hsh with ⟨t, ht0, htO, htD⟩
      refine ⟨(t₀ : ℝ) + t, add_nonneg t₀.coe_nonneg ht0, ?_, fun s hs => ?_⟩
      · have hshY := Y_shiftMap2 (z := y) t₀ f ht0
        dsimp only [Y] at hshY ⊢; rwa [← hshY]
      · by_cases hst : s ≤ (t₀ : ℝ)
        · exact hball_M_sub_D (Metric.mem_ball.mpr (hstay s ⟨hs.1, hst⟩))
        · push Not at hst
          have hshY := Y_shiftMap2 (z := y) t₀ f (sub_nonneg.mpr hst.le)
          have h1 := htD (s - (t₀ : ℝ)) ⟨sub_nonneg.mpr hst.le, by linarith [hs.2]⟩
          dsimp only [Y] at hshY h1 ⊢
          rwa [hshY, add_sub_cancel] at h1)
  -- Pick `r > 0` by continuity of `d.Φ` at `q` so `dist z q < r → d.Φ z ∈ ball (d.Φ q) r₀`
  obtain ⟨r, hr_pos, hr_maps⟩ := Metric.continuousAt_iff.mp hhasd.continuousAt r₀ hr₀_pos
  refine ⟨r, hr_pos, fun z _ hzq => ?_⟩
  have hcompl_le : (P.prod P).real (Ev (d.Φ z)) ≤ (1 - c₀) ^ M := hdec (d.Φ z) (Metric.mem_ball.mpr (hr_maps hzq))
  have hm_z : MeasurableSet (ReachOpenInOpen D O_in (d.Φ z)) :=
    (measurableSet_reachOpenInOpen hD_open hO_open).preimage (measurable_const.prodMk measurable_id)
  have hadd : (P.prod P).real (ReachOpenInOpen D O_in (d.Φ z)) + (P.prod P).real (Ev (d.Φ z)) = 1 := by
    have h1 := measure_union (μ := P.prod P) (s₁ := ReachOpenInOpen D O_in (d.Φ z)) (s₂ := Ev (d.Φ z))
      disjoint_compl_right hm_z.compl
    rw [Set.union_compl_self, measure_univ] at h1
    have h2 := congrArg ENNReal.toReal h1.symm
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
    exact h2
  linarith

/-- **Link 1 (Stolz Angular Integral Upper Bound):**
Comparing `stolz_lower_harm_le` with `annulus_inward_crossing_carleman_scaled` on `D = d.Φ '' stolzCone j_a (j_b + 1) ε`
gives an upper bound on `∫ π / (sliceAngleAt d.p D u + 1 / l_ab) du`. -/
theorem stolz_angular_integral_upper {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) {x : ℂ} (d : MakarovSliceData S x)
    {j_a j_b : ℕ} (hKa : d.K_loc ≤ j_a) (hab : j_a + 1 < j_b) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hy_far : ∃ y_far ∈ S, ‖d.Φ (Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ)) - d.p‖ ≤ dist y_far d.p) :
    let D := d.Φ '' stolzCone j_a (j_b + 1) ε
    let z₀ := d.Φ (Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ))
    let r_in := 2 * (Real.exp (80000 * Real.log ((j_b : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) *
      (Real.pi / ε) ^ 15 * dScale d j_b)
    let r_out := ‖z₀ - d.p‖
    r_in < r_out → 10 ≤ Real.log (r_out / r_in) →
      ∫ u in (Real.log r_in + 5 / 2)..(Real.log r_out - 5 / 2),
        Real.pi / (sliceAngleAt d.p D u + 1 / Real.log (r_out / r_in)) ≤
        (Real.pi / (Real.pi - 4 * ε)) * ((j_b - j_a : ℕ) : ℝ) * Real.log 2 +
          Real.log (4096 * Real.log (r_out / r_in)) := by
  intro D z₀ r_in r_out hr_lt hl_ab
  set l_ab : ℝ := Real.log (r_out / r_in)
  have hcone_sub_dom : stolzCone j_a (j_b + 1) ε ⊆ uhp \ {d.z_p} := fun z hz => by
    have hz_uhp : z ∈ uhp := by
      change 0 < z.im
      have hsn : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_gt_three])
      have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz.1.le
      exact (mul_pos hsn hzn).trans hz.2.2
    exact ⟨hz_uhp, d.hz_p_out z hz_uhp (hz.2.1.le.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hKa))⟩
  have hD_open : IsOpen D := isOpen_image_Φ hS_comp.isClosed d (isOpen_stolzCone _ _ _) hcone_sub_dom
  let O_in : Set ℂ := d.Φ '' {z ∈ stolzCone j_a (j_b + 1) ε | ‖z‖ < (2 : ℝ)⁻¹ ^ j_b}
  have hO_pre_open : IsOpen {z ∈ stolzCone j_a (j_b + 1) ε | ‖z‖ < (2 : ℝ)⁻¹ ^ j_b} :=
    (isOpen_stolzCone _ _ _).inter (isOpen_lt continuous_norm continuous_const)
  have hO_open : IsOpen O_in := isOpen_image_Φ hS_comp.isClosed d hO_pre_open fun _ hz => hcone_sub_dom hz.1
  let h : ℂ → ℝ := fun z => (P.prod P).real (ReachOpenInOpen D O_in (d.Φ z))
  -- 1. Lower bound `exp (-β_{2ε} * (j_b - j_a) * log 2) ≤ h (I * 2^{-(j_a + 1)})` via `stolz_lower_harm_le`!
  have hSsub_sub_dom : stolzCone j_a j_b (2 * ε) ⊆ uhp \ {d.z_p} := fun z hz => by
    have hsin_le : Real.sin ε ≤ Real.sin (2 * ε) :=
      (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) (by linarith)).le
    have hzn : 0 ≤ ‖z‖ := norm_nonneg z
    have h1 : (2 : ℝ)⁻¹ ^ (j_b + 1) < ‖z‖ := lt_of_lt_of_le (by
      rw [pow_succ]; have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j_b := by positivity
      linarith) hz.1.le
    exact hcone_sub_dom ⟨h1, hz.2.1, (mul_le_mul_of_nonneg_right hsin_le hzn).trans_lt hz.2.2⟩
  have hD_sub_disj : d.Φ '' stolzCone j_a j_b (2 * ε) ⊆ D \ O_in := by
    rintro _ ⟨z, hz, rfl⟩
    have hsin_le : Real.sin ε ≤ Real.sin (2 * ε) :=
      (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) (by linarith)).le
    have hzD : z ∈ stolzCone j_a (j_b + 1) ε :=
      ⟨lt_of_lt_of_le (by
        rw [pow_succ]; have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j_b := by positivity
        linarith) hz.1.le,
       hz.2.1, (mul_le_mul_of_nonneg_right hsin_le (norm_nonneg z)).trans_lt hz.2.2⟩
    refine ⟨⟨z, hzD, rfl⟩, ?_⟩
    rintro ⟨u, ⟨huD, hu_lt⟩, hEq⟩
    have huz : u = z := d.hΦ_bij.injOn (hcone_sub_dom huD) (hcone_sub_dom hzD) hEq
    linarith [huz ▸ hu_lt, hz.1]
  have hSsub_img_open : IsOpen (d.Φ '' stolzCone j_a j_b (2 * ε)) :=
    isOpen_image_Φ hS_comp.isClosed d (isOpen_stolzCone _ _ _) hSsub_sub_dom
  have hu_harm : IsHarmonicOn (fun w => (P.prod P).real (ReachOpenInOpen D O_in w))
      (d.Φ '' stolzCone j_a j_b (2 * ε)) :=
    isHarmonicOn_of_exitProb hB hSsub_img_open (ReachOpenInOpen D O_in)
      ((hSsub_img_open.measurableSet.preimage measurable_fst).inter (measurableSet_reachOpenInOpen hD_open hO_open))
      (fun _ _ _ _ hball t₀ f hstay => reachOpenInOpen_local (hball.trans hD_sub_disj) t₀ f hstay)
  have hh_harm : IsHarmonicOn h (stolzCone j_a j_b (2 * ε)) :=
    isHarmonicOn_comp_holo hu_harm (isOpen_stolzCone _ _ _) (d.hΦ_holo.mono hSsub_sub_dom)
      (fun z hz => ⟨z, hz, rfl⟩)
  have haxis_mem : Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ) ∈ stolzCone j_a j_b (2 * ε) := by
    have hnorm : ‖Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ)‖ = (2 : ℝ)⁻¹ ^ (j_a + 1) := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have him : (Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ)).im = (2 : ℝ)⁻¹ ^ (j_a + 1) := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hnorm]; exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
    · rw [hnorm]; exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self j_a)
    · rw [hnorm, him]
      have hsin_lt1 : Real.sin (2 * ε) < 1 := by
        have h1 := Real.sin_lt (show 0 < 2 * ε by positivity); linarith
      exact (mul_lt_mul_of_pos_right hsin_lt1 (by positivity)).trans_eq (one_mul _)
  have hlow_1 : Real.exp (-(Real.pi / (Real.pi - 4 * ε)) * ((j_b - j_a : ℕ) : ℝ) * Real.log 2) ≤
      (P.prod P).real (ReachOpenInOpen D O_in z₀) := by
    have h1 := stolzLowerHarm_at_axis hab (show 0 < 2 * ε by positivity) (by linarith)
    have h2 := stolz_lower_harm_le (by omega) (show 0 < 2 * ε by positivity) (by linarith)
      hh_harm (fun _ _ => measureReal_nonneg)
      (fun q hq hqn δ hδ => stolz_inner_arc_tendsto_one hB hS_comp.isClosed d hKa (by omega) hε0 hε8 hq hqn δ hδ)
      _ haxis_mem
    have heq : Real.pi - 2 * (2 * ε) = Real.pi - 4 * ε := by ring
    rw [heq] at h1
    exact h1.trans h2
  -- 2. Upper bound via `annulus_inward_crossing_carleman_scaled` on `K := Dᶜ`!
  have hO_sub_rin : O_in ⊆ Metric.closedBall d.p r_in := by
    rintro _ ⟨z, ⟨hzC, hz_lt⟩, rfl⟩
    have hz_uhp : z ∈ uhp := (hcone_sub_dom hzC).1
    have hbd := d.hΦ_dist_hi ε hε0 (by linarith) j_b (by omega) z hz_uhp hzC.1.le hz_lt.le hzC.2.2.le
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hpos : 0 < Real.exp (80000 * Real.log ((j_b : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) *
        (Real.pi / ε) ^ 15 * dScale d j_b := mul_pos (mul_pos (Real.exp_pos _) (pow_pos (div_pos Real.pi_pos hε0) 15)) (dScale_pos d j_b)
    dsimp [r_in, dScale] at hpos ⊢; linarith
  have hsub_ev : ReachOpenInOpen D O_in z₀ ⊆
      {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ dist (Y z₀ f t) d.p ≤ r_in ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, Y z₀ f s ∉ Dᶜ} := by
    rintro f ⟨t, ht0, htO, htD⟩
    exact ⟨t, ht0, Metric.mem_closedBall.mp (hO_sub_rin htO), fun s hs hnotD => hnotD (htD s hs)⟩
  have hr_in_pos : 0 < r_in := mul_pos two_pos (mul_pos (mul_pos (Real.exp_pos _) (pow_pos (div_pos Real.pi_pos hε0) 15)) (dScale_pos d j_b))
  have hS_sub_Dc : S ⊆ Dᶜ := by
    rintro w hwS ⟨z, hzC, rfl⟩
    exact connectedComponentIn_subset Sᶜ x (d.hΦ_bij.mapsTo (hcone_sub_dom hzC)) hwS
  have hS_in : (S ∩ Metric.closedBall d.p r_in).Nonempty := ⟨d.p, d.hp_S, Metric.mem_closedBall_self hr_in_pos.le⟩
  have hS_out : (S ∩ (Metric.ball d.p r_out)ᶜ).Nonempty := by
    rcases hy_far with ⟨y_far, hyS, hy_ge⟩
    exact ⟨y_far, hyS, by simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt]; exact hy_ge⟩
  have hup_1 := (measureReal_mono hsub_ev).trans
    (annulus_inward_crossing_carleman_scaled hB hr_in_pos hr_lt hl_ab hS_conn hS_in hS_out
      hD_open.isClosed_compl hS_sub_Dc (by rw [dist_eq_norm]))
  -- Simplify `{r_in < dist · p < r_out} \ Dᶜ ⊆ D` so `sliceAngleAt` increases and integral decreases!
  have hsub_D : {w : ℂ | r_in < dist w d.p ∧ dist w d.p < r_out} \ Dᶜ ⊆ D := by
    intro w hw; simpa using hw.2
  have hint_mono : (∫ u in (Real.log r_in + 5 / 2)..(Real.log r_out - 5 / 2),
        Real.pi / (sliceAngleAt d.p D u + 1 / l_ab)) ≤
      ∫ u in (Real.log r_in + 5 / 2)..(Real.log r_out - 5 / 2),
        Real.pi / (sliceAngleAt d.p ({w : ℂ | r_in < dist w d.p ∧ dist w d.p < r_out} \ Dᶜ) u + 1 / l_ab) := by
    have hab_le : Real.log r_in + 5 / 2 ≤ Real.log r_out - 5 / 2 := by
      have : Real.log r_out - Real.log r_in = l_ab := (Real.log_div (hr_in_pos.trans hr_lt).ne' hr_in_pos.ne').symm
      linarith
    have hV_open : IsOpen ({w : ℂ | r_in < dist w d.p ∧ dist w d.p < r_out} \ Dᶜ) :=
      ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).sdiff hD_open.isClosed_compl
    exact intervalIntegral.integral_mono_on hab_le
      (intervalIntegral_sliceAngleAt_integrable d.p hD_open (by linarith) _ _)
      (intervalIntegral_sliceAngleAt_integrable d.p hV_open (by linarith) _ _)
      (fun u _ => div_le_div_of_nonneg_left Real.pi_pos.le (add_pos_of_nonneg_of_pos (sliceAngleAt_nonneg d.p _ u) (by positivity))
        (by exact add_le_add (sliceAngleAt_mono d.p hsub_D u) le_rfl))
  -- Combine `hlow_1 ≤ hup_1` and take `log`!
  have hcomb : Real.exp (-(Real.pi / (Real.pi - 4 * ε)) * ((j_b - j_a : ℕ) : ℝ) * Real.log 2) ≤
      4096 * l_ab * Real.exp (-∫ u in (Real.log r_in + 5 / 2)..(Real.log r_out - 5 / 2),
        Real.pi / (sliceAngleAt d.p D u + 1 / l_ab)) :=
    hlow_1.trans (hup_1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint_mono)) (by linarith)))
  have hlog_le := Real.log_le_log (Real.exp_pos _) hcomb
  rw [Real.log_exp, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  linarith

/-! ### 4. Stage 2 UHP harmonic bounds via Beurling scale decay -/

/-- Uniform boundary vanishing of `ReachOpenInOpen Ωx G (d.Φ z)` as `‖cayley d.θ z‖ → 1`
when `G` stays at positive distance from `S`. -/
private lemma stage2_vanish_of_disjoint_S {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    {x : ℂ} (d : MakarovSliceData S x)
    {G : Set ℂ} (hG_open : IsOpen G) {d_S : ℝ} (hd_S : 0 < d_S)
    (hG_far : ∀ w ∈ G, d_S ≤ Metric.infDist w S) :
    ∀ δ : ℝ, 0 < δ → ∃ r_bd : ℝ, r_bd < 1 ∧
      ∀ z ∈ uhp \ {d.z_p}, r_bd < ‖cayley d.θ z‖ →
        (P.prod P).real (ReachOpenInOpen (connectedComponentIn Sᶜ x) G (d.Φ z)) ≤ δ := by
  intro δ hδ
  have hΩ_open : IsOpen (connectedComponentIn Sᶜ x) := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  have hΩ_sub : connectedComponentIn Sᶜ x ⊆ Sᶜ := connectedComponentIn_subset Sᶜ x
  have hS_ne : S.Nonempty := hS_conn.nonempty
  obtain ⟨y₁, hy₁S, y₂, hy₂S, hy₁₂⟩ := Set.not_subsingleton_iff.mp hS_ns
  have hdiam_pos : 0 < dist y₁ y₂ := dist_pos.mpr hy₁₂
  obtain ⟨p₀, hp₀_pos, hp₀_lt1, hdecay⟩ := beurling_continuum_scale_decay hB
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (show 1 - p₀ < 1 by linarith)
  set R_cap : ℝ := min (d_S / 2) (dist y₁ y₂ / 30)
  have hR_cap_pos : 0 < R_cap := lt_min (half_pos hd_S) (by positivity)
  set r₀ : ℝ := R_cap / (64 : ℝ) ^ M
  have hr₀_pos : 0 < r₀ := div_pos hR_cap_pos (by positivity)
  have h64r : (64 : ℝ) ^ M * r₀ = R_cap := by dsimp [r₀]; field_simp [(show (64 : ℝ) ^ M ≠ 0 by positivity)]
  obtain ⟨r_bd, hr_bd_lt1, hr_bd⟩ := d.hΦ_bdry r₀ hr₀_pos
  refine ⟨r_bd, hr_bd_lt1, fun z hz hnorm => ?_⟩
  have hinf_lt : Metric.infDist (d.Φ z) S < r₀ := hr_bd z hz hnorm
  obtain ⟨q, hqS, hdist_q⟩ := (Metric.infDist_lt_iff hS_ne).mp hinf_lt
  have hy_far_ex : ∃ y_far ∈ S, dist y₁ y₂ / 2 ≤ dist y_far q := by
    rcases le_or_gt (dist y₁ y₂ / 2) (dist y₁ q) with h1 | h1
    · exact ⟨y₁, hy₁S, h1⟩
    · refine ⟨y₂, hy₂S, ?_⟩
      have := dist_triangle y₁ q y₂; rw [dist_comm q y₂] at this; linarith
  rcases hy_far_ex with ⟨y_far, hy_farS, hfar⟩
  have h15 : 15 * ((64 : ℝ) ^ M * r₀) ≤ dist y_far q := by
    rw [h64r]; have : R_cap ≤ dist y₁ y₂ / 30 := min_le_right _ _; linarith
  have hball_disj_G : Disjoint (Metric.ball q ((64 : ℝ) ^ M * r₀)) G := by
    rw [Set.disjoint_left]; intro w hwB hwG
    have h1 : d_S ≤ Metric.infDist w S := hG_far w hwG
    have h2 : Metric.infDist w S ≤ dist w q := Metric.infDist_le_dist_of_mem hqS
    have h3 : dist w q < R_cap := by rw [← h64r]; exact Metric.mem_ball.mp hwB
    have h4 : R_cap ≤ d_S / 2 := min_le_left _ _
    linarith
  have hbd := hdecay M S hS_conn q y_far r₀ hr₀_pos hqS hy_farS h15
    (ReachOpenInOpen (connectedComponentIn Sᶜ x) G)
    ((Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter (measurableSet_reachOpenInOpen hΩ_open hG_open))
    (fun w _ f ⟨t, ht0, htS, hstay⟩ hfEv => by
      rcases hfEv with ⟨u, hu0, huG, huΩ⟩
      have hu_lt : u < t := by
        by_contra hge; push Not at hge
        exact hΩ_sub (huΩ t ⟨ht0, hge⟩) htS
      exact Set.disjoint_left.mp hball_disj_G (Metric.mem_ball.mpr (hstay u ⟨hu0, hu_lt.le⟩)) huG)
    (fun w _ t₀ f hstay hfEv => by
      rcases hfEv with ⟨u, hu0, huG, huΩ⟩
      have hu_gt : (t₀ : ℝ) < u := by
        by_contra hle; push Not at hle
        exact Set.disjoint_left.mp hball_disj_G (Metric.mem_ball.mpr (hstay u ⟨hu0, hle⟩)) huG
      refine ⟨u - (t₀ : ℝ), sub_nonneg.mpr hu_gt.le, ?_, fun s hs => ?_⟩
      · have hsh := Y_shiftMap2 (z := w) t₀ f (sub_nonneg.mpr hu_gt.le)
        dsimp only [Y] at hsh ⊢; rwa [hsh, add_sub_cancel]
      · have hsh := Y_shiftMap2 (z := w) t₀ f hs.1
        dsimp only [Y] at hsh ⊢; rw [hsh]; exact huΩ _ ⟨by linarith [t₀.coe_nonneg, hs.1], by linarith [hs.2]⟩)
    (d.Φ z) (Metric.mem_ball.mpr hdist_q)
  exact hbd.trans hM.le

/-- **Stage 2 Outward UHP Bound:** if open `G ⊆ Ωx` stays outside `ball 0 r_out` in UHP and at
positive distance from `S`, then for `z ∈ uhp \ {d.z_p}` with `‖z‖ ≤ r_out / 2`,
`μ.real (ReachOpenInOpen Ωx G (d.Φ z)) ≤ 2 * ‖z‖ / r_out`. -/
lemma stage2_outward_prob_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    {x : ℂ} (d : MakarovSliceData S x)
    {G : Set ℂ} (hG_open : IsOpen G) (_hG_sub : G ⊆ connectedComponentIn Sᶜ x)
    {d_S : ℝ} (hd_S : 0 < d_S) (hG_far : ∀ w ∈ G, d_S ≤ Metric.infDist w S)
    {r_out : ℝ} (hr_out : 0 < r_out) (hG_out : ∀ w ∈ G, r_out ≤ ‖d.Φ_inv w‖)
    {z : ℂ} (hz_dom : z ∈ uhp \ {d.z_p}) (hz_le : ‖z‖ ≤ r_out / 2) :
    (P.prod P).real (ReachOpenInOpen (connectedComponentIn Sᶜ x) G (d.Φ z)) ≤ 2 * ‖z‖ / r_out := by
  have hΩ_open : IsOpen (connectedComponentIn Sᶜ x) := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  let W_pre : Set ℂ := (uhp ∩ Metric.ball (0 : ℂ) r_out) \ {d.z_p}
  have hW_open : IsOpen W_pre := (isOpen_uhp.inter Metric.isOpen_ball).sdiff isClosed_singleton
  have hW_sub_dom : W_pre ⊆ uhp \ {d.z_p} := fun _ h => ⟨h.1.1, h.2⟩
  have hW_img_open : IsOpen (d.Φ '' W_pre) := isOpen_image_Φ hS_comp.isClosed d hW_open hW_sub_dom
  have hW_disj_G : d.Φ '' W_pre ⊆ connectedComponentIn Sᶜ x \ G := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨d.hΦ_bij.mapsTo (hW_sub_dom hu), fun hG => ?_⟩
    have h1 := hG_out _ hG
    rw [d.hΦ_left u (hW_sub_dom hu)] at h1
    have h2 : ‖u‖ < r_out := by simpa [Metric.mem_ball, dist_zero_right] using hu.1.2
    linarith
  have hu_harm : IsHarmonicOn (fun w => (P.prod P).real (ReachOpenInOpen (connectedComponentIn Sᶜ x) G w))
      (d.Φ '' W_pre) :=
    isHarmonicOn_of_exitProb hB hW_img_open (ReachOpenInOpen (connectedComponentIn Sᶜ x) G)
      ((hW_img_open.measurableSet.preimage measurable_fst).inter (measurableSet_reachOpenInOpen hΩ_open hG_open))
      (fun _ _ _ _ hball t₀ f hstay => reachOpenInOpen_local (hball.trans hW_disj_G) t₀ f hstay)
  have hh_harm : IsHarmonicOn (fun u => (P.prod P).real (ReachOpenInOpen (connectedComponentIn Sᶜ x) G (d.Φ u))) W_pre :=
    isHarmonicOn_comp_holo hu_harm hW_open (d.hΦ_holo.mono hW_sub_dom) fun u hu => ⟨u, hu, rfl⟩
  have hvan : ∀ δ : ℝ, 0 < δ → ∃ r_bd : ℝ, r_bd < 1 ∧
      ∀ u ∈ W_pre, r_bd < ‖cayley d.θ u‖ →
        (P.prod P).real (ReachOpenInOpen (connectedComponentIn Sᶜ x) G (d.Φ u)) ≤ δ := fun δ hδ => by
    obtain ⟨r_bd, hr1, hr2⟩ := stage2_vanish_of_disjoint_S hB hS_comp hS_conn hS_ns d hG_open hd_S hG_far δ hδ
    exact ⟨r_bd, hr1, fun u hu => hr2 u (hW_sub_dom hu)⟩
  have hz_W : z ∈ W_pre := ⟨⟨hz_dom.1, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩, hz_dom.2⟩
  have h1 := stage2_uhp_outward_bound d.θ hr_out d.z_p hh_harm (fun _ _ => probReal_le_one) hvan z hz_W
  exact h1.trans (uhpBarrierOut_le hr_out hz_dom.1 hz_le)

/-- **Stage 2 Inward UHP Bound:** if open `G ⊆ Ωx` lies inside `closedBall 0 r_in` in UHP and at
positive distance from `S`, then for `z ∈ uhp \ {d.z_p}` with `2 * r_in ≤ ‖z‖`,
`μ.real (ReachOpenInOpen Ωx G (d.Φ z)) ≤ 2 * r_in / ‖z‖`. -/
lemma stage2_inward_prob_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    {x : ℂ} (d : MakarovSliceData S x)
    {G : Set ℂ} (hG_open : IsOpen G) (_hG_sub : G ⊆ connectedComponentIn Sᶜ x)
    {d_S : ℝ} (hd_S : 0 < d_S) (hG_far : ∀ w ∈ G, d_S ≤ Metric.infDist w S)
    {r_in : ℝ} (hr_in : 0 < r_in) (hG_in : ∀ w ∈ G, ‖d.Φ_inv w‖ ≤ r_in)
    {z : ℂ} (hz_dom : z ∈ uhp \ {d.z_p}) (hz_ge : 2 * r_in ≤ ‖z‖) :
    (P.prod P).real (ReachOpenInOpen (connectedComponentIn Sᶜ x) G (d.Φ z)) ≤ 2 * r_in / ‖z‖ := by
  have hΩ_open : IsOpen (connectedComponentIn Sᶜ x) := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  let W_pre : Set ℂ := (uhp \ Metric.closedBall (0 : ℂ) r_in) \ {d.z_p}
  have hW_open : IsOpen W_pre := (isOpen_uhp.sdiff Metric.isClosed_closedBall).sdiff isClosed_singleton
  have hW_sub_dom : W_pre ⊆ uhp \ {d.z_p} := fun _ h => ⟨h.1.1, h.2⟩
  have hW_img_open : IsOpen (d.Φ '' W_pre) := isOpen_image_Φ hS_comp.isClosed d hW_open hW_sub_dom
  have hW_disj_G : d.Φ '' W_pre ⊆ connectedComponentIn Sᶜ x \ G := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨d.hΦ_bij.mapsTo (hW_sub_dom hu), fun hG => ?_⟩
    have h1 := hG_in _ hG
    rw [d.hΦ_left u (hW_sub_dom hu)] at h1
    have h2 : r_in < ‖u‖ := by
      have := hu.1.2; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at this; exact this
    linarith
  have hu_harm : IsHarmonicOn (fun w => (P.prod P).real (ReachOpenInOpen (connectedComponentIn Sᶜ x) G w))
      (d.Φ '' W_pre) :=
    isHarmonicOn_of_exitProb hB hW_img_open (ReachOpenInOpen (connectedComponentIn Sᶜ x) G)
      ((hW_img_open.measurableSet.preimage measurable_fst).inter (measurableSet_reachOpenInOpen hΩ_open hG_open))
      (fun _ _ _ _ hball t₀ f hstay => reachOpenInOpen_local (hball.trans hW_disj_G) t₀ f hstay)
  have hh_harm : IsHarmonicOn (fun u => (P.prod P).real (ReachOpenInOpen (connectedComponentIn Sᶜ x) G (d.Φ u))) W_pre :=
    isHarmonicOn_comp_holo hu_harm hW_open (d.hΦ_holo.mono hW_sub_dom) fun u hu => ⟨u, hu, rfl⟩
  have hvan : ∀ δ : ℝ, 0 < δ → ∃ r_bd : ℝ, r_bd < 1 ∧
      ∀ u ∈ W_pre, r_bd < ‖cayley d.θ u‖ →
        (P.prod P).real (ReachOpenInOpen (connectedComponentIn Sᶜ x) G (d.Φ u)) ≤ δ := fun δ hδ => by
    obtain ⟨r_bd, hr1, hr2⟩ := stage2_vanish_of_disjoint_S hB hS_comp hS_conn hS_ns d hG_open hd_S hG_far δ hδ
    exact ⟨r_bd, hr1, fun u hu => hr2 u (hW_sub_dom hu)⟩
  have hz_W : z ∈ W_pre := ⟨⟨hz_dom.1, by simp only [Metric.mem_closedBall, dist_zero_right, not_le]; linarith⟩, hz_dom.2⟩
  have h1 := stage2_uhp_inward_bound d.θ hr_in d.z_p hh_harm (fun _ _ => probReal_le_one) hvan z hz_W
  exact h1.trans (uhpBarrierIn_le hr_in hz_dom.1 hz_ge)

/-! ### 5. Link 2 (Complement Carleman Budget) & Full 3-Stage Stopping-Time Decomposition -/

/-- Joint measurability of the 2-step open hitting event avoiding a closed obstacle `K`. -/
lemma measurableSet_twoStepReach {K G O : Set ℂ} (hK : IsClosed K) (hG : IsOpen G) (hO : IsOpen O) :
    MeasurableSet {p : ℂ × Ω | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧
      Y p.1 p.2 t₁ ∈ G ∧ Y p.1 p.2 t₂ ∈ O ∧ ∀ s ∈ Set.Icc (0 : ℝ) t₂, Y p.1 p.2 s ∉ K} := by
  have heq : {p : ℂ × Ω | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧
        Y p.1 p.2 t₁ ∈ G ∧ Y p.1 p.2 t₂ ∈ O ∧ ∀ s ∈ Set.Icc (0 : ℝ) t₂, Y p.1 p.2 s ∉ K} =
      ⋃ q₁ : ℚ, ⋃ (_ : 0 ≤ (q₁ : ℝ)), ⋃ q₂ : ℚ, ⋃ (_ : (q₁ : ℝ) ≤ (q₂ : ℝ)),
        {p : ℂ × Ω | Y p.1 p.2 (q₁ : ℝ) ∈ G} ∩
        {p : ℂ × Ω | Y p.1 p.2 (q₂ : ℝ) ∈ O} ∩
        {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (q₂ : ℝ), Y p.1 p.2 s ∉ K} := by
    ext ⟨z, f⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨t₁, t₂, ht₁0, ht₁₂, ht₁G, ht₂O, hnotK⟩
      have hcont := continuous_Y z f
      have hopG : IsOpen ((Y z f) ⁻¹' G) := hG.preimage hcont
      have hopO : IsOpen ((Y z f) ⁻¹' O) := hO.preimage hcont
      have hopK : IsOpen ((Y z f) ⁻¹' Kᶜ) := hK.isOpen_compl.preimage hcont
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hopG t₁ ht₁G
      obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hopO t₂ ht₂O
      obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.isOpen_iff.mp hopK t₂ (hnotK t₂ ⟨ht₁0.trans ht₁₂, le_rfl⟩)
      set δ : ℝ := min (min δ₁ δ₂) δ₃
      have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (lt_add_of_pos_right t₁ (half_pos hδ_pos))
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show max (q₁ : ℝ) t₂ < t₂ + δ from by
        have : (q₁ : ℝ) < t₂ + δ := by linarith
        exact max_lt this (lt_add_of_pos_right t₂ hδ_pos))
      refine ⟨q₁, ht₁0.trans hq₁a.le, q₂, (le_max_left _ _).trans hq₂a.le, ⟨?_, ?_⟩, fun s hs => ?_⟩
      · apply hb₁; rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq₁a)]
        have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _); linarith
      · apply hb₂; rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ((le_max_right _ _).trans_lt hq₂a))]
        have : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _); linarith
      · by_cases hst : s ≤ t₂
        · exact hnotK s ⟨hs.1, hst⟩
        · push Not at hst
          apply hb₃; rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]
          have : δ ≤ δ₃ := min_le_right _ _; linarith [hs.2, hq₂b]
    · rintro ⟨q₁, hq₁0, q₂, hq₁₂, ⟨h1, h2⟩, h3⟩
      exact ⟨q₁, q₂, hq₁0, hq₁₂, h1, h2, h3⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q₁ => MeasurableSet.iUnion fun hq₁0 =>
    MeasurableSet.iUnion fun q₂ => MeasurableSet.iUnion fun hq₁₂ => ?_
  have hq₂0 : 0 ≤ (q₂ : ℝ) := hq₁0.trans hq₁₂
  refine ((hG.measurableSet.preimage (measurable_Y_eval (q₁ : ℝ))).inter
    (hO.measurableSet.preimage (measurable_Y_eval (q₂ : ℝ)))).inter ?_
  by_cases hemp : K = ∅
  · simp [hemp]
  · have hne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have heqK : {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (q₂ : ℝ), Y p.1 p.2 s ∉ K} =
        ⋃ m : ℕ, ⋂ r : ℚ, ⋂ (_ : 0 ≤ (r : ℝ)), ⋂ (_ : (r : ℝ) ≤ (q₂ : ℝ)),
          {p : ℂ × Ω | 1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y p.1 p.2 (r : ℝ)) K} := by
      ext ⟨z, f⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hns
        have hcont : Continuous (fun s : ℝ => Metric.infDist (Y z f s) K) :=
          (Metric.continuous_infDist_pt K).comp (continuous_Y z f)
        obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hq₂0⟩ hcont.continuousOn
        have hpos : 0 < Metric.infDist (Y z f s₀) K := (hK.notMem_iff_infDist_pos hne).mp (hns s₀ hs₀)
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / Metric.infDist (Y z f s₀) K)
        refine ⟨m, fun r hr0 hrq => ?_⟩
        have h1 : 1 / ((m : ℝ) + 1) < Metric.infDist (Y z f s₀) K := by
          rw [div_lt_iff₀ (by positivity)]; have h2 := (div_lt_iff₀ hpos).mp hm; nlinarith
        exact h1.le.trans (hmin ⟨hr0, hrq⟩)
      · rintro ⟨m, hm⟩ s hs hsK
        rcases eq_or_lt_of_le hq₂0 with hq0 | hq_pos
        · have hs0 : s = 0 := le_antisymm (hq0 ▸ hs.2) hs.1
          subst hs0
          have h1 := hm 0 (by simp) (by simp [← hq0])
          simp only [Rat.cast_zero, Metric.infDist_zero_of_mem hsK] at h1
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        · have hcont : Continuous (fun t : ℝ => Metric.infDist (Y z f t) K) :=
            (Metric.continuous_infDist_pt K).comp (continuous_Y z f)
          have hle := AvoidanceRotationalTube.le_on_Icc_of_rat hcont.neg hq_pos
            (fun r hr0 hrq => neg_le_neg (hm r hr0 hrq)) s hs
          dsimp only [Pi.neg_apply] at hle
          rw [Metric.infDist_zero_of_mem hsK, neg_zero] at hle
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
    rw [heqK]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const
        ((Metric.continuous_infDist_pt K).measurable.comp (measurable_Y_eval (r : ℝ)))



lemma exp_one_gt_269 : (2.69 : ℝ) < Real.exp 1 := by
  have h1 : (65 / 64 : ℝ) ≤ Real.exp (1 / 64) := by linarith [Real.add_one_le_exp (1 / 64 : ℝ)]
  have h2 : (65 / 64 : ℝ) ^ 64 ≤ Real.exp 1 := by
    rw [show (1 : ℝ) = ((64 : ℕ) : ℝ) * (1 / 64) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h1 64
  exact lt_of_lt_of_le (by norm_num) h2

lemma exp_one_lt_277 : Real.exp 1 < 2.77 := by
  have h1 : (31 / 32 : ℝ) ≤ Real.exp (-(1 / 32)) := by linarith [Real.add_one_le_exp (-(1 / 32 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2a : (31 / 32 : ℝ) * Real.exp (1 / 32) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 32)).le
    rwa [inv_mul_cancel₀ (Real.exp_pos (1 / 32)).ne'] at this
  have h2 : Real.exp (1 / 32) ≤ 32 / 31 := by linarith
  have h3 : Real.exp 1 ≤ (32 / 31 : ℝ) ^ 32 := by
    rw [show (1 : ℝ) = ((32 : ℕ) : ℝ) * (1 / 32) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 32
  exact lt_of_le_of_lt h3 (by norm_num)

lemma log_le_nat_of_lt_two_pow {x : ℝ} (hx : 0 < x) {k : ℕ} (hlt : x < (2 : ℝ) ^ k) :
    Real.log x ≤ (k : ℝ) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_269]
  have h1 : x < Real.exp (k : ℝ) := by
    rw [show (k : ℝ) = (k : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact hlt.trans_le (pow_le_pow_left₀ (by norm_num) he k)
  exact (Real.log_lt_log hx h1).le.trans (by rw [Real.log_exp])


end

end Conjectures.BrownianBuriedPoints.LandingSliceBudget
