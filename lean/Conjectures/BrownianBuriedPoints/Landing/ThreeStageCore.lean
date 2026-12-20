import Conjectures.BrownianBuriedPoints.Landing.SliceBudget
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingThreeStage

open Complex Set Topology Filter Metric MeasureTheory ProbabilityTheory
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open Conjectures.BrownianBuriedPoints.LandingAux
open Conjectures.BrownianBuriedPoints.LandingMakarovMGF
open Conjectures.BrownianBuriedPoints.LandingHarmonicLaw
open Conjectures.BrownianBuriedPoints.LandingStolzCone
open Conjectures.BrownianBuriedPoints.LandingCarlemanAnnulus
open Conjectures.BrownianBuriedPoints.LandingSliceBudget
open scoped ENNReal NNReal Real

noncomputable section

/-- **Universal constant `C₀ = 10 ^ 16` for the local `p`-centered `AEvent` bounds.** -/
def C_threeStage : ℝ := (10 : ℝ) ^ 16

abbrev tsL (s R : ℝ) : ℝ := Real.log (R / s)
abbrev tsLs (s : ℝ) : ℝ := Real.log (2 + Real.log (1 / s))
abbrev tsE (s : ℝ) : ℝ := 200000 * tsLs s + 10 * (10 : ℝ) ^ 13
abbrev tsEps (j_top j_bot : ℕ) : ℝ := min (1 / 8) (1 / (8 * ((j_bot - j_top : ℕ) : ℝ) + 8))
abbrev tsK (S : Set ℂ) {x : ℂ} (d : MakarovSliceData S x) (j_top j_bot : ℕ) : Set ℂ :=
  S ∪ closure (d.Φ '' stolzCone j_top j_bot (tsEps j_top j_bot))

lemma ts_log16_le : Real.log 16 ≤ 4 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
  push_cast; linarith [Real.log_le_sub_one_of_pos zero_lt_two]

lemma ts_am_gm {m L : ℝ} (hm : 0 ≤ m) (hL : 0 ≤ L) :
    200 * Real.sqrt ((m + 1) * L) ≤ (1 / 4) * (m + 1) + 40000 * L := by
  have hsq := sq_nonneg (Real.sqrt ((m + 1) / 4) - 200 * Real.sqrt L)
  have hprod : Real.sqrt ((m + 1) / 4) * Real.sqrt L = Real.sqrt ((m + 1) * L) / 2 := by
    rw [← Real.sqrt_mul (by linarith), show (m + 1) / 4 * L = (m + 1) * L / 4 by ring,
      Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
  rw [sub_sq, Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt hL] at hsq
  have hmul2 : 2 * Real.sqrt ((m + 1) / 4) * (200 * Real.sqrt L) = 200 * Real.sqrt ((m + 1) * L) := by
    calc 2 * Real.sqrt ((m + 1) / 4) * (200 * Real.sqrt L)
        = 400 * (Real.sqrt ((m + 1) / 4) * Real.sqrt L) := by ring
      _ = 400 * (Real.sqrt ((m + 1) * L) / 2) := by rw [hprod]
      _ = 200 * Real.sqrt ((m + 1) * L) := by ring
  linarith only [hsq, hmul2]

lemma ts_sub_reach {S G K : Set ℂ} {x z₁ : ℂ} (hS_K : S ⊆ K)
    (hG_sub : G ⊆ connectedComponentIn Sᶜ x) :
    {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y z₁ f t ∈ G ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y z₁ f u ∉ K} ⊆
      ReachOpenInOpen (connectedComponentIn Sᶜ x) G z₁ := by
  rintro f ⟨t, ht0, htG, hnotK⟩
  refine ⟨t, ht0, htG, fun u hu => ?_⟩
  have hconn : IsConnected (Y z₁ f '' Set.Icc (0 : ℝ) t) :=
    (isConnected_Icc ht0).image _ (continuous_Y z₁ f).continuousOn
  have hsubSc : Y z₁ f '' Set.Icc (0 : ℝ) t ⊆ Sᶜ := by
    rintro _ ⟨v, hv, rfl⟩ hvS; exact hnotK v hv (hS_K hvS)
  have hcc_eq : connectedComponentIn Sᶜ (Y z₁ f t) = connectedComponentIn Sᶜ x :=
    (connectedComponentIn_eq (hG_sub htG)).symm
  rw [← hcc_eq]
  exact hconn.2.subset_connectedComponentIn ⟨t, ⟨ht0, le_rfl⟩, rfl⟩ hsubSc ⟨u, hu, rfl⟩

lemma ts_pow_ratio {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) :
    2 * (2 : ℝ)⁻¹ ^ (b - 1) / (2 : ℝ)⁻¹ ^ (a + 2) = 16 * (2 : ℝ)⁻¹ ^ (b - a) := by
  have hpow1 : (2 : ℝ)⁻¹ ^ (b - 1) = 2 * (2 : ℝ)⁻¹ ^ b := by
    have hsub : b = (b - 1) + 1 := by omega
    conv_rhs => rw [hsub, pow_succ]
    ring
  have hpow2 : (2 : ℝ)⁻¹ ^ (a + 2) = (1 / 4) * (2 : ℝ)⁻¹ ^ a := by rw [pow_succ, pow_succ]; ring
  have hpow3 : (2 : ℝ)⁻¹ ^ b / (2 : ℝ)⁻¹ ^ a = (2 : ℝ)⁻¹ ^ (b - a) := by
    conv_lhs => rw [← Nat.add_sub_of_le hab, pow_add]
    field_simp [(show (2 : ℝ)⁻¹ ^ a ≠ 0 by positivity)]
  rw [hpow1, hpow2]
  calc 2 * (2 * (2 : ℝ)⁻¹ ^ b) / (1 / 4 * (2 : ℝ)⁻¹ ^ a)
      = 16 * ((2 : ℝ)⁻¹ ^ b / (2 : ℝ)⁻¹ ^ a) := by ring
    _ = 16 * (2 : ℝ)⁻¹ ^ (b - a) := by rw [hpow3]

/-- Packaged parameters & Step 1–2 estimates in the hard regime `C₀ ^ 2 * L_s < l`. -/
structure ThreeStageCtx (S : Set ℂ) (x : ℂ) (d : MakarovSliceData S x) (s R : ℝ) where
  hs : 0 < s
  hsR : s < R
  hR_le_diam : R ≤ Metric.diam S / 4
  hl : 10 ≤ tsL s R
  y_far : ℂ
  hy_farS : y_far ∈ S
  hy_far_dist : Metric.diam S / 2 ≤ dist y_far d.p
  K_good : ℕ
  hK_loc_le_good : d.K_loc ≤ K_good
  hK_le_good : d.K ≤ K_good
  hK_good : ∀ j ≥ K_good,
    (1 / 2) * (j : ℝ) * Real.log 2 ≤ Real.log (1 / dScale d j) ∧
    Real.log (1 / dScale d j) ≤ 2 * (j : ℝ) * Real.log 2 ∧
    dScale d j < min (Metric.diam S / 4) (1 / 10)
  hlog1s_gt : 1000 < Real.log (1 / s)
  hLs_ge6 : 6 ≤ tsLs s
  hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2
  hlog2_le : Real.log 2 ≤ 1
  hsq_ge : C_threeStage * tsLs s ≤ Real.sqrt (tsL s R * tsLs s)
  hsq_1000 : (1000 : ℝ) ≤ Real.sqrt (tsL s R * tsLs s)
  hE_pos : 0 < tsE s
  h1000E_lt_l : 1000 * tsE s < tsL s R
  h200E_le_Csq : 200 * tsE s ≤ (1 / 100) * C_threeStage * Real.sqrt (tsL s R * tsLs s)
  hRs : 1000 * s < R
  hstep_bound : ∀ j : ℕ, K_good ≤ j → Real.log (1 / dScale d j) ≤ 2 * Real.log (1 / s) →
    |Real.log (dScale d j) - Real.log (dScale d (j + 1))| ≤ tsE s / 100
  hexists_idx : ∀ u : ℝ, Real.log s ≤ u → u ≤ Real.log (dScale d (K_good + 10)) →
    ∃ j : ℕ, K_good + 10 ≤ j ∧ u - tsE s / 100 ≤ Real.log (dScale d j) ∧ Real.log (dScale d j) ≤ u
  j_top : ℕ
  j_bot : ℕ
  hlogR_le_K : Real.log R ≤ Real.log (dScale d (K_good + 10))
  hj_top_ge : K_good + 10 ≤ j_top
  hj_top_lo : Real.log R - 4 * tsE s - tsE s / 100 ≤ Real.log (dScale d j_top)
  hj_top_hi : Real.log (dScale d j_top) ≤ Real.log R - 4 * tsE s
  hj_bot_ge : K_good + 10 ≤ j_bot
  hj_bot_lo : Real.log s + 5 * tsE s - tsE s / 100 ≤ Real.log (dScale d j_bot)
  hj_bot_hi : Real.log (dScale d j_bot) ≤ Real.log s + 5 * tsE s
  hlog_jbot2 : Real.log ((j_bot : ℝ) + 2) ≤ tsLs s + 4
  hj_top_lt_bot : j_top + 10 < j_bot
  hε0 : 0 < tsEps j_top j_bot
  hε8 : tsEps j_top j_bot ≤ 1 / 8
  hlog_pi_eps : Real.log (Real.pi / tsEps j_top j_bot) ≤ tsLs s + 8
  hslice_log_bounds : ∀ j : ℕ, j_top ≤ j → j ≤ j_bot → ∀ z ∈ uhp,
    (2 : ℝ)⁻¹ ^ (j + 1) ≤ ‖z‖ → ‖z‖ ≤ (2 : ℝ)⁻¹ ^ j → Real.sin (tsEps j_top j_bot) * ‖z‖ ≤ z.im →
    Real.log (dScale d j) - tsE s / 2 ≤ Real.log ‖d.Φ z - d.p‖ ∧
    Real.log ‖d.Φ z - d.p‖ ≤ Real.log (dScale d j) + tsE s / 2
  hW_sub_dom : closure (stolzCone j_top j_bot (tsEps j_top j_bot)) ⊆ uhp \ {d.z_p}
  hW_img_open : IsOpen (d.Φ '' stolzCone j_top j_bot (tsEps j_top j_bot))
  hclW_comp : IsCompact (closure (stolzCone j_top j_bot (tsEps j_top j_bot)))
  hcl_img_eq : closure (d.Φ '' stolzCone j_top j_bot (tsEps j_top j_bot)) =
    d.Φ '' closure (stolzCone j_top j_bot (tsEps j_top j_bot))

/-- **Step 1–2 Builder:** constructs `ThreeStageCtx` in the hard regime `C_threeStage ^ 2 * tsLs s < tsL s R`. -/
lemma build_threeStageCtx
    {S : Set ℂ} (hS_comp : IsCompact S) {x : ℂ} (d : MakarovSliceData S x)
    {y_far : ℂ} (hy_farS : y_far ∈ S) (hy_far_dist : Metric.diam S / 2 ≤ dist y_far d.p)
    {K_good : ℕ} (hK_good_ge : max d.K_loc 1000 ≤ K_good)
    (hK_good : ∀ j ≥ K_good,
      (1 / 2) * (j : ℝ) * Real.log 2 ≤ Real.log (1 / dScale d j) ∧
      Real.log (1 / dScale d j) ≤ 2 * (j : ℝ) * Real.log 2 ∧
      dScale d j < min (Metric.diam S / 4) (1 / 10))
    {s R : ℝ} (hs : 0 < s) (hsR : s < R)
    (hs_exp : s < Real.exp (-1000))
    (hR_le_diam : R ≤ Metric.diam S / 4)
    (hR_le_K : R ≤ dScale d (K_good + 10) * Real.exp (-100))
    (hl : 10 ≤ tsL s R)
    (hsmall : C_threeStage ^ 2 * tsLs s < tsL s R) :
    Nonempty (ThreeStageCtx S x d s R) := by
  let l := tsL s R
  let L_s := tsLs s
  let E_err := tsE s
  have hC₀_val : C_threeStage = (10 : ℝ) ^ 16 := rfl
  have h1s_gt : Real.exp 1000 < 1 / s := by
    have h1 : s < (Real.exp 1000)⁻¹ := by rwa [Real.exp_neg] at hs_exp
    rw [lt_div_iff₀ hs]
    have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos 1000)
    rwa [mul_inv_cancel₀ (Real.exp_pos 1000).ne'] at h2
  have hlog1s_gt : 1000 < Real.log (1 / s) := by
    have := Real.log_lt_log (Real.exp_pos 1000) h1s_gt; rwa [Real.log_exp] at this
  have hLs_ge6 : 6 ≤ L_s := by
    have h1 : Real.exp 6 < 2 + Real.log (1 / s) := by
      have h2 : Real.exp 6 < 500 := by
        have he : Real.exp 1 < 2.77 := exp_one_lt_277
        have : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (Real.exp 1) ^ 6 ≤ (2.77 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 6
          _ < 500 := by norm_num
      linarith
    have h3 := Real.log_lt_log (Real.exp_pos 6) h1
    rw [Real.log_exp] at h3; exact h3.le
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos zero_lt_two; linarith
  have hK_loc_le_good : d.K_loc ≤ K_good := (le_max_left d.K_loc 1000).trans hK_good_ge
  have hK_le_good : d.K ≤ K_good := d.hK_loc.trans hK_loc_le_good
  have hsq_ge : C_threeStage * L_s ≤ Real.sqrt (l * L_s) := by
    calc C_threeStage * L_s = Real.sqrt ((C_threeStage * L_s) ^ 2) := (Real.sqrt_sq (by
          rw [hC₀_val]; linarith only [hLs_ge6])).symm
      _ ≤ Real.sqrt (l * L_s) := Real.sqrt_le_sqrt (by
          have hL_nn : 0 ≤ L_s := by linarith only [hLs_ge6]
          calc (C_threeStage * L_s) ^ 2 = (C_threeStage ^ 2 * L_s) * L_s := by ring
            _ ≤ l * L_s := mul_le_mul_of_nonneg_right hsmall.le hL_nn)
  have hsq_1000 : (1000 : ℝ) ≤ Real.sqrt (l * L_s) := by
    have h1 := hsq_ge; rw [hC₀_val] at h1; linarith only [h1, hLs_ge6]
  have hE_def : E_err = 200000 * L_s + 10 * (10 : ℝ) ^ 13 := rfl
  have hE_pos : 0 < E_err := by linarith only [hE_def, hLs_ge6]
  have h1000E_lt_l : 1000 * E_err < l := by
    have hsm := hsmall; rw [hC₀_val] at hsm; linarith only [hsm, hE_def, hLs_ge6]
  have h200E_le_Csq : 200 * E_err ≤ (1 / 100) * C_threeStage * Real.sqrt (l * L_s) := by
    have h1 := hsq_ge; rw [hC₀_val] at h1 ⊢; linarith only [h1, hE_def, hLs_ge6]
  have hRs : 1000 * s < R := by
    have h1 : Real.exp 10 ≤ R / s := by
      have := Real.exp_le_exp.mpr hl
      rwa [Real.exp_log (div_pos (hs.trans hsR) hs)] at this
    have h1000 : (1000 : ℝ) < Real.exp 10 := by
      have he : (2.69 : ℝ) < Real.exp 1 := exp_one_gt_269
      have : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (1000 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith only [he]) 10
    exact (lt_div_iff₀ hs).mp (h1000.trans_le h1)
  have hlog16 : Real.log 16 ≤ 4 := ts_log16_le
  have hstep_bound : ∀ j : ℕ, K_good ≤ j → Real.log (1 / dScale d j) ≤ 2 * Real.log (1 / s) →
      |Real.log (dScale d j) - Real.log (dScale d (j + 1))| ≤ E_err / 100 := by
    intro j hjK hj_log
    have hj_le : (j : ℝ) ≤ 8 * Real.log (1 / s) := by
      have h1 := (hK_good j hjK).1
      have h2 : (1 / 4 : ℝ) * (j : ℝ) ≤ (1 / 2) * (j : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hlog2_ge (show 0 ≤ (1 / 2 : ℝ) * (j : ℝ) by positivity)
        linarith only [this]
      linarith only [h1, h2, hj_log]
    have hlogj2 : Real.log (((j + 1 : ℕ) : ℝ) + 2) ≤ L_s + 4 := by
      have h1 : ((j + 1 : ℕ) : ℝ) + 2 ≤ 16 * (2 + Real.log (1 / s)) := by push_cast; linarith only [hj_le, hlog1s_gt]
      calc Real.log (((j + 1 : ℕ) : ℝ) + 2) ≤ Real.log (16 * (2 + Real.log (1 / s))) :=
            Real.log_le_log (by positivity) h1
        _ = Real.log 16 + L_s := Real.log_mul (by norm_num) (by linarith only [hlog1s_gt])
        _ ≤ L_s + 4 := by linarith only [hlog16]
    have hrat := dScale_ratio_log_bound d (by omega) (show j < j + 1 by omega)
    rw [Nat.add_sub_cancel_left, Real.log_div (dScale_pos d j).ne' (dScale_pos d (j + 1)).ne'] at hrat
    have hsq_bd : 200 * Real.sqrt (((1 + 1 : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) + 2)) ≤ 400 * (L_s + 4) := by
      have hge1 : 1 ≤ L_s + 4 := by linarith only [hLs_ge6]
      have h1 : Real.sqrt (((1 + 1 : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) + 2)) ≤ 2 * (L_s + 4) := by
        calc Real.sqrt (((1 + 1 : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) + 2))
            ≤ Real.sqrt ((2 * (L_s + 4)) ^ 2) := by
              apply Real.sqrt_le_sqrt
              have hle2 : ((1 + 1 : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) + 2) ≤ 2 * (L_s + 4) := by
                rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]; linarith only [hlogj2]
              have hle4 : 2 * (L_s + 4) ≤ (2 * (L_s + 4)) ^ 2 := by nlinarith only [hge1]
              linarith only [hle2, hle4]
          _ = 2 * (L_s + 4) := Real.sqrt_sq (by linarith only [hLs_ge6])
      linarith only [h1]
    have htri : |Real.log (dScale d j) - Real.log (dScale d (j + 1))| ≤
        |Real.log (dScale d j) - Real.log (dScale d (j + 1)) - ((1 : ℕ) : ℝ) * Real.log 2| + Real.log 2 := by
      have h1 := abs_add_le (Real.log (dScale d j) - Real.log (dScale d (j + 1)) - ((1 : ℕ) : ℝ) * Real.log 2) (Real.log 2)
      rw [Nat.cast_one, one_mul, sub_add_cancel, abs_of_pos (by linarith only [hlog2_ge] : 0 < Real.log 2)] at h1
      simpa only [Nat.cast_one, one_mul] using h1
    linarith only [htri, hrat, hsq_bd, hlog2_le, hLs_ge6, hE_def]
  have hexists_idx : ∀ u : ℝ, Real.log s ≤ u → u ≤ Real.log (dScale d (K_good + 10)) →
      ∃ j : ℕ, K_good + 10 ≤ j ∧ u - E_err / 100 ≤ Real.log (dScale d j) ∧ Real.log (dScale d j) ≤ u := by
    intro u hu_lo hu_hi
    obtain ⟨M_k, hMk⟩ := exists_nat_gt (4 * Real.log (1 / s) / Real.log 2 + (K_good + 10 : ℝ))
    have hex : ∃ k : ℕ, K_good + 10 ≤ k ∧ Real.log (dScale d k) ≤ u := by
      refine ⟨max (K_good + 10) M_k, le_max_left _ _, ?_⟩
      have hge := (hK_good (max (K_good + 10) M_k) (by omega)).1
      rw [show Real.log (1 / dScale d (max (K_good + 10) M_k)) = -Real.log (dScale d (max (K_good + 10) M_k))
        by rw [one_div, Real.log_inv]] at hge
      have h1 : (M_k : ℝ) ≤ ((max (K_good + 10) M_k : ℕ) : ℝ) := by exact_mod_cast le_max_right (K_good + 10) M_k
      have h2 : 4 * Real.log (1 / s) / Real.log 2 < (M_k : ℝ) := by linarith only [hMk, Nat.cast_nonneg (α := ℝ) K_good]
      have h3 : 4 * Real.log (1 / s) < (M_k : ℝ) * Real.log 2 := (div_lt_iff₀ (by linarith only [hlog2_ge])).mp h2
      have h4 : Real.log (1 / s) = -Real.log s := by rw [one_div, Real.log_inv]
      have h5 : (M_k : ℝ) * Real.log 2 ≤ ((max (K_good + 10) M_k : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right h1 (by linarith only [hlog2_ge])
      linarith only [hge, h3, h4, h5, hu_lo, hlog1s_gt]
    classical
    let j := Nat.find hex
    have hj_spec : K_good + 10 ≤ j ∧ Real.log (dScale d j) ≤ u := Nat.find_spec hex
    refine ⟨j, hj_spec.1, ?_, hj_spec.2⟩
    rcases eq_or_lt_of_le hj_spec.1 with heq | hgt
    · rw [← heq]; linarith only [hu_hi, hE_pos]
    · have hj_prev_gt : u < Real.log (dScale d (j - 1)) := by
        by_contra hle; push Not at hle
        exact Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one) ⟨by omega, hle⟩
      have hj_prev_log : Real.log (1 / dScale d (j - 1)) ≤ 2 * Real.log (1 / s) := by
        rw [one_div, Real.log_inv]
        have h1 : Real.log (1 / s) = -Real.log s := by rw [one_div, Real.log_inv]
        linarith only [hj_prev_gt, hu_lo, h1, hlog1s_gt]
      have hst := hstep_bound (j - 1) (by omega) hj_prev_log
      rw [Nat.sub_add_cancel (by omega)] at hst
      linarith only [(abs_le.mp hst).2, hj_prev_gt]
  have hlogR_le_K : Real.log R ≤ Real.log (dScale d (K_good + 10)) := by
    have h2 : R ≤ dScale d (K_good + 10) :=
      hR_le_K.trans (mul_le_of_le_one_right (dScale_pos d _).le (Real.exp_le_one_iff.mpr (by norm_num)))
    exact Real.log_le_log (hs.trans hsR) h2
  have hlog_sub : Real.log R - Real.log s = l := (Real.log_div (hs.trans hsR).ne' hs.ne').symm
  obtain ⟨j_top, hj_top_ge, hj_top_lo, hj_top_hi⟩ :=
    hexists_idx (Real.log R - 4 * E_err) (by linarith only [hlog_sub, h1000E_lt_l, hE_pos])
      (by linarith only [hlogR_le_K, hE_pos])
  obtain ⟨j_bot, hj_bot_ge, hj_bot_lo, hj_bot_hi⟩ :=
    hexists_idx (Real.log s + 5 * E_err) (by linarith only [hE_pos])
      (by linarith only [hlog_sub, h1000E_lt_l, hE_pos, hlogR_le_K])
  have hj_bot_le_4log : (j_bot : ℝ) ≤ 8 * Real.log (1 / s) := by
    have h1 := (hK_good j_bot (by omega)).1
    rw [show Real.log (1 / dScale d j_bot) = -Real.log (dScale d j_bot) by rw [one_div, Real.log_inv]] at h1
    have h2 : Real.log (1 / s) = -Real.log s := by rw [one_div, Real.log_inv]
    have h3 : (1 / 4 : ℝ) * (j_bot : ℝ) ≤ (1 / 2) * (j_bot : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hlog2_ge (show 0 ≤ (1 / 2 : ℝ) * (j_bot : ℝ) by positivity)
      linarith only [this]
    linarith only [h1, h2, h3, hj_bot_lo, hE_pos, hlog1s_gt]
  have hlog_jbot2 : Real.log ((j_bot : ℝ) + 2) ≤ L_s + 4 := by
    have h1 : (j_bot : ℝ) + 2 ≤ 16 * (2 + Real.log (1 / s)) := by linarith only [hj_bot_le_4log, hlog1s_gt]
    calc Real.log ((j_bot : ℝ) + 2) ≤ Real.log (16 * (2 + Real.log (1 / s))) := Real.log_le_log (by positivity) h1
      _ = Real.log 16 + L_s := Real.log_mul (by norm_num) (by linarith only [hlog1s_gt])
      _ ≤ L_s + 4 := by linarith only [hlog16]
  have hj_top_lt_bot : j_top + 10 < j_bot := by
    by_contra hle; push Not at hle
    have hdef := dScale_monotone_defect d (by omega) (show j_bot ≤ j_top + 10 by exact hle)
    have h_jtop_le : (j_top : ℝ) ≤ 8 * Real.log (1 / s) := by
      have h1 := (hK_good j_top (by omega)).1
      rw [show Real.log (1 / dScale d j_top) = -Real.log (dScale d j_top) by rw [one_div, Real.log_inv]] at h1
      have h2 : Real.log (1 / s) = -Real.log s := by rw [one_div, Real.log_inv]
      have h3 : (1 / 4 : ℝ) * (j_top : ℝ) ≤ (1 / 2) * (j_top : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hlog2_ge (show 0 ≤ (1 / 2 : ℝ) * (j_top : ℝ) by positivity)
        linarith only [this]
      linarith only [h1, h2, h3, hj_top_lo, hlog_sub, h1000E_lt_l, hE_pos, hlog1s_gt]
    have hlog_jt10 : Real.log (((j_top + 10 : ℕ) : ℝ) + 2) ≤ L_s + 5 := by
      have h1 : ((j_top + 10 : ℕ) : ℝ) + 2 ≤ 32 * (2 + Real.log (1 / s)) := by push_cast; linarith only [h_jtop_le, hlog1s_gt]
      have hlog32 : Real.log 32 ≤ 5 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
        push_cast; linarith only [hlog2_le]
      calc Real.log (((j_top + 10 : ℕ) : ℝ) + 2) ≤ Real.log (32 * (2 + Real.log (1 / s))) := Real.log_le_log (by positivity) h1
        _ = Real.log 32 + L_s := Real.log_mul (by norm_num) (by linarith only [hlog1s_gt])
        _ ≤ L_s + 5 := by linarith only [hlog32]
    have h10 := dScale_ratio_log_bound d (by omega) (show j_top < j_top + 10 by omega)
    rw [Nat.add_sub_cancel_left, Real.log_div (dScale_pos d j_top).ne' (dScale_pos d (j_top + 10)).ne'] at h10
    have hsq11 : Real.sqrt (((10 + 1 : ℕ) : ℝ) * Real.log (((j_top + 10 : ℕ) : ℝ) + 2)) ≤ 4 * (L_s + 5) := by
      have hge1 : 1 ≤ L_s + 5 := by linarith only [hLs_ge6]
      calc Real.sqrt (((10 + 1 : ℕ) : ℝ) * Real.log (((j_top + 10 : ℕ) : ℝ) + 2))
          ≤ Real.sqrt ((4 * (L_s + 5)) ^ 2) := by
            apply Real.sqrt_le_sqrt
            have hle11 : ((10 + 1 : ℕ) : ℝ) * Real.log (((j_top + 10 : ℕ) : ℝ) + 2) ≤ 11 * (L_s + 5) := by
              rw [show ((10 + 1 : ℕ) : ℝ) = 11 by norm_num]; linarith only [hlog_jt10]
            have hle16 : 11 * (L_s + 5) ≤ (4 * (L_s + 5)) ^ 2 := by nlinarith only [hge1]
            linarith only [hle11, hle16]
        _ = 4 * (L_s + 5) := Real.sqrt_sq (by linarith only [hLs_ge6])
    have h10_hi : Real.log (dScale d j_top) - Real.log (dScale d (j_top + 10)) ≤ 10 * Real.log 2 + 800 * (L_s + 5) := by
      have h10' := (abs_le.mp h10).2
      rw [show ((10 : ℕ) : ℝ) = 10 by norm_num] at h10'
      linarith only [h10', hsq11]
    linarith only [hdef, h10_hi, hlog_jt10, hj_top_lo, hj_bot_hi, hlog_sub, h1000E_lt_l, hE_def, hlog2_le, hLs_ge6]
  let ε := tsEps j_top j_bot
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε8 : ε ≤ 1 / 8 := min_le_left _ _
  have hlog_pi_eps : Real.log (Real.pi / ε) ≤ L_s + 8 := by
    have hinv_le : 1 / ε ≤ 8 * (j_bot : ℝ) + 8 := by
      have hsub : ((j_bot - j_top : ℕ) : ℝ) ≤ (j_bot : ℝ) := by exact_mod_cast Nat.sub_le j_bot j_top
      have h1 : (1 : ℝ) / (8 * (j_bot : ℝ) + 8) ≤ ε :=
        le_min (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [Nat.cast_nonneg (α := ℝ) j_bot])
          (one_div_le_one_div_of_le (by positivity) (by linarith only [hsub]))
      rw [div_le_iff₀ hε0]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * (j_bot : ℝ) + 8)
      rw [one_div_mul_cancel (by positivity), mul_comm] at h2
      exact h2
    have hpi_eps_le : Real.pi / ε ≤ 1000 * (2 + Real.log (1 / s)) := by
      rw [show Real.pi / ε = Real.pi * (1 / ε) by ring]
      calc Real.pi * (1 / ε) ≤ 4 * (8 * (j_bot : ℝ) + 8) := mul_le_mul Real.pi_lt_four.le hinv_le (by positivity) (by norm_num)
        _ ≤ 1000 * (2 + Real.log (1 / s)) := by linarith only [hj_bot_le_4log, hlog1s_gt]
    have hlog1000 : Real.log 1000 ≤ 8 := by
      have h3 : (1000 : ℝ) < Real.exp 8 := by
        have he : (2.69 : ℝ) < Real.exp 1 := exp_one_gt_269
        have : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (1000 : ℝ) < (2.5 : ℝ) ^ 8 := by norm_num
          _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith only [he]) 8
      exact (Real.log_lt_log (by norm_num) h3).le.trans (by rw [Real.log_exp])
    calc Real.log (Real.pi / ε) ≤ Real.log (1000 * (2 + Real.log (1 / s))) := Real.log_le_log (by positivity) hpi_eps_le
      _ = Real.log 1000 + L_s := Real.log_mul (by norm_num) (by linarith only [hlog1s_gt])
      _ ≤ L_s + 8 := by linarith only [hlog1000]
  have hslice_log_bounds : ∀ j : ℕ, j_top ≤ j → j ≤ j_bot → ∀ z ∈ uhp,
      (2 : ℝ)⁻¹ ^ (j + 1) ≤ ‖z‖ → ‖z‖ ≤ (2 : ℝ)⁻¹ ^ j → Real.sin ε * ‖z‖ ≤ z.im →
      Real.log (dScale d j) - E_err / 2 ≤ Real.log ‖d.Φ z - d.p‖ ∧
      Real.log ‖d.Φ z - d.p‖ ≤ Real.log (dScale d j) + E_err / 2 := by
    intro j hjt hjb z hz_uhp hz_lo hz_hi hz_ang
    have hj_loc : d.K_loc ≤ j := by omega
    have hlo : Real.exp (-20) * (ε / Real.pi) ^ 16 * dScale d j ≤ ‖d.Φ z - d.p‖ :=
      d.hΦ_dist_lo ε hε0 (by linarith only [hε8]) j hj_loc z hz_uhp hz_lo hz_hi hz_ang
    have hhi : ‖d.Φ z - d.p‖ ≤ Real.exp (80000 * Real.log ((j : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) *
        (Real.pi / ε) ^ 15 * dScale d j :=
      d.hΦ_dist_hi ε hε0 (by linarith only [hε8]) j hj_loc z hz_uhp hz_lo hz_hi hz_ang
    have hpos_lo : 0 < Real.exp (-20) * (ε / Real.pi) ^ 16 * dScale d j :=
      mul_pos (mul_pos (Real.exp_pos _) (pow_pos (div_pos hε0 Real.pi_pos) 16)) (dScale_pos d j)
    have hnorm_pos : 0 < ‖d.Φ z - d.p‖ := lt_of_lt_of_le hpos_lo hlo
    have hlogj : Real.log ((j : ℝ) + 2) ≤ L_s + 4 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hjb 2)).trans hlog_jbot2
    constructor
    · have h1 := Real.log_le_log hpos_lo hlo
      rw [Real.log_mul (mul_pos (Real.exp_pos _) (pow_pos (div_pos hε0 Real.pi_pos) 16)).ne' (dScale_pos d j).ne',
        Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hε0 Real.pi_pos) 16).ne',
        Real.log_exp, Real.log_pow,
        show ε / Real.pi = (Real.pi / ε)⁻¹ by field_simp [Real.pi_ne_zero, hε0.ne'], Real.log_inv] at h1
      linarith only [h1, hlog_pi_eps, hE_def, hLs_ge6]
    · have h1 := Real.log_le_log hnorm_pos hhi
      rw [Real.log_mul (mul_pos (Real.exp_pos _) (pow_pos (div_pos Real.pi_pos hε0) 15)).ne' (dScale_pos d j).ne',
        Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos Real.pi_pos hε0) 15).ne',
        Real.log_exp, Real.log_pow] at h1
      linarith only [h1, hlogj, hlog_pi_eps, hE_def, hLs_ge6]
  have hW_sub_dom : closure (stolzCone j_top j_bot ε) ⊆ uhp \ {d.z_p} := fun z hz => by
    have hz_uhp : z ∈ uhp := closure_stolzCone_subset_uhp j_top j_bot hε0 (by linarith [Real.pi_gt_three]) hz
    have hz_cl := closure_stolzCone_subset j_top j_bot ε hz
    have hj_loc : d.K_loc ≤ j_top := by omega
    exact ⟨hz_uhp, d.hz_p_out z hz_uhp (hz_cl.2.1.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hj_loc))⟩
  have hW_img_open : IsOpen (d.Φ '' stolzCone j_top j_bot ε) :=
    isOpen_image_Φ hS_comp.isClosed d (isOpen_stolzCone _ _ _) (subset_closure.trans hW_sub_dom)
  have hclW_comp : IsCompact (closure (stolzCone j_top j_bot ε)) :=
    (isBounded_stolzCone j_top j_bot ε).isCompact_closure
  have hcl_img_eq : closure (d.Φ '' stolzCone j_top j_bot ε) = d.Φ '' closure (stolzCone j_top j_bot ε) := by
    have hcomp_img : IsCompact (d.Φ '' closure (stolzCone j_top j_bot ε)) :=
      hclW_comp.image_of_continuousOn (d.hΦ_holo.continuousOn.mono hW_sub_dom)
    refine le_antisymm (hcomp_img.isClosed.closure_subset_iff.mpr (Set.image_mono subset_closure)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ContinuousOn.image_closure (d.hΦ_holo.continuousOn.mono hW_sub_dom) ⟨z, hz, rfl⟩
  exact ⟨⟨hs, hsR, hR_le_diam, hl, y_far, hy_farS, hy_far_dist, K_good, hK_loc_le_good, hK_le_good,
    hK_good, hlog1s_gt, hLs_ge6, hlog2_ge, hlog2_le, hsq_ge, hsq_1000, hE_pos, h1000E_lt_l,
    h200E_le_Csq, hRs, hstep_bound, hexists_idx, j_top, j_bot, hlogR_le_K, hj_top_ge, hj_top_lo, hj_top_hi,
    hj_bot_ge, hj_bot_lo, hj_bot_hi, hlog_jbot2, hj_top_lt_bot, hε0, hε8, hlog_pi_eps,
    hslice_log_bounds, hW_sub_dom, hW_img_open, hclW_comp, hcl_img_eq⟩⟩

/-- **Link 2 (Complement Carleman Angular Lower Bound):**
On any sub-annulus `[r₁, r₂] ⊆ [9 * s, R / 4]` with `10 ≤ log (r₂ / r₁)`, the complement of
`K_wide = S ∪ closure W_img` has Carleman angular integral at least `log (r₂ / r₁) - 40 * E_err - 2000 * √(l * L_s)`. -/
private lemma threeStage_comp_carleman_lb {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S)
    {x : ℂ} {d : MakarovSliceData S x} {s R : ℝ} (c : ThreeStageCtx S x d s R)
    {r₁ r₂ : ℝ} (hr₁_ge : 9 * s ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂_le : r₂ ≤ R / 4)
    (hl₁₂ : 10 ≤ Real.log (r₂ / r₁)) :
    let W_img := d.Φ '' stolzCone c.j_top c.j_bot (tsEps c.j_top c.j_bot)
    let K_wide := S ∪ closure W_img
    Real.log (r₂ / r₁) - 40 * tsE s - 2000 * Real.sqrt (tsL s R * tsLs s) ≤
      ∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
        Real.pi / (sliceAngleAt d.p ({w : ℂ | r₁ < dist w d.p ∧ dist w d.p < r₂} \ K_wide) u +
          1 / Real.log (r₂ / r₁)) := by
  intro W_img K_wide
  let l := tsL s R
  let L_s := tsLs s
  let E_err := tsE s
  let ε := tsEps c.j_top c.j_bot
  have hE_def : E_err = 200000 * L_s + 10 * (10 : ℝ) ^ 13 := rfl
  let l₁₂ : ℝ := Real.log (r₂ / r₁)
  let V₂ : Set ℂ := {w : ℂ | r₁ < dist w d.p ∧ dist w d.p < r₂} \ K_wide
  have hK_wide_closed : IsClosed K_wide := hS_comp.isClosed.union isClosed_closure
  have hV₂_open : IsOpen V₂ :=
    ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).sdiff hK_wide_closed
  have hr₁_pos : 0 < r₁ := by linarith only [hr₁_ge, c.hs]
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  have hdiff_log : Real.log r₂ - Real.log r₁ = l₁₂ := (Real.log_div hr₂_pos.ne' hr₁_pos.ne').symm
  have hV₂_nn : 0 ≤ ∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
      Real.pi / (sliceAngleAt d.p V₂ u + 1 / l₁₂) :=
    intervalIntegral.integral_nonneg (by linarith only [hdiff_log, hl₁₂]) fun u _ =>
      div_nonneg Real.pi_pos.le (add_nonneg (sliceAngleAt_nonneg d.p V₂ u) (by positivity))
  by_cases hshort : l₁₂ ≤ 40 * E_err
  · linarith [Real.sqrt_nonneg (l * L_s)]
  push Not at hshort
  let u_lo : ℝ := max (Real.log r₁ + 5 / 2) (Real.log (dScale d c.j_bot) + 2 * E_err)
  let u_hi : ℝ := min (Real.log r₂ - 5 / 2) (Real.log (dScale d c.j_top) - 2 * E_err)
  have hlogr₁_ge : Real.log s < Real.log r₁ := Real.log_lt_log c.hs (by linarith only [hr₁_ge, c.hs])
  have hlogr₂_le : Real.log r₂ < Real.log R := Real.log_lt_log hr₂_pos (by linarith only [hr₂_le, c.hs, c.hsR])
  have hulo_le : u_lo ≤ Real.log r₁ + 7 * E_err :=
    max_le (by linarith only [hE_def, c.hLs_ge6]) (by linarith only [c.hj_bot_hi, hlogr₁_ge])
  have huhi_ge : Real.log r₂ - 7 * E_err ≤ u_hi :=
    le_min (by linarith only [hE_def, c.hLs_ge6]) (by linarith only [c.hj_top_lo, hlogr₂_le, c.hE_pos])
  have hulen_ge : l₁₂ - 14 * E_err ≤ u_hi - u_lo := by linarith only [hulo_le, huhi_ge, hdiff_log]
  have hulo_lt_uhi : u_lo + 10 * E_err < u_hi := by linarith only [hulen_ge, hshort, hE_def, c.hLs_ge6]
  have hu_hi_le_K : u_hi + E_err ≤ Real.log (dScale d (c.K_good + 10)) := by
    have h1 : u_hi ≤ Real.log (dScale d c.j_top) - 2 * E_err := min_le_right _ _
    have h2 : Real.log (dScale d c.j_top) ≤ Real.log R - 4 * E_err := c.hj_top_hi
    linarith only [h1, h2, c.hlogR_le_K, hE_def, c.hLs_ge6]
  obtain ⟨j_a, hja_ge, hja_lo', hja_hi⟩ := c.hexists_idx (u_hi + E_err)
    (by have : Real.log r₁ + 5 / 2 ≤ u_lo := le_max_left _ _; linarith only [this, hulo_lt_uhi, hlogr₁_ge, hE_def, c.hLs_ge6])
    hu_hi_le_K
  obtain ⟨j_b, hjb_ge, hjb_lo', hjb_hi⟩ := c.hexists_idx (u_lo - E_err)
    (by
      have hu : Real.log (dScale d c.j_bot) + 2 * E_err ≤ u_lo := le_max_right _ _
      have hjbl : Real.log s + 5 * E_err - E_err / 100 ≤ Real.log (dScale d c.j_bot) := c.hj_bot_lo
      linarith only [hu, hjbl, hE_def, c.hLs_ge6])
    (by linarith only [hu_hi_le_K, hulo_lt_uhi, hE_def, c.hLs_ge6])
  have hja_lo : u_hi + E_err - E_err / 100 ≤ Real.log (dScale d j_a) := hja_lo'
  have hjb_lo : u_lo - E_err - E_err / 100 ≤ Real.log (dScale d j_b) := hjb_lo'
  have hja_ge_top : c.j_top ≤ j_a := by
    by_contra hlt; push Not at hlt
    have hdef := dScale_monotone_defect d (by have := c.hK_le_good; have := c.hj_top_ge; omega) hlt.le
    have hlogjt : Real.log ((c.j_top : ℝ) + 2) ≤ L_s + 4 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (by have := c.hj_top_lt_bot; omega : c.j_top ≤ c.j_bot) 2)).trans c.hlog_jbot2
    have hu_hi_le : u_hi ≤ Real.log (dScale d c.j_top) - 2 * E_err := min_le_right _ _
    linarith only [hdef, hlogjt, hja_hi, hu_hi_le, hE_def, c.hLs_ge6]
  have hjb_lt_bot : j_b + 1 ≤ c.j_bot := by
    by_contra hgt; push Not at hgt
    have hdef := dScale_monotone_defect d (by have := c.hK_le_good; omega) (show c.j_bot ≤ j_b by omega)
    have hjb_log : Real.log (1 / dScale d j_b) ≤ 2 * Real.log (1 / s) := by
      rw [one_div, Real.log_inv]
      have h1 : Real.log (1 / s) = -Real.log s := by rw [one_div, Real.log_inv]
      have hu_lo_ge : Real.log (dScale d c.j_bot) + 2 * E_err ≤ u_lo := le_max_right _ _
      have hjbl : Real.log s + 5 * E_err - E_err / 100 ≤ Real.log (dScale d c.j_bot) := c.hj_bot_lo
      linarith only [hjb_lo, hu_lo_ge, hjbl, h1, hE_def, c.hLs_ge6, c.hlog1s_gt]
    have hjb_le_8 : (j_b : ℝ) ≤ 8 * Real.log (1 / s) := by
      have h1 := (c.hK_good j_b (by omega)).1
      have h2 : (1 / 4 : ℝ) * (j_b : ℝ) ≤ (1 / 2) * (j_b : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left c.hlog2_ge (show 0 ≤ (1 / 2 : ℝ) * (j_b : ℝ) by positivity)
        linarith only [this]
      linarith only [h1, h2, hjb_log]
    have hlogjb : Real.log ((j_b : ℝ) + 2) ≤ L_s + 4 := by
      have h1 : (j_b : ℝ) + 2 ≤ 16 * (2 + Real.log (1 / s)) := by linarith only [hjb_le_8, c.hlog1s_gt]
      have hlog16 : Real.log 16 ≤ 4 := ts_log16_le
      calc Real.log ((j_b : ℝ) + 2) ≤ Real.log (16 * (2 + Real.log (1 / s))) := Real.log_le_log (by positivity) h1
        _ = Real.log 16 + L_s := Real.log_mul (by norm_num) (by linarith only [c.hlog1s_gt])
        _ ≤ L_s + 4 := by linarith only [hlog16]
    have hu_lo_ge : Real.log (dScale d c.j_bot) + 2 * E_err ≤ u_lo := le_max_right _ _
    linarith only [hdef, hlogjb, hjb_lo, hu_lo_ge, hE_def, c.hLs_ge6]
  have hja_lt_jb : j_a + 1 < j_b := by
    by_contra hle; push Not at hle
    have hdef := dScale_monotone_defect d (by have := c.hK_le_good; have := c.hj_top_ge; omega) (show j_b ≤ j_a + 1 by exact hle)
    have hja_log : Real.log (1 / dScale d j_a) ≤ 2 * Real.log (1 / s) := by
      rw [one_div, Real.log_inv]
      have h1s : Real.log (1 / s) = -Real.log s := by rw [one_div, Real.log_inv]
      have hu_lo_ge : Real.log (dScale d c.j_bot) + 2 * E_err ≤ u_lo := le_max_right _ _
      have hjbl : Real.log s + 5 * E_err - E_err / 100 ≤ Real.log (dScale d c.j_bot) := c.hj_bot_lo
      linarith only [hja_lo, hulo_lt_uhi, hu_lo_ge, hjbl, h1s, hE_def, c.hLs_ge6, c.hlog1s_gt]
    have hja_le_8 : (j_a : ℝ) ≤ 8 * Real.log (1 / s) := by
      have h1 := (c.hK_good j_a (by omega)).1
      have h2 : (1 / 4 : ℝ) * (j_a : ℝ) ≤ (1 / 2) * (j_a : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left c.hlog2_ge (show 0 ≤ (1 / 2 : ℝ) * (j_a : ℝ) by positivity)
        linarith only [this]
      linarith only [h1, h2, hja_log]
    have hlog_ja1 : Real.log (((j_a + 1 : ℕ) : ℝ) + 2) ≤ L_s + 4 := by
      have h1 : ((j_a + 1 : ℕ) : ℝ) + 2 ≤ 16 * (2 + Real.log (1 / s)) := by push_cast; linarith only [hja_le_8, c.hlog1s_gt]
      have hlog16 : Real.log 16 ≤ 4 := ts_log16_le
      calc Real.log (((j_a + 1 : ℕ) : ℝ) + 2) ≤ Real.log (16 * (2 + Real.log (1 / s))) := Real.log_le_log (by positivity) h1
        _ = Real.log 16 + L_s := Real.log_mul (by norm_num) (by linarith only [c.hlog1s_gt])
        _ ≤ L_s + 4 := by linarith only [hlog16]
    have hja_step : Real.log (dScale d j_a) - Real.log (dScale d (j_a + 1)) ≤ E_err / 100 :=
      (abs_le.mp (c.hstep_bound j_a (by omega) hja_log)).2
    linarith only [hdef, hlog_ja1, hja_step, hja_lo, hjb_hi, hulo_lt_uhi, hE_def, c.hLs_ge6]
  let D_ab : Set ℂ := d.Φ '' stolzCone j_a (j_b + 1) ε
  let z₀_ab : ℂ := d.Φ (Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ))
  let r_in_ab : ℝ := 2 * (Real.exp (80000 * Real.log ((j_b : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) *
    (Real.pi / ε) ^ 15 * dScale d j_b)
  let r_out_ab : ℝ := ‖z₀_ab - d.p‖
  have hax_im : (Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ)).im = (2 : ℝ)⁻¹ ^ (j_a + 1) := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; simp
  have hax_uhp : Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ) ∈ uhp := by
    change 0 < (Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ)).im; rw [hax_im]; positivity
  have hax_norm : ‖Complex.I * (((2 : ℝ)⁻¹ ^ (j_a + 1) : ℝ) : ℂ)‖ = (2 : ℝ)⁻¹ ^ (j_a + 1) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hax_bd : Real.log (dScale d j_a) - E_err / 2 ≤ Real.log r_out_ab ∧
      Real.log r_out_ab ≤ Real.log (dScale d j_a) + E_err / 2 :=
    c.hslice_log_bounds j_a hja_ge_top (by omega) _ hax_uhp hax_norm.ge
      (by rw [hax_norm]; exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j_a))
      (by rw [hax_norm, hax_im]; exact mul_le_of_le_one_left (by positivity) (Real.sin_le_one ε))
  have hrin_log_le : Real.log r_in_ab + 5 / 2 ≤ u_lo := by
    have hlogj : Real.log ((j_b : ℝ) + 2) ≤ L_s + 4 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (by omega : j_b ≤ c.j_bot) 2)).trans c.hlog_jbot2
    have hrin_eq : r_in_ab = 2 * Real.exp (80000 * Real.log ((j_b : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) *
        (Real.pi / ε) ^ 15 * dScale d j_b := by dsimp [r_in_ab]; ring
    rw [hrin_eq,
      Real.log_mul (mul_pos (mul_pos two_pos (Real.exp_pos _)) (pow_pos (div_pos Real.pi_pos c.hε0) 15)).ne' (dScale_pos d j_b).ne',
      Real.log_mul (mul_pos two_pos (Real.exp_pos _)).ne' (pow_pos (div_pos Real.pi_pos c.hε0) 15).ne',
      Real.log_mul two_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    linarith only [hlogj, c.hlog_pi_eps, hjb_hi, c.hlog2_le, hE_def, c.hLs_ge6]
  have hrout_log_ge : u_hi ≤ Real.log r_out_ab - 5 / 2 := by linarith only [hax_bd.1, hja_lo, hE_def, c.hLs_ge6]
  have hrout_le_diam : r_out_ab ≤ Metric.diam S / 2 := by
    have hu_hi_le : u_hi ≤ Real.log (dScale d c.j_top) - 2 * E_err := min_le_right _ _
    have htop_hi : Real.log (dScale d c.j_top) ≤ Real.log R - 4 * E_err := c.hj_top_hi
    have h1 : Real.log r_out_ab ≤ Real.log R := by linarith only [hax_bd.2, hja_hi, hu_hi_le, htop_hi, hE_def, c.hLs_ge6]
    have h2 : r_out_ab ≤ R := by
      by_contra hgt; push Not at hgt
      linarith only [Real.log_lt_log (c.hs.trans c.hsR) hgt, h1]
    linarith only [h2, c.hR_le_diam, c.hs, c.hsR]
  have hrin_pos : 0 < r_in_ab :=
    mul_pos two_pos (mul_pos (mul_pos (Real.exp_pos _) (pow_pos (div_pos Real.pi_pos c.hε0) 15)) (dScale_pos d j_b))
  have hrout_pos : 0 < r_out_ab := by
    have h1 : Real.exp (-20) * (ε / Real.pi) ^ 16 * dScale d j_a ≤ r_out_ab :=
      d.hΦ_dist_lo ε c.hε0 (by linarith only [c.hε8]) j_a (by have := c.hK_loc_le_good; omega)
        _ hax_uhp hax_norm.ge (by rw [hax_norm]; exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j_a))
        (by rw [hax_norm, hax_im]; exact mul_le_of_le_one_left (by positivity) (Real.sin_le_one ε))
    exact lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) (pow_pos (div_pos c.hε0 Real.pi_pos) 16)) (dScale_pos d j_a)) h1
  let l_ab : ℝ := Real.log (r_out_ab / r_in_ab)
  have hlab_ge : u_hi - u_lo + 5 ≤ l_ab := by
    dsimp [l_ab]; rw [Real.log_div hrout_pos.ne' hrin_pos.ne']; linarith only [hrin_log_le, hrout_log_ge]
  have hr_in_lt_out : r_in_ab < r_out_ab := by
    have : Real.log r_in_ab < Real.log r_out_ab := by linarith only [hrin_log_le, hrout_log_ge, hulo_lt_uhi, c.hE_pos]
    exact (Real.log_lt_log_iff hrin_pos hrout_pos).mp this
  have hlab_ge10 : 10 ≤ l_ab := by linarith only [hlab_ge, hulo_lt_uhi, c.hE_pos, hE_def, c.hLs_ge6]
  have hlink1 := stolz_angular_integral_upper hB hS_comp hS_conn d
    (by have := c.hK_loc_le_good; omega) hja_lt_jb c.hε0 c.hε8
    ⟨c.y_far, c.hy_farS, hrout_le_diam.trans c.hy_far_dist⟩ hr_in_lt_out hlab_ge10
  let l_use : ℝ := min l_ab l₁₂
  have hluse_ge : u_hi - u_lo ≤ l_use := le_min (by linarith only [hlab_ge]) (by
    have h1 : Real.log r₁ + 5 / 2 ≤ u_lo := le_max_left _ _
    have h2 : u_hi ≤ Real.log r₂ - 5 / 2 := min_le_left _ _
    linarith only [h1, h2, hdiff_log])
  have hluse_pos : 0 < l_use := by linarith only [hluse_ge, hulo_lt_uhi, c.hE_pos]
  have hDab_sub_W : D_ab ⊆ W_img := Set.image_mono fun z hz =>
    ⟨(pow_le_pow_of_le_one (by positivity) (by norm_num) hjb_lt_bot).trans_lt hz.1,
     hz.2.1.trans_le (pow_le_pow_of_le_one (by positivity) (by norm_num) hja_ge_top), hz.2.2⟩
  have hDab_open : IsOpen D_ab := isOpen_image_Φ hS_comp.isClosed d (isOpen_stolzCone _ _ _)
    (fun z hz => c.hW_sub_dom (subset_closure ⟨(pow_le_pow_of_le_one (by positivity) (by norm_num) hjb_lt_bot).trans_lt hz.1,
      hz.2.1.trans_le (pow_le_pow_of_le_one (by positivity) (by norm_num) hja_ge_top), hz.2.2⟩))
  have hW_disj_V₂ : Disjoint W_img V₂ := by
    rw [Set.disjoint_left]; intro w hwW hwV
    exact hwV.2 (Or.inr (subset_closure hwW))
  have hcs_pt : ∀ u : ℝ,
      2 - 2 / (Real.pi * l_use) ≤
        Real.pi / (sliceAngleAt d.p W_img u + 1 / l_use) +
        Real.pi / (sliceAngleAt d.p V₂ u + 1 / l_use) := fun u => by
    let a : ℝ := sliceAngleAt d.p W_img u + 1 / l_use
    let b : ℝ := sliceAngleAt d.p V₂ u + 1 / l_use
    have ha_pos : 0 < a := add_pos_of_nonneg_of_pos (sliceAngleAt_nonneg d.p W_img u) (by positivity)
    have hb_pos : 0 < b := add_pos_of_nonneg_of_pos (sliceAngleAt_nonneg d.p V₂ u) (by positivity)
    have hab_le : a + b ≤ 2 * (Real.pi + 1 / l_use) := by
      have := sliceAngleAt_disjoint_add d.p c.hW_img_open hV₂_open hW_disj_V₂ u; linarith
    have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith only [sq_nonneg (a - b)]
    have hsum_inv : 4 / (a + b) ≤ 1 / a + 1 / b := by
      rw [one_div, one_div, inv_add_inv ha_pos.ne' hb_pos.ne', div_le_div_iff₀ (by linarith only [ha_pos, hb_pos]) (mul_pos ha_pos hb_pos)]
      nlinarith only [h4ab]
    have h1 : 2 * Real.pi / (Real.pi + 1 / l_use) ≤ Real.pi / a + Real.pi / b := by
      calc 2 * Real.pi / (Real.pi + 1 / l_use) = 4 * Real.pi / (2 * (Real.pi + 1 / l_use)) := by
            field_simp [(show Real.pi + 1 / l_use ≠ 0 by positivity)]; ring
        _ ≤ 4 * Real.pi / (a + b) := div_le_div_of_nonneg_left (by positivity) (by linarith only [ha_pos, hb_pos]) hab_le
        _ = Real.pi * (4 / (a + b)) := by ring
        _ ≤ Real.pi * (1 / a + 1 / b) := mul_le_mul_of_nonneg_left hsum_inv Real.pi_pos.le
        _ = Real.pi / a + Real.pi / b := by ring
    have h2 : 2 - 2 / (Real.pi * l_use) ≤ 2 * Real.pi / (Real.pi + 1 / l_use) := by
      have hden : 0 < Real.pi + 1 / l_use := by positivity
      rw [le_div_iff₀ hden]
      have halg : 2 * Real.pi - (2 - 2 / (Real.pi * l_use)) * (Real.pi + 1 / l_use) =
          2 / (Real.pi * l_use ^ 2) := by
        field_simp [Real.pi_ne_zero, hluse_pos.ne']; ring
      have hnn : 0 ≤ 2 / (Real.pi * l_use ^ 2) := by positivity
      linarith only [halg, hnn]
    exact h2.trans h1
  have hint_W_le_link1 : (∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p W_img u + 1 / l_use)) ≤
      ∫ u in (Real.log r_in_ab + 5 / 2)..(Real.log r_out_ab - 5 / 2),
        Real.pi / (sliceAngleAt d.p D_ab u + 1 / l_ab) := by
    have hmono_pt : (∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p W_img u + 1 / l_use)) ≤
        ∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p D_ab u + 1 / l_ab) := by
      refine intervalIntegral.integral_mono_on (by linarith only [hulo_lt_uhi, c.hE_pos])
        (intervalIntegral_sliceAngleAt_integrable d.p c.hW_img_open hluse_pos _ _)
        (intervalIntegral_sliceAngleAt_integrable d.p hDab_open (by linarith only [hlab_ge10]) _ _) fun u _ => ?_
      refine div_le_div_of_nonneg_left Real.pi_pos.le (add_pos_of_nonneg_of_pos (sliceAngleAt_nonneg d.p D_ab u) (by positivity)) ?_
      exact add_le_add (sliceAngleAt_mono d.p hDab_sub_W u)
        (one_div_le_one_div_of_le hluse_pos (min_le_left _ _))
    have hsub_int : (∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p D_ab u + 1 / l_ab)) ≤
        ∫ u in (Real.log r_in_ab + 5 / 2)..(Real.log r_out_ab - 5 / 2),
          Real.pi / (sliceAngleAt d.p D_ab u + 1 / l_ab) := by
      have hint := intervalIntegral_sliceAngleAt_integrable d.p hDab_open (by linarith only [hlab_ge10])
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint (Real.log r_in_ab + 5 / 2) u_hi) (hint u_hi (Real.log r_out_ab - 5 / 2)),
        ← intervalIntegral.integral_add_adjacent_intervals (hint (Real.log r_in_ab + 5 / 2) u_lo) (hint u_lo u_hi)]
      have h1 : 0 ≤ ∫ u in (Real.log r_in_ab + 5 / 2)..u_lo, Real.pi / (sliceAngleAt d.p D_ab u + 1 / l_ab) :=
        intervalIntegral.integral_nonneg hrin_log_le fun u _ => div_nonneg Real.pi_pos.le (add_nonneg (sliceAngleAt_nonneg d.p D_ab u) (by positivity))
      have h2 : 0 ≤ ∫ u in u_hi..(Real.log r_out_ab - 5 / 2), Real.pi / (sliceAngleAt d.p D_ab u + 1 / l_ab) :=
        intervalIntegral.integral_nonneg hrout_log_ge fun u _ => div_nonneg Real.pi_pos.le (add_nonneg (sliceAngleAt_nonneg d.p D_ab u) (by positivity))
      linarith only [h1, h2]
    exact hmono_pt.trans hsub_int
  have hint_V₂_ge : (∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p V₂ u + 1 / l_use)) ≤
      ∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
        Real.pi / (sliceAngleAt d.p V₂ u + 1 / l₁₂) := by
    have hmono_pt : (∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p V₂ u + 1 / l_use)) ≤
        ∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p V₂ u + 1 / l₁₂) := by
      refine intervalIntegral.integral_mono_on (by linarith only [hulo_lt_uhi, c.hE_pos])
        (intervalIntegral_sliceAngleAt_integrable d.p hV₂_open hluse_pos _ _)
        (intervalIntegral_sliceAngleAt_integrable d.p hV₂_open (by linarith only [hl₁₂]) _ _) fun u _ => ?_
      refine div_le_div_of_nonneg_left Real.pi_pos.le (add_pos_of_nonneg_of_pos (sliceAngleAt_nonneg d.p V₂ u) (by positivity)) ?_
      exact add_le_add le_rfl (one_div_le_one_div_of_le hluse_pos (min_le_right _ _))
    have hsub_int : (∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p V₂ u + 1 / l₁₂)) ≤
        ∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
          Real.pi / (sliceAngleAt d.p V₂ u + 1 / l₁₂) := by
      have hint := intervalIntegral_sliceAngleAt_integrable d.p hV₂_open (by linarith only [hl₁₂])
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint (Real.log r₁ + 5 / 2) u_hi) (hint u_hi (Real.log r₂ - 5 / 2)),
        ← intervalIntegral.integral_add_adjacent_intervals (hint (Real.log r₁ + 5 / 2) u_lo) (hint u_lo u_hi)]
      have h1 : 0 ≤ ∫ u in (Real.log r₁ + 5 / 2)..u_lo, Real.pi / (sliceAngleAt d.p V₂ u + 1 / l₁₂) :=
        intervalIntegral.integral_nonneg (le_max_left _ _) fun u _ => div_nonneg Real.pi_pos.le (add_nonneg (sliceAngleAt_nonneg d.p V₂ u) (by positivity))
      have h2 : 0 ≤ ∫ u in u_hi..(Real.log r₂ - 5 / 2), Real.pi / (sliceAngleAt d.p V₂ u + 1 / l₁₂) :=
        intervalIntegral.integral_nonneg (min_le_left _ _) fun u _ => div_nonneg Real.pi_pos.le (add_nonneg (sliceAngleAt_nonneg d.p V₂ u) (by positivity))
      linarith only [h1, h2]
    exact hmono_pt.trans hsub_int
  have hcs_int : (2 - 2 / (Real.pi * l_use)) * (u_hi - u_lo) ≤
      (∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p W_img u + 1 / l_use)) +
      (∫ u in u_lo..u_hi, Real.pi / (sliceAngleAt d.p V₂ u + 1 / l_use)) := by
    rw [← intervalIntegral.integral_add
      (intervalIntegral_sliceAngleAt_integrable d.p c.hW_img_open hluse_pos _ _)
      (intervalIntegral_sliceAngleAt_integrable d.p hV₂_open hluse_pos _ _)]
    have hconst : (∫ _ in u_lo..u_hi, (2 - 2 / (Real.pi * l_use))) = (2 - 2 / (Real.pi * l_use)) * (u_hi - u_lo) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith only [hulo_lt_uhi, c.hE_pos]) intervalIntegrable_const
      ((intervalIntegral_sliceAngleAt_integrable d.p c.hW_img_open hluse_pos _ _).add
        (intervalIntegral_sliceAngleAt_integrable d.p hV₂_open hluse_pos _ _))
      (fun u _ => hcs_pt u)
  have hjb_ja_le : ((j_b - j_a : ℕ) : ℝ) * Real.log 2 ≤ u_hi - u_lo + 4 * E_err + 1000 * Real.sqrt (l * L_s) := by
    have hrat := dScale_ratio_log_bound d (by have := c.hK_le_good; omega) (by omega : j_a < j_b)
    rw [Real.log_div (dScale_pos d j_a).ne' (dScale_pos d j_b).ne'] at hrat
    have hlogjb : Real.log ((j_b : ℝ) + 2) ≤ L_s + 4 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (by omega : j_b ≤ c.j_bot) 2)).trans c.hlog_jbot2
    have hm_le : ((j_b - j_a + 1 : ℕ) : ℝ) ≤ 10 * l := by
      have h1 := (abs_le.mp hrat).1
      let m : ℝ := ((j_b - j_a : ℕ) : ℝ)
      have hcast : (((j_b - j_a + 1 : ℕ) : ℝ)) = m + 1 := by push_cast [m]; ring
      rw [hcast] at h1
      have ham := ts_am_gm (Nat.cast_nonneg (α := ℝ) (j_b - j_a))
        (Real.log_nonneg (show (1 : ℝ) ≤ (j_b : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) j_b]))
      have hlog_gap : Real.log (dScale d j_a) - Real.log (dScale d j_b) ≤ l := by
        have hRs_l : Real.log R - Real.log s = l := (Real.log_div (c.hs.trans c.hsR).ne' c.hs.ne').symm
        have hu1 : u_hi ≤ Real.log (dScale d c.j_top) - 2 * E_err := min_le_right _ _
        have hu2 : Real.log (dScale d c.j_bot) + 2 * E_err ≤ u_lo := le_max_right _ _
        have htop_hi : Real.log (dScale d c.j_top) ≤ Real.log R - 4 * E_err := c.hj_top_hi
        have hbot_lo : Real.log s + 5 * E_err - E_err / 100 ≤ Real.log (dScale d c.j_bot) := c.hj_bot_lo
        linarith only [hja_hi, hjb_lo, hu1, hu2, htop_hi, hbot_lo, hRs_l, hE_def, c.hLs_ge6]
      have hm_log2 : (1 / 2 : ℝ) * m ≤ m * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left c.hlog2_ge (Nat.cast_nonneg (α := ℝ) (j_b - j_a))
        linarith only [this]
      have h1000 : 1000 * E_err < l := c.h1000E_lt_l
      rw [hcast]
      linarith only [h1, ham, hlog_gap, hm_log2, hlogjb, h1000, hE_def, c.hLs_ge6]
    have hsq_le : 200 * Real.sqrt (((j_b - j_a + 1 : ℕ) : ℝ) * Real.log ((j_b : ℝ) + 2)) ≤ 1000 * Real.sqrt (l * L_s) := by
      have h1 : ((j_b - j_a + 1 : ℕ) : ℝ) * Real.log ((j_b : ℝ) + 2) ≤ 25 * (l * L_s) := by
        have h2 : Real.log ((j_b : ℝ) + 2) ≤ 2 * L_s := by linarith only [hlogjb, c.hLs_ge6]
        have hl_nn : 0 ≤ l := by linarith only [c.hl]
        have hL_nn : 0 ≤ L_s := by linarith only [c.hLs_ge6]
        calc ((j_b - j_a + 1 : ℕ) : ℝ) * Real.log ((j_b : ℝ) + 2)
            ≤ (10 * l) * (2 * L_s) := mul_le_mul hm_le h2 (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j_b])) (by linarith only [hl_nn])
          _ = 20 * (l * L_s) := by ring
          _ ≤ 25 * (l * L_s) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hl_nn hL_nn)
      calc 200 * Real.sqrt (((j_b - j_a + 1 : ℕ) : ℝ) * Real.log ((j_b : ℝ) + 2))
          ≤ 200 * Real.sqrt (25 * (l * L_s)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by norm_num)
        _ = 200 * (5 * Real.sqrt (l * L_s)) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by norm_num]
        _ = 1000 * Real.sqrt (l * L_s) := by ring
    linarith only [(abs_le.mp hrat).1, hsq_le, hja_hi, hjb_lo, c.hE_pos]
  have hbeta_diff : (Real.pi / (Real.pi - 4 * ε) - 1) * (((j_b - j_a : ℕ) : ℝ) * Real.log 2) ≤ 1 := by
    have hden : 2 ≤ Real.pi - 4 * ε := by linarith [Real.pi_gt_three, c.hε8]
    have h1 : Real.pi / (Real.pi - 4 * ε) - 1 = 4 * ε / (Real.pi - 4 * ε) := by
      field_simp [(show Real.pi - 4 * ε ≠ 0 by linarith only [hden])]; ring
    have h2 : 4 * ε / (Real.pi - 4 * ε) ≤ 2 * ε := by
      rw [div_le_iff₀ (by linarith only [hden])]
      have := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * ε by linarith only [c.hε0])
      linarith only [this]
    have h3 : ε ≤ 1 / (8 * ((c.j_bot - c.j_top : ℕ) : ℝ) + 8) := min_le_right _ _
    have h4 : ((j_b - j_a : ℕ) : ℝ) ≤ ((c.j_bot - c.j_top : ℕ) : ℝ) := by exact_mod_cast (by omega : j_b - j_a ≤ c.j_bot - c.j_top)
    have h5 : 2 * ε * ((j_b - j_a : ℕ) : ℝ) ≤ 1 := by
      calc 2 * ε * ((j_b - j_a : ℕ) : ℝ)
          ≤ 2 * (1 / (8 * ((c.j_bot - c.j_top : ℕ) : ℝ) + 8)) * ((c.j_bot - c.j_top : ℕ) : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two) h4 (Nat.cast_nonneg _) (by positivity)
        _ ≤ 1 := by rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (c.j_bot - c.j_top)]
    calc (Real.pi / (Real.pi - 4 * ε) - 1) * (((j_b - j_a : ℕ) : ℝ) * Real.log 2)
        ≤ (2 * ε) * (((j_b - j_a : ℕ) : ℝ) * 1) :=
          mul_le_mul (by linarith only [h1, h2]) (mul_le_mul_of_nonneg_left c.hlog2_le (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ ≤ 1 := by linarith only [h5]
  have hlog4096_lab : Real.log (4096 * l_ab) ≤ 100 + 2 * Real.sqrt (l * L_s) := by
    have hlab_le : l_ab ≤ 2 * l := by
      dsimp [l_ab]; rw [Real.log_div hrout_pos.ne' hrin_pos.ne']
      have hrin_ge : Real.log (dScale d j_b) ≤ Real.log r_in_ab := by
        have h1 : (1 : ℝ) ≤ Real.exp (80000 * Real.log ((j_b : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) :=
          Real.one_le_exp (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j_b]))) (by positivity))
        have h2 : (1 : ℝ) ≤ (Real.pi / ε) ^ 15 := one_le_pow₀ ((one_le_div c.hε0).mpr (by linarith [Real.pi_gt_three, c.hε8]))
        have hprod1 : (1 : ℝ) ≤ 2 * (Real.exp (80000 * Real.log ((j_b : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) * (Real.pi / ε) ^ 15) := by
          have := one_le_mul_of_one_le_of_one_le h1 h2; linarith only [this]
        have hle_rin : dScale d j_b ≤ r_in_ab := by
          calc dScale d j_b = 1 * dScale d j_b := (one_mul _).symm
            _ ≤ (2 * (Real.exp (80000 * Real.log ((j_b : ℝ) + 2) + 4 * (10 : ℝ) ^ 13) * (Real.pi / ε) ^ 15)) * dScale d j_b :=
                mul_le_mul_of_nonneg_right hprod1 (dScale_pos d j_b).le
            _ = r_in_ab := by dsimp [r_in_ab]; ring
        exact Real.log_le_log (dScale_pos d j_b) hle_rin
      have hlogR_s : Real.log R - Real.log s = l := (Real.log_div (c.hs.trans c.hsR).ne' c.hs.ne').symm
      have hu1 : u_hi ≤ Real.log r₂ - 5 / 2 := min_le_left _ _
      have hu2 : Real.log r₁ + 5 / 2 ≤ u_lo := le_max_left _ _
      have h1000 : 1000 * E_err < l := c.h1000E_lt_l
      linarith only [hax_bd.2, hrin_ge, hja_hi, hjb_lo, hu1, hu2, hlogr₁_ge, hlogr₂_le, hlogR_s, h1000, c.hE_pos]
    have hlogl : Real.log (2 * l) ≤ 2 * Real.sqrt (l * L_s) := by
      have h1 : Real.log (Real.sqrt (2 * l)) ≤ Real.sqrt (2 * l) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith only [c.hl]))
      have h2 : Real.log (2 * l) = 2 * Real.log (Real.sqrt (2 * l)) := by
        rw [Real.log_sqrt (by linarith only [c.hl])]; ring
      have h3 : Real.sqrt (2 * l) ≤ Real.sqrt (l * L_s) := Real.sqrt_le_sqrt (by
        have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ L_s by linarith only [c.hLs_ge6]) (show (0 : ℝ) ≤ l by linarith only [c.hl])
        linarith only [this])
      linarith only [h1, h2, h3]
    have hlog4096 : Real.log 4096 ≤ 100 := log_le_nat_of_lt_two_pow (by norm_num) (k := 13) (by norm_num) |>.trans (by norm_num)
    calc Real.log (4096 * l_ab) ≤ Real.log (4096 * (2 * l)) := Real.log_le_log (by linarith only [hlab_ge10]) (by linarith only [hlab_le])
      _ = Real.log 4096 + Real.log (2 * l) := Real.log_mul (by norm_num) (by linarith only [c.hl])
      _ ≤ 100 + 2 * Real.sqrt (l * L_s) := by linarith only [hlog4096, hlogl]
  have hcs_lhs : 2 * (u_hi - u_lo) - 1 ≤ (2 - 2 / (Real.pi * l_use)) * (u_hi - u_lo) := by
    have h1 : (2 / (Real.pi * l_use)) * (u_hi - u_lo) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      have h2pi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have := mul_le_mul h2pi hluse_ge (by linarith only [hulo_lt_uhi, c.hE_pos]) Real.pi_pos.le
      linarith only [this]
    linarith only [h1]
  have hlink1_bound : (Real.pi / (Real.pi - 4 * ε)) * ((j_b - j_a : ℕ) : ℝ) * Real.log 2 + Real.log (4096 * l_ab) ≤
      u_hi - u_lo + 4 * E_err + 1002 * Real.sqrt (l * L_s) + 101 := by
    have heq : (Real.pi / (Real.pi - 4 * ε)) * ((j_b - j_a : ℕ) : ℝ) * Real.log 2 =
        ((j_b - j_a : ℕ) : ℝ) * Real.log 2 +
          (Real.pi / (Real.pi - 4 * ε) - 1) * (((j_b - j_a : ℕ) : ℝ) * Real.log 2) := by ring
    linarith only [heq, hjb_ja_le, hbeta_diff, hlog4096_lab]
  have hlink1' : (∫ u in (Real.log r_in_ab + 5 / 2)..(Real.log r_out_ab - 5 / 2),
        Real.pi / (sliceAngleAt d.p D_ab u + 1 / l_ab)) ≤
      (Real.pi / (Real.pi - 4 * ε)) * ((j_b - j_a : ℕ) : ℝ) * Real.log 2 + Real.log (4096 * l_ab) := hlink1
  have hsq1000 : (1000 : ℝ) ≤ Real.sqrt (l * L_s) := c.hsq_1000
  change l₁₂ - 40 * E_err - 2000 * Real.sqrt (l * L_s) ≤
    ∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2), Real.pi / (sliceAngleAt d.p V₂ u + 1 / l₁₂)
  linarith only [hcs_lhs, hcs_int, hint_W_le_link1, hint_V₂_ge, hlink1', hlink1_bound, hulen_ge, hsq1000, hE_def, c.hLs_ge6]

/-- Shared exponential post-processing for `threeStage_carl_out` and `threeStage_carl_in`. -/
private lemma threeStage_carl_combine {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S)
    {x : ℂ} {d : MakarovSliceData S x} {s R : ℝ} (c : ThreeStageCtx S x d s R)
    {r₁ r₂ : ℝ} (hr₁_ge : 9 * s ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂_le : r₂ ≤ R / 4)
    (hl₁₂ : 10 ≤ Real.log (r₂ / r₁)) {val : ℝ}
    (h1 : val ≤ 4096 * Real.log (r₂ / r₁) * Real.exp (-∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
      Real.pi / (sliceAngleAt d.p ({w : ℂ | r₁ < dist w d.p ∧ dist w d.p < r₂} \ tsK S d c.j_top c.j_bot) u + 1 / Real.log (r₂ / r₁)))) :
    val ≤ Real.exp (-Real.log (r₂ / r₁) + 45 * tsE s + 2500 * Real.sqrt (tsL s R * tsLs s)) := by
  have hr₁_pos : 0 < r₁ := by linarith only [hr₁_ge, c.hs]
  have h2 := threeStage_comp_carleman_lb hB hS_comp hS_conn c hr₁_ge hr₁₂ hr₂_le hl₁₂
  have hl₁₂_le : Real.log (r₂ / r₁) ≤ tsL s R :=
    Real.log_le_log (div_pos (hr₁_pos.trans hr₁₂) hr₁_pos) (div_le_div₀ (by linarith only [hr₂_le, c.hs, c.hsR]) (by linarith only [hr₂_le, c.hs, c.hsR]) c.hs (by linarith only [hr₁_ge, c.hs]))
  have hlog4096 : Real.log (4096 * Real.log (r₂ / r₁)) ≤ 100 + 2 * Real.sqrt (tsL s R * tsLs s) := by
    have hlogl : Real.log (tsL s R) ≤ 2 * Real.sqrt (tsL s R * tsLs s) := by
      have ha : Real.log (Real.sqrt (tsL s R)) ≤ Real.sqrt (tsL s R) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith [c.hl]))
      have hb : Real.log (tsL s R) = 2 * Real.log (Real.sqrt (tsL s R)) := by rw [Real.log_sqrt (by linarith [c.hl])]; ring
      have hc : Real.sqrt (tsL s R) ≤ Real.sqrt (tsL s R * tsLs s) := Real.sqrt_le_sqrt (by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ tsLs s by linarith [c.hLs_ge6]) (show (0 : ℝ) ≤ tsL s R by linarith [c.hl])
        linarith only [this])
      linarith only [ha, hb, hc]
    have hlog4096' : Real.log 4096 ≤ 100 := (log_le_nat_of_lt_two_pow (by norm_num) (k := 13) (by norm_num)).trans (by norm_num)
    calc Real.log (4096 * Real.log (r₂ / r₁)) ≤ Real.log (4096 * tsL s R) := Real.log_le_log (by linarith only [hl₁₂]) (by linarith only [hl₁₂_le])
      _ = Real.log 4096 + Real.log (tsL s R) := Real.log_mul (by norm_num) (by linarith only [c.hl])
      _ ≤ 100 + 2 * Real.sqrt (tsL s R * tsLs s) := by linarith only [hlog4096', hlogl]
  have hmul : 4096 * Real.log (r₂ / r₁) * Real.exp (-∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
        Real.pi / (sliceAngleAt d.p ({w : ℂ | r₁ < dist w d.p ∧ dist w d.p < r₂} \ tsK S d c.j_top c.j_bot) u + 1 / Real.log (r₂ / r₁))) =
      Real.exp (Real.log (4096 * Real.log (r₂ / r₁)) + (-∫ u in (Real.log r₁ + 5 / 2)..(Real.log r₂ - 5 / 2),
        Real.pi / (sliceAngleAt d.p ({w : ℂ | r₁ < dist w d.p ∧ dist w d.p < r₂} \ tsK S d c.j_top c.j_bot) u + 1 / Real.log (r₂ / r₁)))) := by
    rw [Real.exp_add, Real.exp_log (by linarith only [hl₁₂])]
  exact h1.trans (hmul.le.trans (Real.exp_le_exp.mpr (by linarith only [h2, hlog4096, c.hsq_1000, c.hE_pos])))

lemma threeStage_carl_out {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S)
    {x : ℂ} {d : MakarovSliceData S x} {s R : ℝ} (c : ThreeStageCtx S x d s R)
    {r₁ r₂ : ℝ} (hr₁_ge : 9 * s ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂_le : r₂ ≤ R / 4)
    {K : Set ℂ} (hK_cl : IsClosed K) (hS_K : S ⊆ K)
    (hset_eq : {w : ℂ | r₁ < dist w d.p ∧ dist w d.p < r₂} \ K =
      {w : ℂ | r₁ < dist w d.p ∧ dist w d.p < r₂} \ tsK S d c.j_top c.j_bot)
    {z : ℂ} (hz : dist z d.p ≤ r₁) :
    (P.prod P).real {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ r₂ ≤ dist (Y z f t) d.p ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y z f u ∉ K} ≤
      Real.exp (-Real.log (r₂ / r₁) + 45 * tsE s + 2500 * Real.sqrt (tsL s R * tsLs s)) := by
  by_cases hl₁₂ : 10 ≤ Real.log (r₂ / r₁)
  · have hr₁_pos : 0 < r₁ := by linarith only [hr₁_ge, c.hs]
    have hS_in : (S ∩ Metric.closedBall d.p r₁).Nonempty := ⟨d.p, d.hp_S, Metric.mem_closedBall_self hr₁_pos.le⟩
    have hS_out : (S ∩ (Metric.ball d.p r₂)ᶜ).Nonempty :=
      ⟨c.y_far, c.hy_farS, by simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt]; linarith only [hr₂_le, c.hR_le_diam, c.hy_far_dist, c.hs, c.hsR]⟩
    have h1 := annulus_outward_crossing_carleman_scaled hB hr₁_pos hr₁₂ hl₁₂ hS_conn hS_in hS_out hK_cl hS_K hz
    rw [hset_eq] at h1
    exact threeStage_carl_combine hB hS_comp hS_conn c hr₁_ge hr₁₂ hr₂_le hl₁₂ h1
  · push Not at hl₁₂
    exact probReal_le_one.trans (Real.one_le_exp (by linarith only [hl₁₂, c.hE_pos, c.hsq_1000]))

lemma threeStage_carl_in {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S)
    {x : ℂ} {d : MakarovSliceData S x} {s R : ℝ} (c : ThreeStageCtx S x d s R)
    {r₁ r₂ : ℝ} (hr₁_ge : 9 * s ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂_le : r₂ ≤ R / 4)
    {K : Set ℂ} (hK_cl : IsClosed K) (hS_K : S ⊆ K)
    (hset_eq : {w : ℂ | r₁ < dist w d.p ∧ dist w d.p < r₂} \ K =
      {w : ℂ | r₁ < dist w d.p ∧ dist w d.p < r₂} \ tsK S d c.j_top c.j_bot)
    {z : ℂ} (hz : r₂ ≤ dist z d.p) :
    (P.prod P).real {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ dist (Y z f t) d.p ≤ r₁ ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y z f u ∉ K} ≤
      Real.exp (-Real.log (r₂ / r₁) + 45 * tsE s + 2500 * Real.sqrt (tsL s R * tsLs s)) := by
  by_cases hl₁₂ : 10 ≤ Real.log (r₂ / r₁)
  · have hr₁_pos : 0 < r₁ := by linarith only [hr₁_ge, c.hs]
    have hS_in : (S ∩ Metric.closedBall d.p r₁).Nonempty := ⟨d.p, d.hp_S, Metric.mem_closedBall_self hr₁_pos.le⟩
    have hS_out : (S ∩ (Metric.ball d.p r₂)ᶜ).Nonempty :=
      ⟨c.y_far, c.hy_farS, by simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt]; linarith only [hr₂_le, c.hR_le_diam, c.hy_far_dist, c.hs, c.hsR]⟩
    have h1 := annulus_inward_crossing_carleman_scaled hB hr₁_pos hr₁₂ hl₁₂ hS_conn hS_in hS_out hK_cl hS_K hz
    rw [hset_eq] at h1
    exact threeStage_carl_combine hB hS_comp hS_conn c hr₁_ge hr₁₂ hr₂_le hl₁₂ h1
  · push Not at hl₁₂
    exact probReal_le_one.trans (Real.one_le_exp (by linarith only [hl₁₂, c.hE_pos, c.hsq_1000]))


end

end Conjectures.BrownianBuriedPoints.LandingThreeStage
