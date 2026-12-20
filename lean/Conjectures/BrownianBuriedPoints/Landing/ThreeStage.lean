import Conjectures.BrownianBuriedPoints.Landing.ThreeStageCore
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

/-- Packaged Step 3–4 compact slices, open thickenings, radii envelopes, and Stage 2 / union bounds. -/
private structure ThreeStageSlices {S : Set ℂ} {x : ℂ} {d : MakarovSliceData S x} {s R : ℝ}
    (c : ThreeStageCtx S x d s R) where
  Kslice : ℕ → Set ℂ
  hKslice_comp : ∀ j : ℕ, IsCompact (Kslice j)
  hcl_union : closure (d.Φ '' stolzCone c.j_top c.j_bot (tsEps c.j_top c.j_bot)) =
    ⋃ j ∈ Finset.Ico c.j_top c.j_bot, Kslice j
  r_lo : ℕ → ℝ
  r_hi : ℕ → ℝ
  hr_lo_def : ∀ j, r_lo j = Real.exp (Real.log (dScale d j) - 2 * tsE s)
  hr_hi_def : ∀ j, r_hi j = Real.exp (Real.log (dScale d j) + 2 * tsE s)
  hKslice_radii : ∀ j ∈ Finset.Ico c.j_top c.j_bot, ∀ w ∈ Kslice j, r_lo j < dist w d.p ∧ dist w d.p < r_hi j
  hKslice_hi_all : ∀ j ∈ Finset.Ico c.j_top c.j_bot, ∀ j' ∈ Finset.Ico j c.j_bot, ∀ w ∈ Kslice j', dist w d.p ≤ r_hi j
  hKslice_lo_all : ∀ j ∈ Finset.Ico c.j_top c.j_bot, ∀ j' ∈ Finset.Ico c.j_top (j + 1), ∀ w ∈ Kslice j', r_lo j ≤ dist w d.p
  hr_range : ∀ j ∈ Finset.Ico c.j_top c.j_bot, 10 * s < r_lo j ∧ r_hi j < R / 9
  G : (j : ℕ) → j ∈ Finset.Ico c.j_top c.j_bot → Set ℂ
  hG_open : ∀ j (hj : j ∈ Finset.Ico c.j_top c.j_bot), IsOpen (G j hj)
  hK_sub_G : ∀ j (hj : j ∈ Finset.Ico c.j_top c.j_bot), Kslice j ⊆ G j hj
  hG_sub_Ω : ∀ j (hj : j ∈ Finset.Ico c.j_top c.j_bot), G j hj ⊆ connectedComponentIn Sᶜ x
  hG_far : ∀ j (hj : j ∈ Finset.Ico c.j_top c.j_bot), ∃ d_S > 0, ∀ w ∈ G j hj, d_S ≤ Metric.infDist w S
  hG_rad : ∀ j (hj : j ∈ Finset.Ico c.j_top c.j_bot), ∀ w ∈ G j hj, r_lo j < dist w d.p ∧ dist w d.p < r_hi j
  hG_uhp : ∀ j (hj : j ∈ Finset.Ico c.j_top c.j_bot), ∀ w ∈ G j hj,
    (2 : ℝ)⁻¹ ^ (j + 2) < ‖d.Φ_inv w‖ ∧ ‖d.Φ_inv w‖ < (2 : ℝ)⁻¹ ^ (j - 1)
  hstage2_exp_bound : ∀ j_a j_b : ℕ, c.j_top ≤ j_a → j_a ≤ j_b → j_b < c.j_bot →
    (16 : ℝ) * (2 : ℝ)⁻¹ ^ (j_b - j_a) ≤
      Real.exp (Real.log (dScale d j_b) - Real.log (dScale d j_a) + 1000 * Real.sqrt (tsL s R * tsLs s) + 4)
  hexp_le_D : (1 + ((Finset.Ico c.j_top c.j_bot).card : ℝ) ^ 2) *
    Real.exp (-tsL s R + 110 * tsE s + 7000 * Real.sqrt (tsL s R * tsLs s)) ≤ landingBound C_threeStage s R

/-- **Step 3–4 Builder:** constructs `ThreeStageSlices` from `ThreeStageCtx`. -/
private lemma build_threeStageSlices
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S)
    {x : ℂ} {d : MakarovSliceData S x} {s R : ℝ} (c : ThreeStageCtx S x d s R) :
    Nonempty (ThreeStageSlices c) := by
  let l := tsL s R
  let L_s := tsLs s
  let E_err := tsE s
  let ε := tsEps c.j_top c.j_bot
  have hE_def : E_err = 200000 * L_s + 10 * (10 : ℝ) ^ 13 := rfl
  let W_wide : Set ℂ := stolzCone c.j_top c.j_bot ε
  let slicePre : ℕ → Set ℂ := fun j =>
    {z ∈ closure W_wide | (2 : ℝ)⁻¹ ^ (j + 1) ≤ ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ)⁻¹ ^ j}
  let Kslice : ℕ → Set ℂ := fun j => d.Φ '' slicePre j
  have hKslice_comp : ∀ j : ℕ, IsCompact (Kslice j) := fun j => by
    have hcl : IsClosed (slicePre j) :=
      isClosed_closure.inter ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    exact (c.hclW_comp.of_isClosed_subset hcl (fun _ h => h.1)).image_of_continuousOn
      (d.hΦ_holo.continuousOn.mono (fun _ h => c.hW_sub_dom h.1))
  have hcl_union : closure (d.Φ '' W_wide) = ⋃ j ∈ Finset.Ico c.j_top c.j_bot, Kslice j := by
    rw [c.hcl_img_eq]
    ext w; simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_Ico, Kslice, slicePre, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hcl := closure_stolzCone_subset c.j_top c.j_bot ε hz
      have hex : ∃ j : ℕ, c.j_top ≤ j ∧ j < c.j_bot ∧ (2 : ℝ)⁻¹ ^ (j + 1) ≤ ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ)⁻¹ ^ j := by
        have hex0 : ∃ j : ℕ, c.j_top ≤ j ∧ j < c.j_bot ∧ (2 : ℝ)⁻¹ ^ (j + 1) ≤ ‖z‖ := by
          refine ⟨c.j_bot - 1, by have := c.hj_top_lt_bot; omega, by have := c.hj_top_lt_bot; omega, ?_⟩
          rw [Nat.sub_add_cancel (by have := c.hj_top_lt_bot; omega)]; exact hcl.1
        classical
        let j := Nat.find hex0
        have hj := Nat.find_spec hex0
        refine ⟨j, hj.1, hj.2.1, hj.2.2, ?_⟩
        rcases eq_or_lt_of_le hj.1 with heq | hgt
        · dsimp only [j]; rw [← heq]; exact hcl.2.1
        · by_contra hnot; push Not at hnot
          exact Nat.find_min hex0 (Nat.sub_lt (by omega) zero_lt_one)
            ⟨by omega, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hnot.le⟩
      rcases hex with ⟨j, hjt, hjb, hlo, hhi⟩
      exact ⟨j, ⟨hjt, hjb⟩, z, ⟨hz, hlo, hhi⟩, rfl⟩
    · rintro ⟨j, _, z, ⟨hz, _, _⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  let r_lo : ℕ → ℝ := fun j => Real.exp (Real.log (dScale d j) - 2 * E_err)
  let r_hi : ℕ → ℝ := fun j => Real.exp (Real.log (dScale d j) + 2 * E_err)
  have hKslice_radii : ∀ j ∈ Finset.Ico c.j_top c.j_bot, ∀ w ∈ Kslice j,
      r_lo j < dist w d.p ∧ dist w d.p < r_hi j := by
    rintro j hj _ ⟨z, ⟨hz_cl, hz_lo, hz_hi⟩, rfl⟩
    have hj_mem := Finset.mem_Ico.mp hj
    have hz_uhp : z ∈ uhp := (c.hW_sub_dom hz_cl).1
    have hz_ang := (closure_stolzCone_subset c.j_top c.j_bot ε hz_cl).2.2
    have hbd := c.hslice_log_bounds j hj_mem.1 hj_mem.2.le z hz_uhp hz_lo hz_hi hz_ang
    rw [dist_eq_norm]
    have hnorm_pos : 0 < ‖d.Φ z - d.p‖ := by
      have h1 : Real.exp (-20) * (ε / Real.pi) ^ 16 * dScale d j ≤ ‖d.Φ z - d.p‖ :=
        d.hΦ_dist_lo ε c.hε0 (by linarith only [c.hε8]) j (by have := c.hK_loc_le_good; have := c.hj_top_ge; omega)
          z hz_uhp hz_lo hz_hi hz_ang
      exact lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) (pow_pos (div_pos c.hε0 Real.pi_pos) 16)) (dScale_pos d j)) h1
    constructor
    · rw [← Real.exp_log hnorm_pos]; exact Real.exp_lt_exp.mpr (by linarith only [hbd.1, c.hE_pos])
    · rw [← Real.exp_log hnorm_pos]; exact Real.exp_lt_exp.mpr (by linarith only [hbd.2, c.hE_pos])
  have hKslice_hi_all : ∀ j ∈ Finset.Ico c.j_top c.j_bot, ∀ j' ∈ Finset.Ico j c.j_bot, ∀ w ∈ Kslice j',
      dist w d.p ≤ r_hi j := by
    intro j hj j' hj' w hw
    have hj_mem := Finset.mem_Ico.mp hj
    have hj'_mem := Finset.mem_Ico.mp hj'
    have hdef := dScale_monotone_defect d (by have := c.hK_le_good; have := c.hj_top_ge; omega) hj'_mem.1
    have hlogj' : Real.log ((j' : ℝ) + 2) ≤ L_s + 4 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hj'_mem.2.le 2)).trans c.hlog_jbot2
    rcases hw with ⟨z, ⟨hz_cl, hz_lo, hz_hi⟩, rfl⟩
    have hbd := c.hslice_log_bounds j' (hj_mem.1.trans hj'_mem.1) hj'_mem.2.le z (c.hW_sub_dom hz_cl).1 hz_lo hz_hi
      (closure_stolzCone_subset c.j_top c.j_bot ε hz_cl).2.2
    rw [dist_eq_norm]
    have hnorm_pos : 0 < ‖d.Φ z - d.p‖ := by
      have h1 : Real.exp (-20) * (ε / Real.pi) ^ 16 * dScale d j' ≤ ‖d.Φ z - d.p‖ :=
        d.hΦ_dist_lo ε c.hε0 (by linarith only [c.hε8]) j' (by have := c.hK_loc_le_good; have := c.hj_top_ge; omega)
          z (c.hW_sub_dom hz_cl).1 hz_lo hz_hi (closure_stolzCone_subset c.j_top c.j_bot ε hz_cl).2.2
      exact lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) (pow_pos (div_pos c.hε0 Real.pi_pos) 16)) (dScale_pos d j')) h1
    rw [← Real.exp_log hnorm_pos]
    apply Real.exp_le_exp.mpr; linarith only [hbd.2, hdef, hlogj', hE_def, c.hLs_ge6]
  have hKslice_lo_all : ∀ j ∈ Finset.Ico c.j_top c.j_bot, ∀ j' ∈ Finset.Ico c.j_top (j + 1), ∀ w ∈ Kslice j',
      r_lo j ≤ dist w d.p := by
    intro j hj j' hj' w hw
    have hj_mem := Finset.mem_Ico.mp hj
    have hj'_mem := Finset.mem_Ico.mp hj'
    have hdef := dScale_monotone_defect d (by have := c.hK_le_good; have := c.hj_top_ge; omega) (by omega : j' ≤ j)
    have hlogj : Real.log ((j : ℝ) + 2) ≤ L_s + 4 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hj_mem.2.le 2)).trans c.hlog_jbot2
    rcases hw with ⟨z, ⟨hz_cl, hz_lo, hz_hi⟩, rfl⟩
    have hbd := c.hslice_log_bounds j' hj'_mem.1 (by omega) z (c.hW_sub_dom hz_cl).1 hz_lo hz_hi
      (closure_stolzCone_subset c.j_top c.j_bot ε hz_cl).2.2
    rw [dist_eq_norm]
    have hnorm_pos : 0 < ‖d.Φ z - d.p‖ := by
      have h1 : Real.exp (-20) * (ε / Real.pi) ^ 16 * dScale d j' ≤ ‖d.Φ z - d.p‖ :=
        d.hΦ_dist_lo ε c.hε0 (by linarith only [c.hε8]) j' (by have := c.hK_loc_le_good; have := c.hj_top_ge; omega)
          z (c.hW_sub_dom hz_cl).1 hz_lo hz_hi (closure_stolzCone_subset c.j_top c.j_bot ε hz_cl).2.2
      exact lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) (pow_pos (div_pos c.hε0 Real.pi_pos) 16)) (dScale_pos d j')) h1
    rw [← Real.exp_log hnorm_pos]
    apply Real.exp_le_exp.mpr; linarith only [hbd.1, hdef, hlogj, hE_def, c.hLs_ge6]
  have hr_range : ∀ j ∈ Finset.Ico c.j_top c.j_bot, 10 * s < r_lo j ∧ r_hi j < R / 9 := by
    intro j hj
    have hj_mem := Finset.mem_Ico.mp hj
    have hdef1 := dScale_monotone_defect d (by have := c.hK_le_good; have := c.hj_top_ge; omega) hj_mem.1
    have hdef2 := dScale_monotone_defect d (by have := c.hK_le_good; have := c.hj_bot_ge; omega) hj_mem.2.le
    have hlogj : Real.log ((j : ℝ) + 2) ≤ L_s + 4 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hj_mem.2.le 2)).trans c.hlog_jbot2
    have hlog10 : Real.log 10 ≤ 4 := log_le_nat_of_lt_two_pow (by norm_num) (k := 4) (by norm_num)
    have hlog9_le : Real.log 9 ≤ 4 := (Real.log_le_log (by norm_num) (by norm_num : (9 : ℝ) ≤ 10)).trans hlog10
    constructor
    · rw [← Real.exp_log (by linarith [c.hs] : (0 : ℝ) < 10 * s)]
      apply Real.exp_lt_exp.mpr; rw [Real.log_mul (by norm_num) c.hs.ne']
      linarith only [hdef2, c.hlog_jbot2, c.hj_bot_lo, hlog10, hE_def, c.hLs_ge6]
    · rw [← Real.exp_log (by linarith [c.hs, c.hsR] : (0 : ℝ) < R / 9)]
      apply Real.exp_lt_exp.mpr; rw [Real.log_div (c.hs.trans c.hsR).ne' (by norm_num)]
      linarith only [hdef1, hlogj, c.hj_top_hi, hlog9_le, hE_def, c.hLs_ge6]
  have hΩ_open : IsOpen (connectedComponentIn Sᶜ x) := hS_comp.isClosed.isOpen_compl.connectedComponentIn
  have hG_exists : ∀ j ∈ Finset.Ico c.j_top c.j_bot, ∃ G : Set ℂ, IsOpen G ∧ Kslice j ⊆ G ∧
      G ⊆ connectedComponentIn Sᶜ x ∧ (∃ d_S > 0, ∀ w ∈ G, d_S ≤ Metric.infDist w S) ∧
      (∀ w ∈ G, r_lo j < dist w d.p ∧ dist w d.p < r_hi j) ∧
      (∀ w ∈ G, (2 : ℝ)⁻¹ ^ (j + 2) < ‖d.Φ_inv w‖ ∧ ‖d.Φ_inv w‖ < (2 : ℝ)⁻¹ ^ (j - 1)) := by
    intro j hj
    have hj_mem := Finset.mem_Ico.mp hj
    let U_j : Set ℂ := connectedComponentIn Sᶜ x ∩
      {w : ℂ | r_lo j < dist w d.p ∧ dist w d.p < r_hi j} ∩
      d.Φ_inv ⁻¹' {z : ℂ | (2 : ℝ)⁻¹ ^ (j + 2) < ‖z‖ ∧ ‖z‖ < (2 : ℝ)⁻¹ ^ (j - 1)}
    have hUj_open : IsOpen U_j := by
      have h1 : IsOpen (connectedComponentIn Sᶜ x ∩ {w : ℂ | r_lo j < dist w d.p ∧ dist w d.p < r_hi j}) :=
        hΩ_open.inter ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
          (isOpen_lt (continuous_id.dist continuous_const) continuous_const))
      have h2 : IsOpen {z : ℂ | (2 : ℝ)⁻¹ ^ (j + 2) < ‖z‖ ∧ ‖z‖ < (2 : ℝ)⁻¹ ^ (j - 1)} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      exact isOpen_iff_mem_nhds.mpr fun w hw =>
        Filter.inter_mem (h1.mem_nhds hw.1)
          ((d.hΦ_inv_cont.continuousAt (hΩ_open.mem_nhds hw.1.1)).preimage_mem_nhds (h2.mem_nhds hw.2))
    have hK_sub_Uj : Kslice j ⊆ U_j := by
      rintro _ ⟨z, ⟨hz_cl, hz_lo, hz_hi⟩, rfl⟩
      refine ⟨⟨d.hΦ_bij.mapsTo (c.hW_sub_dom hz_cl), hKslice_radii j hj _ ⟨z, ⟨hz_cl, hz_lo, hz_hi⟩, rfl⟩⟩, ?_⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, d.hΦ_left z (c.hW_sub_dom hz_cl)]
      refine ⟨(pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (j + 1))).trans_le hz_lo,
        hz_hi.trans_lt (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by have := c.hj_top_ge; omega : j - 1 < j))⟩
    obtain ⟨η, hη_pos, hη_sub⟩ : ∃ η > 0, Metric.thickening η (Kslice j) ⊆ U_j := by
      by_cases hUc : U_jᶜ.Nonempty
      · exact (hKslice_comp j).exists_thickening_subset_open hUj_open hK_sub_Uj
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
        exact ⟨1, zero_lt_one, hUc.symm ▸ Set.subset_univ _⟩
    refine ⟨Metric.thickening (η / 2) (Kslice j), Metric.isOpen_thickening,
      Metric.self_subset_thickening (half_pos hη_pos) _,
      fun w hw => (hη_sub (Metric.thickening_mono (show η / 2 ≤ η by linarith only [hη_pos]) (Kslice j) hw)).1.1,
      ⟨η / 2, half_pos hη_pos, fun w hw => ?_⟩,
      fun w hw => (hη_sub (Metric.thickening_mono (show η / 2 ≤ η by linarith only [hη_pos]) (Kslice j) hw)).1.2,
      fun w hw => (hη_sub (Metric.thickening_mono (show η / 2 ≤ η by linarith only [hη_pos]) (Kslice j) hw)).2⟩
    refine (Metric.le_infDist hS_conn.nonempty).mpr fun q hqS => ?_
    by_contra hlt; push Not at hlt
    rcases Metric.mem_thickening_iff.mp hw with ⟨u, huK, hwu⟩
    have hqu : dist q u < η := (dist_triangle q w u).trans_lt (by rw [dist_comm w q] at hlt; linarith)
    have hq_Uj := hη_sub (Metric.mem_thickening_iff.mpr ⟨u, huK, hqu⟩)
    exact connectedComponentIn_subset Sᶜ x hq_Uj.1.1 hqS
  choose G hG_open hK_sub_G hG_sub_Ω hG_far hG_rad hG_uhp using hG_exists
  have hstage2_exp_bound : ∀ j_a j_b : ℕ, c.j_top ≤ j_a → j_a ≤ j_b → j_b < c.j_bot →
      (16 : ℝ) * (2 : ℝ)⁻¹ ^ (j_b - j_a) ≤
        Real.exp (Real.log (dScale d j_b) - Real.log (dScale d j_a) + 1000 * Real.sqrt (l * L_s) + 4) := by
    intro j_a j_b hjt hab hjb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp only [Nat.sub_self, pow_zero, mul_one, sub_self, zero_add]
      have h16 : (16 : ℝ) ≤ Real.exp 4 := by
        have he : (2.69 : ℝ) < Real.exp 1 := exp_one_gt_269
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [he]) 4
      exact h16.trans (Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg (l * L_s)]))
    · have hrat := dScale_ratio_log_bound d (by have := c.hK_le_good; have := c.hj_top_ge; omega) hlt
      rw [Real.log_div (dScale_pos d j_a).ne' (dScale_pos d j_b).ne'] at hrat
      have hlogjb : Real.log ((j_b : ℝ) + 2) ≤ L_s + 4 :=
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hjb.le 2)).trans c.hlog_jbot2
      have hm_le : ((j_b - j_a + 1 : ℕ) : ℝ) ≤ 10 * l := by
        have h1 := (abs_le.mp hrat).1
        let m : ℝ := ((j_b - j_a : ℕ) : ℝ)
        have hcast : (((j_b - j_a + 1 : ℕ) : ℝ)) = m + 1 := by push_cast [m]; ring
        rw [hcast] at h1
        have ham := ts_am_gm (Nat.cast_nonneg (α := ℝ) (j_b - j_a))
          (Real.log_nonneg (show (1 : ℝ) ≤ (j_b : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) j_b]))
        have hdef1 := dScale_monotone_defect d (by have := c.hK_le_good; have := c.hj_top_ge; omega) hjt
        have hdef2 := dScale_monotone_defect d (by have := c.hK_le_good; have := c.hj_bot_ge; omega) hjb.le
        have hlogja : Real.log ((j_a : ℝ) + 2) ≤ L_s + 4 :=
          (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (by omega : j_a ≤ c.j_bot) 2)).trans c.hlog_jbot2
        have hlogR_s : Real.log R - Real.log s = l := (Real.log_div (c.hs.trans c.hsR).ne' c.hs.ne').symm
        have hm_log2 : (1 / 2 : ℝ) * m ≤ m * Real.log 2 := by
          have := mul_le_mul_of_nonneg_left c.hlog2_ge (Nat.cast_nonneg (α := ℝ) (j_b - j_a))
          linarith only [this]
        rw [hcast]
        linarith only [h1, ham, hdef1, hdef2, hlogja, hlogjb, c.hlog_jbot2, c.hj_top_hi, c.hj_bot_lo, hlogR_s, hm_log2, c.h1000E_lt_l, hE_def, c.hLs_ge6]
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
      have hpow_eq : (16 : ℝ) * (2 : ℝ)⁻¹ ^ (j_b - j_a) = Real.exp (Real.log 16 - ((j_b - j_a : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num), div_eq_mul_inv, ← Real.log_pow, Real.exp_log (by positivity), inv_pow]
      have hlog16 : Real.log 16 ≤ 4 := ts_log16_le
      rw [hpow_eq]; apply Real.exp_le_exp.mpr; linarith only [(abs_le.mp hrat).2, hsq_le, hlog16]
  have hcard_le : ((Finset.Ico c.j_top c.j_bot).card : ℝ) ^ 2 ≤ Real.exp (2 * L_s + 8) := by
    have h1 : ((Finset.Ico c.j_top c.j_bot).card : ℝ) ≤ (c.j_bot : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le c.j_bot c.j_top
    have h2 : (c.j_bot : ℝ) ≤ Real.exp (L_s + 4) := by
      have h3 := Real.exp_le_exp.mpr c.hlog_jbot2
      rw [Real.exp_log (by positivity)] at h3; linarith only [h3]
    calc ((Finset.Ico c.j_top c.j_bot).card : ℝ) ^ 2 ≤ (Real.exp (L_s + 4)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h2) 2
      _ = Real.exp (2 * L_s + 8) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp_le_D : (1 + ((Finset.Ico c.j_top c.j_bot).card : ℝ) ^ 2) *
      Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s)) ≤ landingBound C_threeStage s R := by
    have hcard_p1 : 1 + ((Finset.Ico c.j_top c.j_bot).card : ℝ) ^ 2 ≤ Real.exp (2 * L_s + 10) := by
      have h1 : (1 : ℝ) ≤ Real.exp (2 * L_s + 8) := Real.one_le_exp (by linarith only [c.hLs_ge6])
      have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      calc 1 + ((Finset.Ico c.j_top c.j_bot).card : ℝ) ^ 2 ≤ 2 * Real.exp (2 * L_s + 8) := by linarith only [hcard_le, h1]
        _ ≤ Real.exp 2 * Real.exp (2 * L_s + 8) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (2 * L_s + 10) := by rw [← Real.exp_add]; ring_nf
    have hC₀_val : C_threeStage = (10 : ℝ) ^ 16 := rfl
    have hC₀_ge1 : (1 : ℝ) ≤ C_threeStage := by rw [hC₀_val]; norm_num
    calc (1 + ((Finset.Ico c.j_top c.j_bot).card : ℝ) ^ 2) * Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s))
        ≤ Real.exp (2 * L_s + 10) * Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s)) :=
          mul_le_mul_of_nonneg_right hcard_p1 (Real.exp_pos _).le
      _ = Real.exp (-l + (2 * L_s + 10 + 110 * E_err + 7000 * Real.sqrt (l * L_s))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ 1 * Real.exp (-l + C_threeStage * Real.sqrt (l * L_s)) := by
          rw [one_mul]; apply Real.exp_le_exp.mpr
          have h1 := c.h200E_le_Csq; have h2 := c.hsq_ge; have h3 := c.hsq_1000
          rw [hC₀_val] at h1 h2 ⊢
          linarith only [h1, h2, h3, c.hLs_ge6, c.hE_pos]
      _ ≤ landingBound C_threeStage s R := by
          unfold landingBound; exact mul_le_mul_of_nonneg_right hC₀_ge1 (Real.exp_pos _).le
  exact ⟨⟨Kslice, hKslice_comp, hcl_union, r_lo, r_hi, fun _ => rfl, fun _ => rfl,
    hKslice_radii, hKslice_hi_all, hKslice_lo_all, hr_range, G, hG_open, hK_sub_G, hG_sub_Ω,
    hG_far, hG_rad, hG_uhp, hstage2_exp_bound, hexp_le_D⟩⟩

/-- **Inward 3-Stage Bound:** `R / 9 ≤ dist y d.p → μ.real (AEvent S (closedBall d.p (9 * s)) y) ≤ D`. -/
private lemma threeStage_inward_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    {x : ℂ} {d : MakarovSliceData S x} {s R : ℝ}
    (c : ThreeStageCtx S x d s R) (sl : ThreeStageSlices c)
    {y : ℂ} (hy_ge : R / 9 ≤ dist y d.p) :
    (P.prod P).real (AEvent S (Metric.closedBall d.p (9 * s)) y) ≤ landingBound C_threeStage s R := by
  let μ := P.prod P
  let l := tsL s R
  let L_s := tsLs s
  let E_err := tsE s
  let W_img := d.Φ '' stolzCone c.j_top c.j_bot (tsEps c.j_top c.j_bot)
  let K_wide := S ∪ closure W_img
  have hK_wide_closed : IsClosed K_wide := hS_comp.isClosed.union isClosed_closure
  have hC₀_pos : (0 : ℝ) < C_threeStage := by unfold C_threeStage; positivity
  by_cases hyS : y ∈ S
  · have hy_not : y ∉ Metric.closedBall d.p (9 * s) := by
      rw [Metric.mem_closedBall, not_le]; linarith only [hy_ge, c.hRs, c.hs]
    rw [probReal_AEvent_eq_zero_of_mem hB hyS hy_not]; exact (landingBound_pos hC₀_pos).le
  let O_tar : Set ℂ := Metric.ball d.p (10 * s)
  have hOtar_open : IsOpen O_tar := Metric.isOpen_ball
  let EvA : Set Ω := {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ dist (Y y g t) d.p ≤ 10 * s ∧
    ∀ u ∈ Set.Icc (0 : ℝ) t, Y y g u ∉ K_wide}
  let K_after : ℕ → Set ℂ := fun j₂ => S ∪ ⋃ j ∈ Finset.Ico (j₂ + 1) c.j_bot, sl.Kslice j
  have hKafter_cl : ∀ j₂ : ℕ, IsClosed (K_after j₂) := fun j₂ =>
    hS_comp.isClosed.union ((Finset.Ico (j₂ + 1) c.j_bot).finite_toSet.isCompact_biUnion (fun j _ => sl.hKslice_comp j)).isClosed
  let Stage23 : (j₂ : ℕ) → j₂ ∈ Finset.Ico c.j_top c.j_bot → ℂ → Set Ω := fun j₂ hj₂ z₁ =>
    {f : Ω | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ Y z₁ f t₁ ∈ sl.G j₂ hj₂ ∧ Y z₁ f t₂ ∈ O_tar ∧
      ∀ u ∈ Set.Icc (0 : ℝ) t₂, Y z₁ f u ∉ K_after j₂}
  let EvPair : (j₁ : ℕ) → j₁ ∈ Finset.Ico c.j_top c.j_bot → (j₂ : ℕ) → j₂ ∈ Finset.Ico c.j_top c.j_bot → Set Ω :=
    fun j₁ hj₁ j₂ hj₂ =>
      {g : Ω | ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧
        Y y g t₁ ∈ sl.G j₁ hj₁ ∧ (∀ u ∈ Set.Icc (0 : ℝ) t₁, Y y g u ∉ K_wide) ∧
        Y y g t₂ ∈ sl.G j₂ hj₂ ∧ Y y g t₃ ∈ O_tar ∧
        ∀ u ∈ Set.Icc (0 : ℝ) t₃, Y y g u ∉ K_after j₂}
  have hcov : ∀ᵐ g ∂μ, g ∈ AEvent S (Metric.closedBall d.p (9 * s)) y →
      g ∈ EvA ∪ ⋃ (j₁ : ℕ) (hj₁ : j₁ ∈ Finset.Ico c.j_top c.j_bot),
        ⋃ (j₂ : ℕ) (hj₂ : j₂ ∈ Finset.Ico c.j_top c.j_bot), ⋃ (_ : j₁ ≤ j₂), EvPair j₁ hj₁ j₂ hj₂ := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 ⟨t, ht0, htB, hdisj⟩
    have hcont : Continuous (fun u : ℝ => dist (Y y g u) d.p) := (continuous_Y y g).dist continuous_const
    have h0_ge : R / 9 ≤ dist (Y y g 0) d.p := by simpa [Y, hX0] using hy_ge
    have ht_le : dist (Y y g t) d.p ≤ 9 * s := Metric.mem_closedBall.mp htB
    obtain ⟨t₃, ht₃, ht₃_eq⟩ := intermediate_value_Icc' ht0 hcont.continuousOn
      (show (19 / 2) * s ∈ Set.Icc (dist (Y y g t) d.p) (dist (Y y g 0) d.p) from
        ⟨by linarith only [ht_le, c.hs], by linarith only [h0_ge, c.hRs, c.hs]⟩)
    dsimp only at ht₃_eq
    have ht₃_lt : t₃ < t := lt_of_le_of_ne ht₃.2 fun heq => by rw [heq] at ht₃_eq; linarith only [ht_le, ht₃_eq, c.hs]
    have ht₃_notS : ∀ u ∈ Set.Icc (0 : ℝ) t₃, Y y g u ∉ S := fun u hu huS =>
      Set.disjoint_left.mp hdisj ⟨u, ⟨hu.1, hu.2.trans_lt ht₃_lt⟩, rfl⟩ huS
    by_cases hhitW : ∃ u ∈ Set.Icc (0 : ℝ) t₃, Y y g u ∈ closure W_img
    · right
      let A_hit : Set ℝ := {u ∈ Set.Icc (0 : ℝ) t₃ | Y y g u ∈ closure W_img}
      have hAcl : IsClosed A_hit := isClosed_Icc.inter (isClosed_closure.preimage (continuous_Y y g))
      let u₁ : ℝ := sInf A_hit
      have hu₁_mem : u₁ ∈ A_hit := hAcl.csInf_mem hhitW ⟨0, fun _ h => h.1.1⟩
      have hu₁_in_union : Y y g u₁ ∈ ⋃ j ∈ Finset.Ico c.j_top c.j_bot, sl.Kslice j := by
        have h := hu₁_mem.2; dsimp only [A_hit, W_img] at h; rwa [sl.hcl_union] at h
      rcases Set.mem_iUnion₂.mp hu₁_in_union with ⟨j₁, hj₁, hu₁_K1⟩
      have hu₁_pos : 0 < u₁ := lt_of_le_of_ne hu₁_mem.1.1 fun h0 => by
        have h1 := (sl.hKslice_radii j₁ hj₁ _ hu₁_K1).2
        rw [← h0, Y, hX0, add_zero] at h1
        linarith only [h1, (sl.hr_range j₁ hj₁).2, hy_ge]
      have hop_G1 : IsOpen ((Y y g) ⁻¹' sl.G j₁ hj₁) := (sl.hG_open j₁ hj₁).preimage (continuous_Y y g)
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hop_G1 u₁ (sl.hK_sub_G j₁ hj₁ hu₁_K1)
      let t₁ : ℝ := max 0 (u₁ - δ₁ / 2)
      have ht₁_lt_u₁ : t₁ < u₁ := max_lt hu₁_pos (by linarith only [hδ₁])
      have ht₁_G1 : Y y g t₁ ∈ sl.G j₁ hj₁ := hb₁ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt_u₁)]
        linarith [le_max_right (0 : ℝ) (u₁ - δ₁ / 2)])
      have ht₁_avoid : ∀ u ∈ Set.Icc (0 : ℝ) t₁, Y y g u ∉ K_wide := fun u hu hK => by
        rcases hK with huS | huW
        · exact ht₃_notS u ⟨hu.1, hu.2.trans (ht₁_lt_u₁.le.trans hu₁_mem.1.2)⟩ huS
        · exact not_lt_of_ge (csInf_le ⟨0, fun _ (h : _ ∈ A_hit) => h.1.1⟩ ⟨⟨hu.1, hu.2.trans (ht₁_lt_u₁.le.trans hu₁_mem.1.2)⟩, huW⟩)
            (hu.2.trans_lt ht₁_lt_u₁)
      classical
      let hitFin : Finset ℕ := (Finset.Ico c.j_top c.j_bot).filter (fun j => ∃ v ∈ Set.Icc (0 : ℝ) t₃, Y y g v ∈ sl.Kslice j)
      have hhit_ne : hitFin.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, u₁, hu₁_mem.1, hu₁_K1⟩⟩
      let j₂ : ℕ := hitFin.max' hhit_ne
      have hj₂_mem : j₂ ∈ hitFin := Finset.max'_mem hitFin hhit_ne
      have hj₂ : j₂ ∈ Finset.Ico c.j_top c.j_bot := (Finset.mem_filter.mp hj₂_mem).1
      have hj₁_le_j₂ : j₁ ≤ j₂ := Finset.le_max' hitFin j₁ (Finset.mem_filter.mpr ⟨hj₁, u₁, hu₁_mem.1, hu₁_K1⟩)
      rcases (Finset.mem_filter.mp hj₂_mem).2 with ⟨t₂, ht₂_Icc, ht₂_K2⟩
      have ht₁_le_t₂ : t₁ ≤ t₂ := by
        have : u₁ ≤ t₂ := csInf_le ⟨0, fun _ (h : _ ∈ A_hit) => h.1.1⟩ ⟨ht₂_Icc, sl.hcl_union ▸ Set.mem_iUnion₂.mpr ⟨j₂, hj₂, ht₂_K2⟩⟩
        linarith only [ht₁_lt_u₁, this]
      have hnot_Kafter : ∀ u ∈ Set.Icc (0 : ℝ) t₃, Y y g u ∉ K_after j₂ := fun u hu hK => by
        rcases hK with huS | huU
        · exact ht₃_notS u hu huS
        · rcases Set.mem_iUnion₂.mp huU with ⟨j', hj', hu_Kj'⟩
          have hj'_mem := Finset.mem_Ico.mp hj'
          have hj'_in : j' ∈ hitFin := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj₂).1; omega, hj'_mem.2⟩, u, hu, hu_Kj'⟩
          have hle := Finset.le_max' hitFin j' hj'_in
          omega
      refine Set.mem_iUnion.mpr ⟨j₁, Set.mem_iUnion.mpr ⟨hj₁, Set.mem_iUnion.mpr ⟨j₂, Set.mem_iUnion.mpr ⟨hj₂,
        Set.mem_iUnion.mpr ⟨hj₁_le_j₂, t₁, t₂, t₃, le_max_left _ _, ht₁_le_t₂, ht₂_Icc.2, ht₁_G1, ht₁_avoid,
        sl.hK_sub_G j₂ hj₂ ht₂_K2, by rw [Metric.mem_ball, ht₃_eq]; linarith only [c.hs], hnot_Kafter⟩⟩⟩⟩⟩
    · left; push Not at hhitW
      exact ⟨t₃, ht₃.1, by linarith only [ht₃_eq, c.hs], fun u hu hK => hK.elim (ht₃_notS u hu) (hhitW u hu)⟩
  have hEvA_le : μ.real EvA ≤ Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s)) := by
    have h1 := threeStage_carl_in hB hS_comp hS_conn c (r₁ := 10 * s) (r₂ := R / 9)
      (by linarith only [c.hs]) (by linarith only [c.hRs, c.hs])
      (by linarith only [c.hs, c.hsR]) hK_wide_closed Set.subset_union_left rfl hy_ge
    have hlog_eq : -Real.log ((R / 9) / (10 * s)) = -l + Real.log 90 := by
      rw [show (R / 9) / (10 * s) = (R / s) / 90 by ring, Real.log_div (div_pos (c.hs.trans c.hsR) c.hs).ne' (by norm_num)]; ring
    have hlog90 : Real.log 90 ≤ 10 := (log_le_nat_of_lt_two_pow (by norm_num) (k := 7) (by norm_num)).trans (by norm_num)
    exact h1.trans (Real.exp_le_exp.mpr (by rw [hlog_eq]; linarith only [hlog90, c.hsq_1000, c.hE_pos]))
  have hPair_le : ∀ (j₁ : ℕ) (hj₁ : j₁ ∈ Finset.Ico c.j_top c.j_bot) (j₂ : ℕ) (hj₂ : j₂ ∈ Finset.Ico c.j_top c.j_bot),
      j₁ ≤ j₂ → μ.real (EvPair j₁ hj₁ j₂ hj₂) ≤ Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s)) := by
    intro j₁ hj₁ j₂ hj₂ hj₁₂
    have hset3_eq : {w : ℂ | 10 * s < dist w d.p ∧ dist w d.p < sl.r_lo j₂} \ K_after j₂ =
        {w : ℂ | 10 * s < dist w d.p ∧ dist w d.p < sl.r_lo j₂} \ K_wide := by
      ext w; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, K_after, K_wide, W_img, Set.mem_union, sl.hcl_union, Set.mem_iUnion]
      refine and_congr_right fun ⟨_, hw_lt⟩ => not_congr (or_congr_right ?_)
      constructor
      · rintro ⟨j', hj', hw'⟩
        have hm := Finset.mem_Ico.mp hj'
        exact ⟨j', Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj₂).1; omega, hm.2⟩, hw'⟩
      · rintro ⟨j', hj', hw'⟩
        have hm := Finset.mem_Ico.mp hj'
        by_cases hgt : j₂ < j'
        · exact ⟨j', Finset.mem_Ico.mpr ⟨by omega, hm.2⟩, hw'⟩
        · push Not at hgt
          exfalso
          have := sl.hKslice_lo_all j₂ hj₂ j' (Finset.mem_Ico.mpr ⟨hm.1, by omega⟩) w hw'
          linarith only [this, hw_lt]
    let B₃ : ℝ := Real.exp (-Real.log (sl.r_lo j₂ / (10 * s)) + 45 * E_err + 2500 * Real.sqrt (l * L_s))
    have hStage3 : ∀ w ∈ sl.G j₂ hj₂, μ.real (ReachOpenInOpen (K_after j₂)ᶜ O_tar w) ≤ B₃ := fun w hw => by
      have hsub3 : ReachOpenInOpen (K_after j₂)ᶜ O_tar w ⊆
          {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ dist (Y w f t) d.p ≤ 10 * s ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y w f u ∉ K_after j₂} := by
        rintro f ⟨t, ht0, htO, htK⟩; exact ⟨t, ht0, (Metric.mem_ball.mp htO).le, htK⟩
      have hrlo_lt_hi : sl.r_lo j₂ < sl.r_hi j₂ := by
        rw [sl.hr_lo_def, sl.hr_hi_def]; exact Real.exp_lt_exp.mpr (by linarith only [c.hE_pos])
      exact (measureReal_mono hsub3).trans (threeStage_carl_in hB hS_comp hS_conn c (by linarith only [c.hs])
        (sl.hr_range j₂ hj₂).1 (by linarith only [hrlo_lt_hi, (sl.hr_range j₂ hj₂).2, c.hs, c.hsR])
        (hKafter_cl j₂) Set.subset_union_left hset3_eq (sl.hG_rad j₂ hj₂ w hw).1.le)
    let B₂ : ℝ := Real.exp (Real.log (dScale d j₂) - Real.log (dScale d j₁) + 1000 * Real.sqrt (l * L_s) + 4)
    have hStage23 : ∀ z₁ ∈ sl.G j₁ hj₁, μ.real (Stage23 j₂ hj₂ z₁) ≤ B₂ * B₃ := by
      intro z₁ hz₁
      have hsm2 := strongMarkov_first_hit_open hB (sl.hG_open j₂ hj₂) (hKafter_cl j₂) (y := z₁)
        (After := ReachOpenInOpen (K_after j₂)ᶜ O_tar)
        (((sl.hG_open j₂ hj₂).measurableSet.preimage measurable_fst).inter
          (measurableSet_reachOpenInOpen (hKafter_cl j₂).isOpen_compl hOtar_open))
        (Real.exp_pos _).le hStage3 (Full := Stage23 j₂ hj₂ z₁)
        (fun f ⟨t₁, t₂, ht₁0, ht₁₂, ht₁G, ht₂O, hnotK⟩ =>
          ⟨t₁, ht₁0, ht₁G, fun u hu => hnotK u ⟨hu.1, hu.2.trans ht₁₂⟩, fun t₀ ht₀_le _ _ =>
            ⟨t₂ - (t₀ : ℝ), sub_nonneg.mpr (ht₀_le.trans ht₁₂),
              by rw [Y_shiftMap2 t₀ f (sub_nonneg.mpr (ht₀_le.trans ht₁₂)), add_sub_cancel]; exact ht₂O,
              fun u hu => by rw [Y_shiftMap2 t₀ f hu.1]; exact hnotK _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩⟩⟩)
      have hStage2 : μ.real {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y z₁ f t ∈ sl.G j₂ hj₂ ∧
          ∀ u ∈ Set.Icc (0 : ℝ) t, Y z₁ f u ∉ K_after j₂} ≤ B₂ := by
        by_cases hgap : j₁ + 4 ≤ j₂
        · have hsubΩ := ts_sub_reach (z₁ := z₁) (K := K_after j₂) Set.subset_union_left (sl.hG_sub_Ω j₂ hj₂)
          have hz₁_Ω : z₁ ∈ connectedComponentIn Sᶜ x := sl.hG_sub_Ω j₁ hj₁ hz₁
          let u₁ : ℂ := d.Φ_inv z₁
          have hu₁_dom : u₁ ∈ uhp \ {d.z_p} := by
            obtain ⟨u, hu, hEq⟩ := d.hΦ_bij.surjOn hz₁_Ω
            have : u₁ = u := by dsimp [u₁]; rw [← hEq, d.hΦ_left u hu]
            rwa [this]
          have hΦu₁ : d.Φ u₁ = z₁ := d.hΦ_right z₁ hz₁_Ω
          obtain ⟨d_S, hd_S, hG_far₂⟩ := sl.hG_far j₂ hj₂
          have h2r_le : 2 * (2 : ℝ)⁻¹ ^ (j₂ - 1) ≤ ‖u₁‖ := by
            have h1 : (2 : ℝ)⁻¹ ^ (j₁ + 2) < ‖u₁‖ := (sl.hG_uhp j₁ hj₁ z₁ hz₁).1
            have h2 : 2 * (2 : ℝ)⁻¹ ^ (j₂ - 1) = (2 : ℝ)⁻¹ ^ (j₂ - 2) := by
              have hsub : j₂ - 1 = (j₂ - 2) + 1 := by omega
              rw [hsub, pow_succ]; ring
            rw [h2]
            exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : j₁ + 2 ≤ j₂ - 2)).trans h1.le
          have h2 := stage2_inward_prob_le hB hS_comp hS_conn hS_ns d (sl.hG_open j₂ hj₂) (sl.hG_sub_Ω j₂ hj₂)
            hd_S hG_far₂ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j₂ - 1))
            (fun w hw => (sl.hG_uhp j₂ hj₂ w hw).2.le) hu₁_dom h2r_le
          rw [hΦu₁] at h2
          have hdiv_le : 2 * (2 : ℝ)⁻¹ ^ (j₂ - 1) / ‖u₁‖ ≤ 16 * (2 : ℝ)⁻¹ ^ (j₂ - j₁) := by
            have h1 : (2 : ℝ)⁻¹ ^ (j₁ + 2) < ‖u₁‖ := (sl.hG_uhp j₁ hj₁ z₁ hz₁).1
            exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h1.le).trans_eq (ts_pow_ratio hj₁₂ (by omega))
          exact (measureReal_mono hsubΩ).trans (h2.trans (hdiv_le.trans
            (sl.hstage2_exp_bound j₁ j₂ (Finset.mem_Ico.mp hj₁).1 hj₁₂ (Finset.mem_Ico.mp hj₂).2)))
        · push Not at hgap
          have h1_le : (1 : ℝ) ≤ 16 * (2 : ℝ)⁻¹ ^ (j₂ - j₁) := by
            have hsub : j₂ - j₁ ≤ 4 := by omega
            have hpow : (2 : ℝ)⁻¹ ^ 4 ≤ (2 : ℝ)⁻¹ ^ (j₂ - j₁) := pow_le_pow_of_le_one (by positivity) (by norm_num) hsub
            have hval : (2 : ℝ)⁻¹ ^ 4 = (1 / 16 : ℝ) := by norm_num
            linarith only [hpow, hval]
          exact probReal_le_one.trans (h1_le.trans
            (sl.hstage2_exp_bound j₁ j₂ (Finset.mem_Ico.mp hj₁).1 hj₁₂ (Finset.mem_Ico.mp hj₂).2))
      exact hsm2.trans (mul_le_mul_of_nonneg_right hStage2 (Real.exp_pos _).le)
    let B₁ : ℝ := Real.exp (-Real.log ((R / 9) / sl.r_hi j₁) + 45 * E_err + 2500 * Real.sqrt (l * L_s))
    have hStage1 : μ.real {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y y g t ∈ sl.G j₁ hj₁ ∧
        ∀ u ∈ Set.Icc (0 : ℝ) t, Y y g u ∉ K_wide} ≤ B₁ := by
      have hsub1 : {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y y g t ∈ sl.G j₁ hj₁ ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y y g u ∉ K_wide} ⊆
          {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ dist (Y y g t) d.p ≤ sl.r_hi j₁ ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y y g u ∉ K_wide} := by
        rintro g ⟨t, ht0, htG, hnotK⟩; exact ⟨t, ht0, (sl.hG_rad j₁ hj₁ _ htG).2.le, hnotK⟩
      have hrlo_lt_hi : sl.r_lo j₁ < sl.r_hi j₁ := by
        rw [sl.hr_lo_def, sl.hr_hi_def]; exact Real.exp_lt_exp.mpr (by linarith only [c.hE_pos])
      exact (measureReal_mono hsub1).trans (threeStage_carl_in hB hS_comp hS_conn c
        (by linarith only [(sl.hr_range j₁ hj₁).1, hrlo_lt_hi, c.hs])
        (sl.hr_range j₁ hj₁).2 (by linarith only [c.hs, c.hsR]) hK_wide_closed Set.subset_union_left rfl hy_ge)
    have hsm1 := strongMarkov_first_hit_open hB (sl.hG_open j₁ hj₁) hK_wide_closed (y := y)
      (After := Stage23 j₂ hj₂)
      (((sl.hG_open j₁ hj₁).measurableSet.preimage measurable_fst).inter
        (measurableSet_twoStepReach (hKafter_cl j₂) (sl.hG_open j₂ hj₂) hOtar_open))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hStage23 (Full := EvPair j₁ hj₁ j₂ hj₂)
      (fun g ⟨t₁, t₂, t₃, ht₁0, ht₁₂, ht₂₃, ht₁G, hnotW, ht₂G, ht₃O, hnotA⟩ =>
        ⟨t₁, ht₁0, ht₁G, hnotW, fun t₀ ht₀_le _ _ =>
          ⟨t₂ - (t₀ : ℝ), t₃ - (t₀ : ℝ), sub_nonneg.mpr (ht₀_le.trans ht₁₂), sub_le_sub_right ht₂₃ _,
            by rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr (ht₀_le.trans ht₁₂)), add_sub_cancel]; exact ht₂G,
            by rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr (ht₀_le.trans (ht₁₂.trans ht₂₃))), add_sub_cancel]; exact ht₃O,
            fun u hu => by rw [Y_shiftMap2 t₀ g hu.1]; exact hnotA _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩⟩⟩)
    calc μ.real (EvPair j₁ hj₁ j₂ hj₂) ≤ B₁ * (B₂ * B₃) :=
          hsm1.trans (mul_le_mul_of_nonneg_right hStage1 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      _ = Real.exp ((-Real.log ((R / 9) / sl.r_hi j₁) + 45 * E_err + 2500 * Real.sqrt (l * L_s)) +
          ((Real.log (dScale d j₂) - Real.log (dScale d j₁) + 1000 * Real.sqrt (l * L_s) + 4) +
          (-Real.log (sl.r_lo j₂ / (10 * s)) + 45 * E_err + 2500 * Real.sqrt (l * L_s)))) := by
          dsimp [B₁, B₂, B₃]; rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s)) := by
          apply Real.exp_le_exp.mpr
          rw [sl.hr_hi_def, sl.hr_lo_def,
            Real.log_div (by linarith [c.hs, c.hsR]) (Real.exp_pos _).ne', Real.log_exp,
            Real.log_div (Real.exp_pos _).ne' (by linarith [c.hs]), Real.log_exp,
            Real.log_div (c.hs.trans c.hsR).ne' (by norm_num), Real.log_mul (by norm_num) c.hs.ne']
          have hlogR_s : Real.log R - Real.log s = l := (Real.log_div (c.hs.trans c.hsR).ne' c.hs.ne').symm
          have hlog10 : Real.log 10 ≤ 4 := log_le_nat_of_lt_two_pow (by norm_num) (k := 4) (by norm_num)
          have hlog9 : Real.log 9 ≤ 4 := (Real.log_le_log (by norm_num) (by norm_num : (9 : ℝ) ≤ 10)).trans hlog10
          linarith only [hlogR_s, hlog9, hlog10, c.hsq_1000, c.hE_pos]
  let Q : ℝ := Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s))
  have hfin_union : μ.real (AEvent S (Metric.closedBall d.p (9 * s)) y) ≤
      (1 + ((Finset.Ico c.j_top c.j_bot).card : ℝ) ^ 2) * Q := by
    let S_fin : Finset (ℕ × ℕ) := Finset.Ico c.j_top c.j_bot ×ˢ Finset.Ico c.j_top c.j_bot
    let F_pair : ℕ × ℕ → Set Ω := fun q =>
      if h : q.1 ∈ Finset.Ico c.j_top c.j_bot ∧ q.2 ∈ Finset.Ico c.j_top c.j_bot ∧ q.1 ≤ q.2
      then EvPair q.1 h.1 q.2 h.2.1 else ∅
    have hcov' : ∀ᵐ g ∂μ, g ∈ AEvent S (Metric.closedBall d.p (9 * s)) y →
        g ∈ EvA ∪ ⋃ q ∈ S_fin, F_pair q := by
      filter_upwards [hcov] with g hg hA
      rcases hg hA with h1 | h2
      · exact Or.inl h1
      · right
        rcases Set.mem_iUnion.mp h2 with ⟨j₁, h2⟩
        rcases Set.mem_iUnion.mp h2 with ⟨hj₁, h2⟩
        rcases Set.mem_iUnion.mp h2 with ⟨j₂, h2⟩
        rcases Set.mem_iUnion.mp h2 with ⟨hj₂, h2⟩
        rcases Set.mem_iUnion.mp h2 with ⟨hj₁₂, h2⟩
        refine Set.mem_iUnion₂.mpr ⟨(j₁, j₂), Finset.mem_product.mpr ⟨hj₁, hj₂⟩, ?_⟩
        dsimp only [F_pair]; split_ifs with h
        · exact h2
        · exact absurd ⟨hj₁, hj₂, hj₁₂⟩ h
    have h1 : μ.real (AEvent S (Metric.closedBall d.p (9 * s)) y) ≤ μ.real (EvA ∪ ⋃ q ∈ S_fin, F_pair q) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hcov')
    have h2 : μ.real (EvA ∪ ⋃ q ∈ S_fin, F_pair q) ≤ μ.real EvA + ∑ q ∈ S_fin, μ.real (F_pair q) :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le S_fin F_pair))
    have h3 : ∑ q ∈ S_fin, μ.real (F_pair q) ≤ ∑ _q ∈ S_fin, Q := by
      refine Finset.sum_le_sum fun q _ => ?_
      dsimp only [F_pair]; split_ifs with h
      · exact hPair_le q.1 h.1 q.2 h.2.1 h.2.2
      · simp [Measure.real]; exact (Real.exp_pos _).le
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, ← sq] at h3
    linarith only [h1, h2, h3, hEvA_le]
  exact hfin_union.trans sl.hexp_le_D

/-- **Outward 3-Stage Bound:** `dist y d.p ≤ 9 * s → μ.real (AEvent S {R / 3 ≤ dist · d.p} y) ≤ D`. -/
private lemma threeStage_outward_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    {x : ℂ} {d : MakarovSliceData S x} {s R : ℝ}
    (c : ThreeStageCtx S x d s R) (sl : ThreeStageSlices c)
    {y : ℂ} (hy_le : dist y d.p ≤ 9 * s) :
    (P.prod P).real (AEvent S {w : ℂ | R / 3 ≤ dist w d.p} y) ≤ landingBound C_threeStage s R := by
  let μ := P.prod P
  let l := tsL s R
  let L_s := tsLs s
  let E_err := tsE s
  let W_img := d.Φ '' stolzCone c.j_top c.j_bot (tsEps c.j_top c.j_bot)
  let K_wide := S ∪ closure W_img
  have hK_wide_closed : IsClosed K_wide := hS_comp.isClosed.union isClosed_closure
  have hC₀_pos : (0 : ℝ) < C_threeStage := by unfold C_threeStage; positivity
  by_cases hyS : y ∈ S
  · have hy_not : y ∉ {w : ℂ | R / 3 ≤ dist w d.p} := by
      simp only [Set.mem_ofPred_eq, not_le]; linarith only [hy_le, c.hRs, c.hs]
    rw [probReal_AEvent_eq_zero_of_mem hB hyS hy_not]; exact (landingBound_pos hC₀_pos).le
  let O_tar : Set ℂ := {w : ℂ | R / 4 < dist w d.p}
  have hOtar_open : IsOpen O_tar := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  let EvA : Set Ω := {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ R / 4 ≤ dist (Y y g t) d.p ∧
    ∀ u ∈ Set.Icc (0 : ℝ) t, Y y g u ∉ K_wide}
  let K_before : ℕ → Set ℂ := fun j₂ => S ∪ ⋃ j ∈ Finset.Ico c.j_top j₂, sl.Kslice j
  have hKbefore_cl : ∀ j₂ : ℕ, IsClosed (K_before j₂) := fun j₂ =>
    hS_comp.isClosed.union ((Finset.Ico c.j_top j₂).finite_toSet.isCompact_biUnion (fun j _ => sl.hKslice_comp j)).isClosed
  let Stage23 : (j₂ : ℕ) → j₂ ∈ Finset.Ico c.j_top c.j_bot → ℂ → Set Ω := fun j₂ hj₂ z₁ =>
    {f : Ω | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ Y z₁ f t₁ ∈ sl.G j₂ hj₂ ∧ Y z₁ f t₂ ∈ O_tar ∧
      ∀ u ∈ Set.Icc (0 : ℝ) t₂, Y z₁ f u ∉ K_before j₂}
  let EvPair : (j₁ : ℕ) → j₁ ∈ Finset.Ico c.j_top c.j_bot → (j₂ : ℕ) → j₂ ∈ Finset.Ico c.j_top c.j_bot → Set Ω :=
    fun j₁ hj₁ j₂ hj₂ =>
      {g : Ω | ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧
        Y y g t₁ ∈ sl.G j₁ hj₁ ∧ (∀ u ∈ Set.Icc (0 : ℝ) t₁, Y y g u ∉ K_wide) ∧
        Y y g t₂ ∈ sl.G j₂ hj₂ ∧ Y y g t₃ ∈ O_tar ∧
        ∀ u ∈ Set.Icc (0 : ℝ) t₃, Y y g u ∉ K_before j₂}
  have hcov : ∀ᵐ g ∂μ, g ∈ AEvent S {w : ℂ | R / 3 ≤ dist w d.p} y →
      g ∈ EvA ∪ ⋃ (j₁ : ℕ) (hj₁ : j₁ ∈ Finset.Ico c.j_top c.j_bot),
        ⋃ (j₂ : ℕ) (hj₂ : j₂ ∈ Finset.Ico c.j_top c.j_bot), ⋃ (_ : j₂ ≤ j₁), EvPair j₁ hj₁ j₂ hj₂ := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 ⟨t, ht0, htR, hdisj⟩
    have hcont : Continuous (fun u : ℝ => dist (Y y g u) d.p) := (continuous_Y y g).dist continuous_const
    have h0_le : dist (Y y g 0) d.p ≤ 9 * s := by simpa [Y, hX0] using hy_le
    have htR' : R / 3 ≤ dist (Y y g t) d.p := htR
    obtain ⟨t₃, ht₃, ht₃_eq⟩ := intermediate_value_Icc ht0 hcont.continuousOn
      (show (7 / 24) * R ∈ Set.Icc (dist (Y y g 0) d.p) (dist (Y y g t) d.p) from
        ⟨by linarith only [h0_le, c.hRs, c.hs], by linarith only [htR', c.hs, c.hsR]⟩)
    dsimp only at ht₃_eq
    have ht₃_lt : t₃ < t := lt_of_le_of_ne ht₃.2 fun heq => by rw [heq] at ht₃_eq; linarith only [htR', ht₃_eq, c.hs, c.hsR]
    have ht₃_notS : ∀ u ∈ Set.Icc (0 : ℝ) t₃, Y y g u ∉ S := fun u hu huS =>
      Set.disjoint_left.mp hdisj ⟨u, ⟨hu.1, hu.2.trans_lt ht₃_lt⟩, rfl⟩ huS
    by_cases hhitW : ∃ u ∈ Set.Icc (0 : ℝ) t₃, Y y g u ∈ closure W_img
    · right
      let A_hit : Set ℝ := {u ∈ Set.Icc (0 : ℝ) t₃ | Y y g u ∈ closure W_img}
      have hAcl : IsClosed A_hit := isClosed_Icc.inter (isClosed_closure.preimage (continuous_Y y g))
      let u₁ : ℝ := sInf A_hit
      have hu₁_mem : u₁ ∈ A_hit := hAcl.csInf_mem hhitW ⟨0, fun _ h => h.1.1⟩
      have hu₁_in_union : Y y g u₁ ∈ ⋃ j ∈ Finset.Ico c.j_top c.j_bot, sl.Kslice j := by
        have h := hu₁_mem.2; dsimp only [A_hit, W_img] at h; rwa [sl.hcl_union] at h
      rcases Set.mem_iUnion₂.mp hu₁_in_union with ⟨j₁, hj₁, hu₁_K1⟩
      have hu₁_pos : 0 < u₁ := lt_of_le_of_ne hu₁_mem.1.1 fun h0 => by
        have h1 := (sl.hKslice_radii j₁ hj₁ _ hu₁_K1).1
        rw [← h0, Y, hX0, add_zero] at h1
        linarith only [h1, (sl.hr_range j₁ hj₁).1, hy_le, c.hs]
      have hop_G1 : IsOpen ((Y y g) ⁻¹' sl.G j₁ hj₁) := (sl.hG_open j₁ hj₁).preimage (continuous_Y y g)
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hop_G1 u₁ (sl.hK_sub_G j₁ hj₁ hu₁_K1)
      let t₁ : ℝ := max 0 (u₁ - δ₁ / 2)
      have ht₁_lt_u₁ : t₁ < u₁ := max_lt hu₁_pos (by linarith only [hδ₁])
      have ht₁_G1 : Y y g t₁ ∈ sl.G j₁ hj₁ := hb₁ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt_u₁)]
        linarith [le_max_right (0 : ℝ) (u₁ - δ₁ / 2)])
      have ht₁_avoid : ∀ u ∈ Set.Icc (0 : ℝ) t₁, Y y g u ∉ K_wide := fun u hu hK => by
        rcases hK with huS | huW
        · exact ht₃_notS u ⟨hu.1, hu.2.trans (ht₁_lt_u₁.le.trans hu₁_mem.1.2)⟩ huS
        · exact not_lt_of_ge (csInf_le ⟨0, fun _ (h : _ ∈ A_hit) => h.1.1⟩ ⟨⟨hu.1, hu.2.trans (ht₁_lt_u₁.le.trans hu₁_mem.1.2)⟩, huW⟩)
            (hu.2.trans_lt ht₁_lt_u₁)
      classical
      let hitFin : Finset ℕ := (Finset.Ico c.j_top c.j_bot).filter (fun j => ∃ v ∈ Set.Icc (0 : ℝ) t₃, Y y g v ∈ sl.Kslice j)
      have hhit_ne : hitFin.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, u₁, hu₁_mem.1, hu₁_K1⟩⟩
      let j₂ : ℕ := hitFin.min' hhit_ne
      have hj₂_mem : j₂ ∈ hitFin := Finset.min'_mem hitFin hhit_ne
      have hj₂ : j₂ ∈ Finset.Ico c.j_top c.j_bot := (Finset.mem_filter.mp hj₂_mem).1
      have hj₂_le_j₁ : j₂ ≤ j₁ := Finset.min'_le hitFin j₁ (Finset.mem_filter.mpr ⟨hj₁, u₁, hu₁_mem.1, hu₁_K1⟩)
      rcases (Finset.mem_filter.mp hj₂_mem).2 with ⟨t₂, ht₂_Icc, ht₂_K2⟩
      have ht₁_le_t₂ : t₁ ≤ t₂ := by
        have : u₁ ≤ t₂ := csInf_le ⟨0, fun _ (h : _ ∈ A_hit) => h.1.1⟩ ⟨ht₂_Icc, sl.hcl_union ▸ Set.mem_iUnion₂.mpr ⟨j₂, hj₂, ht₂_K2⟩⟩
        linarith only [ht₁_lt_u₁, this]
      have hnot_Kbefore : ∀ u ∈ Set.Icc (0 : ℝ) t₃, Y y g u ∉ K_before j₂ := fun u hu hK => by
        rcases hK with huS | huU
        · exact ht₃_notS u hu huS
        · rcases Set.mem_iUnion₂.mp huU with ⟨j', hj', hu_Kj'⟩
          have hj'_mem := Finset.mem_Ico.mp hj'
          have hj'_in : j' ∈ hitFin := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj'_mem.1, by have := (Finset.mem_Ico.mp hj₂).2; omega⟩, u, hu, hu_Kj'⟩
          have hle := Finset.min'_le hitFin j' hj'_in
          omega
      refine Set.mem_iUnion.mpr ⟨j₁, Set.mem_iUnion.mpr ⟨hj₁, Set.mem_iUnion.mpr ⟨j₂, Set.mem_iUnion.mpr ⟨hj₂,
        Set.mem_iUnion.mpr ⟨hj₂_le_j₁, t₁, t₂, t₃, le_max_left _ _, ht₁_le_t₂, ht₂_Icc.2, ht₁_G1, ht₁_avoid,
        sl.hK_sub_G j₂ hj₂ ht₂_K2, by dsimp [O_tar]; linarith only [ht₃_eq, c.hs, c.hsR], hnot_Kbefore⟩⟩⟩⟩⟩
    · left; push Not at hhitW
      exact ⟨t₃, ht₃.1, by linarith only [ht₃_eq, c.hs, c.hsR], fun u hu hK => hK.elim (ht₃_notS u hu) (hhitW u hu)⟩
  have hEvA_le : μ.real EvA ≤ Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s)) := by
    have h1 := threeStage_carl_out hB hS_comp hS_conn c le_rfl (by linarith only [c.hRs, c.hs]) le_rfl
      hK_wide_closed Set.subset_union_left rfl hy_le
    have hlog_eq : -Real.log ((R / 4) / (9 * s)) = -l + Real.log 36 := by
      rw [show (R / 4) / (9 * s) = (R / s) / 36 by ring, Real.log_div (div_pos (c.hs.trans c.hsR) c.hs).ne' (by norm_num)]; ring
    have hlog36 : Real.log 36 ≤ 10 := (log_le_nat_of_lt_two_pow (by norm_num) (k := 6) (by norm_num)).trans (by norm_num)
    exact h1.trans (Real.exp_le_exp.mpr (by rw [hlog_eq]; linarith only [hlog36, c.hsq_1000, c.hE_pos]))
  have hPair_le : ∀ (j₁ : ℕ) (hj₁ : j₁ ∈ Finset.Ico c.j_top c.j_bot) (j₂ : ℕ) (hj₂ : j₂ ∈ Finset.Ico c.j_top c.j_bot),
      j₂ ≤ j₁ → μ.real (EvPair j₁ hj₁ j₂ hj₂) ≤ Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s)) := by
    intro j₁ hj₁ j₂ hj₂ hj₂₁
    have hset3_eq : {w : ℂ | sl.r_hi j₂ < dist w d.p ∧ dist w d.p < R / 4} \ K_before j₂ =
        {w : ℂ | sl.r_hi j₂ < dist w d.p ∧ dist w d.p < R / 4} \ K_wide := by
      ext w; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, K_before, K_wide, W_img, Set.mem_union, sl.hcl_union, Set.mem_iUnion]
      refine and_congr_right fun ⟨hw_gt, _⟩ => not_congr (or_congr_right ?_)
      constructor
      · rintro ⟨j', hj', hw'⟩
        have hm := Finset.mem_Ico.mp hj'
        exact ⟨j', Finset.mem_Ico.mpr ⟨hm.1, by have := (Finset.mem_Ico.mp hj₂).2; omega⟩, hw'⟩
      · rintro ⟨j', hj', hw'⟩
        have hm := Finset.mem_Ico.mp hj'
        by_cases hlt : j' < j₂
        · exact ⟨j', Finset.mem_Ico.mpr ⟨hm.1, hlt⟩, hw'⟩
        · push Not at hlt
          exfalso
          have := sl.hKslice_hi_all j₂ hj₂ j' (Finset.mem_Ico.mpr ⟨hlt, hm.2⟩) w hw'
          linarith only [this, hw_gt]
    let B₃ : ℝ := Real.exp (-Real.log ((R / 4) / sl.r_hi j₂) + 45 * E_err + 2500 * Real.sqrt (l * L_s))
    have hStage3 : ∀ w ∈ sl.G j₂ hj₂, μ.real (ReachOpenInOpen (K_before j₂)ᶜ O_tar w) ≤ B₃ := fun w hw => by
      have hsub3 : ReachOpenInOpen (K_before j₂)ᶜ O_tar w ⊆
          {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ R / 4 ≤ dist (Y w f t) d.p ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y w f u ∉ K_before j₂} := by
        rintro f ⟨t, ht0, htO, htK⟩; exact ⟨t, ht0, htO.le, htK⟩
      have hrlo_lt_hi : sl.r_lo j₂ < sl.r_hi j₂ := by
        rw [sl.hr_lo_def, sl.hr_hi_def]; exact Real.exp_lt_exp.mpr (by linarith only [c.hE_pos])
      exact (measureReal_mono hsub3).trans (threeStage_carl_out hB hS_comp hS_conn c
        (by linarith only [(sl.hr_range j₂ hj₂).1, hrlo_lt_hi, c.hs])
        (by linarith only [(sl.hr_range j₂ hj₂).2, c.hs, c.hsR]) le_rfl
        (hKbefore_cl j₂) Set.subset_union_left hset3_eq (sl.hG_rad j₂ hj₂ w hw).2.le)
    let B₂ : ℝ := Real.exp (Real.log (dScale d j₁) - Real.log (dScale d j₂) + 1000 * Real.sqrt (l * L_s) + 4)
    have hStage23 : ∀ z₁ ∈ sl.G j₁ hj₁, μ.real (Stage23 j₂ hj₂ z₁) ≤ B₂ * B₃ := by
      intro z₁ hz₁
      have hsm2 := strongMarkov_first_hit_open hB (sl.hG_open j₂ hj₂) (hKbefore_cl j₂) (y := z₁)
        (After := ReachOpenInOpen (K_before j₂)ᶜ O_tar)
        (((sl.hG_open j₂ hj₂).measurableSet.preimage measurable_fst).inter
          (measurableSet_reachOpenInOpen (hKbefore_cl j₂).isOpen_compl hOtar_open))
        (Real.exp_pos _).le hStage3 (Full := Stage23 j₂ hj₂ z₁)
        (fun f ⟨t₁, t₂, ht₁0, ht₁₂, ht₁G, ht₂O, hnotK⟩ =>
          ⟨t₁, ht₁0, ht₁G, fun u hu => hnotK u ⟨hu.1, hu.2.trans ht₁₂⟩, fun t₀ ht₀_le _ _ =>
            ⟨t₂ - (t₀ : ℝ), sub_nonneg.mpr (ht₀_le.trans ht₁₂),
              by rw [Y_shiftMap2 t₀ f (sub_nonneg.mpr (ht₀_le.trans ht₁₂)), add_sub_cancel]; exact ht₂O,
              fun u hu => by rw [Y_shiftMap2 t₀ f hu.1]; exact hnotK _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩⟩⟩)
      have hStage2 : μ.real {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y z₁ f t ∈ sl.G j₂ hj₂ ∧
          ∀ u ∈ Set.Icc (0 : ℝ) t, Y z₁ f u ∉ K_before j₂} ≤ B₂ := by
        by_cases hgap : j₂ + 4 ≤ j₁
        · have hsubΩ := ts_sub_reach (z₁ := z₁) (K := K_before j₂) Set.subset_union_left (sl.hG_sub_Ω j₂ hj₂)
          have hz₁_Ω : z₁ ∈ connectedComponentIn Sᶜ x := sl.hG_sub_Ω j₁ hj₁ hz₁
          let u₁ : ℂ := d.Φ_inv z₁
          have hu₁_dom : u₁ ∈ uhp \ {d.z_p} := by
            obtain ⟨u, hu, hEq⟩ := d.hΦ_bij.surjOn hz₁_Ω
            have : u₁ = u := by dsimp [u₁]; rw [← hEq, d.hΦ_left u hu]
            rwa [this]
          have hΦu₁ : d.Φ u₁ = z₁ := d.hΦ_right z₁ hz₁_Ω
          obtain ⟨d_S, hd_S, hG_far₂⟩ := sl.hG_far j₂ hj₂
          have hu₁_le : ‖u₁‖ ≤ (2 : ℝ)⁻¹ ^ (j₂ + 2) / 2 := by
            have h1 : ‖u₁‖ < (2 : ℝ)⁻¹ ^ (j₁ - 1) := (sl.hG_uhp j₁ hj₁ z₁ hz₁).2
            have h2 : (2 : ℝ)⁻¹ ^ (j₂ + 2) / 2 = (2 : ℝ)⁻¹ ^ (j₂ + 3) := by rw [pow_succ]; ring
            rw [h2]
            exact h1.le.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : j₂ + 3 ≤ j₁ - 1))
          have h2 := stage2_outward_prob_le hB hS_comp hS_conn hS_ns d (sl.hG_open j₂ hj₂) (sl.hG_sub_Ω j₂ hj₂)
            hd_S hG_far₂ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j₂ + 2))
            (fun w hw => (sl.hG_uhp j₂ hj₂ w hw).1.le) hu₁_dom hu₁_le
          rw [hΦu₁] at h2
          have hdiv_le : 2 * ‖u₁‖ / (2 : ℝ)⁻¹ ^ (j₂ + 2) ≤ 16 * (2 : ℝ)⁻¹ ^ (j₁ - j₂) := by
            have h1 : ‖u₁‖ < (2 : ℝ)⁻¹ ^ (j₁ - 1) := (sl.hG_uhp j₁ hj₁ z₁ hz₁).2
            exact (div_le_div_of_nonneg_right (by linarith only [h1]) (by positivity)).trans_eq (ts_pow_ratio hj₂₁ (by omega))
          exact (measureReal_mono hsubΩ).trans (h2.trans (hdiv_le.trans
            (sl.hstage2_exp_bound j₂ j₁ (Finset.mem_Ico.mp hj₂).1 hj₂₁ (Finset.mem_Ico.mp hj₁).2)))
        · push Not at hgap
          have h1_le : (1 : ℝ) ≤ 16 * (2 : ℝ)⁻¹ ^ (j₁ - j₂) := by
            have hsub : j₁ - j₂ ≤ 4 := by omega
            have hpow : (2 : ℝ)⁻¹ ^ 4 ≤ (2 : ℝ)⁻¹ ^ (j₁ - j₂) := pow_le_pow_of_le_one (by positivity) (by norm_num) hsub
            have hval : (2 : ℝ)⁻¹ ^ 4 = (1 / 16 : ℝ) := by norm_num
            linarith only [hpow, hval]
          exact probReal_le_one.trans (h1_le.trans
            (sl.hstage2_exp_bound j₂ j₁ (Finset.mem_Ico.mp hj₂).1 hj₂₁ (Finset.mem_Ico.mp hj₁).2))
      exact hsm2.trans (mul_le_mul_of_nonneg_right hStage2 (Real.exp_pos _).le)
    let B₁ : ℝ := Real.exp (-Real.log (sl.r_lo j₁ / (9 * s)) + 45 * E_err + 2500 * Real.sqrt (l * L_s))
    have hStage1 : μ.real {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y y g t ∈ sl.G j₁ hj₁ ∧
        ∀ u ∈ Set.Icc (0 : ℝ) t, Y y g u ∉ K_wide} ≤ B₁ := by
      have hsub1 : {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y y g t ∈ sl.G j₁ hj₁ ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y y g u ∉ K_wide} ⊆
          {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ sl.r_lo j₁ ≤ dist (Y y g t) d.p ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y y g u ∉ K_wide} := by
        rintro g ⟨t, ht0, htG, hnotK⟩; exact ⟨t, ht0, (sl.hG_rad j₁ hj₁ _ htG).1.le, hnotK⟩
      have hrlo_lt_hi : sl.r_lo j₁ < sl.r_hi j₁ := by
        rw [sl.hr_lo_def, sl.hr_hi_def]; exact Real.exp_lt_exp.mpr (by linarith only [c.hE_pos])
      exact (measureReal_mono hsub1).trans (threeStage_carl_out hB hS_comp hS_conn c le_rfl
        (by linarith only [(sl.hr_range j₁ hj₁).1, c.hs])
        (by linarith only [hrlo_lt_hi, (sl.hr_range j₁ hj₁).2, c.hs, c.hsR])
        hK_wide_closed Set.subset_union_left rfl hy_le)
    have hsm1 := strongMarkov_first_hit_open hB (sl.hG_open j₁ hj₁) hK_wide_closed (y := y)
      (After := Stage23 j₂ hj₂)
      (((sl.hG_open j₁ hj₁).measurableSet.preimage measurable_fst).inter
        (measurableSet_twoStepReach (hKbefore_cl j₂) (sl.hG_open j₂ hj₂) hOtar_open))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hStage23 (Full := EvPair j₁ hj₁ j₂ hj₂)
      (fun g ⟨t₁, t₂, t₃, ht₁0, ht₁₂, ht₂₃, ht₁G, hnotW, ht₂G, ht₃O, hnotB⟩ =>
        ⟨t₁, ht₁0, ht₁G, hnotW, fun t₀ ht₀_le _ _ =>
          ⟨t₂ - (t₀ : ℝ), t₃ - (t₀ : ℝ), sub_nonneg.mpr (ht₀_le.trans ht₁₂), sub_le_sub_right ht₂₃ _,
            by rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr (ht₀_le.trans ht₁₂)), add_sub_cancel]; exact ht₂G,
            by rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr (ht₀_le.trans (ht₁₂.trans ht₂₃))), add_sub_cancel]; exact ht₃O,
            fun u hu => by rw [Y_shiftMap2 t₀ g hu.1]; exact hnotB _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩⟩⟩)
    calc μ.real (EvPair j₁ hj₁ j₂ hj₂) ≤ B₁ * (B₂ * B₃) :=
          hsm1.trans (mul_le_mul_of_nonneg_right hStage1 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      _ = Real.exp ((-Real.log (sl.r_lo j₁ / (9 * s)) + 45 * E_err + 2500 * Real.sqrt (l * L_s)) +
          ((Real.log (dScale d j₁) - Real.log (dScale d j₂) + 1000 * Real.sqrt (l * L_s) + 4) +
          (-Real.log ((R / 4) / sl.r_hi j₂) + 45 * E_err + 2500 * Real.sqrt (l * L_s)))) := by
          dsimp [B₁, B₂, B₃]; rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s)) := by
          apply Real.exp_le_exp.mpr
          rw [sl.hr_lo_def, sl.hr_hi_def,
            Real.log_div (Real.exp_pos _).ne' (by linarith [c.hs]), Real.log_exp,
            Real.log_div (by linarith [c.hs, c.hsR]) (Real.exp_pos _).ne', Real.log_exp,
            Real.log_div (c.hs.trans c.hsR).ne' (by norm_num), Real.log_mul (by norm_num) c.hs.ne']
          have hlogR_s : Real.log R - Real.log s = l := (Real.log_div (c.hs.trans c.hsR).ne' c.hs.ne').symm
          have hlog10 : Real.log 10 ≤ 4 := log_le_nat_of_lt_two_pow (by norm_num) (k := 4) (by norm_num)
          have hlog9 : Real.log 9 ≤ 4 := (Real.log_le_log (by norm_num) (by norm_num : (9 : ℝ) ≤ 10)).trans hlog10
          have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_log (by norm_num) (by norm_num : (4 : ℝ) ≤ 10)).trans hlog10
          linarith only [hlogR_s, hlog9, hlog4, c.hsq_1000, c.hE_pos]
  let Q : ℝ := Real.exp (-l + 110 * E_err + 7000 * Real.sqrt (l * L_s))
  have hfin_union : μ.real (AEvent S {w : ℂ | R / 3 ≤ dist w d.p} y) ≤
      (1 + ((Finset.Ico c.j_top c.j_bot).card : ℝ) ^ 2) * Q := by
    let S_fin : Finset (ℕ × ℕ) := Finset.Ico c.j_top c.j_bot ×ˢ Finset.Ico c.j_top c.j_bot
    let F_pair : ℕ × ℕ → Set Ω := fun q =>
      if h : q.1 ∈ Finset.Ico c.j_top c.j_bot ∧ q.2 ∈ Finset.Ico c.j_top c.j_bot ∧ q.2 ≤ q.1
      then EvPair q.1 h.1 q.2 h.2.1 else ∅
    have hcov' : ∀ᵐ g ∂μ, g ∈ AEvent S {w : ℂ | R / 3 ≤ dist w d.p} y →
        g ∈ EvA ∪ ⋃ q ∈ S_fin, F_pair q := by
      filter_upwards [hcov] with g hg hA
      rcases hg hA with h1 | h2
      · exact Or.inl h1
      · right
        rcases Set.mem_iUnion.mp h2 with ⟨j₁, h2⟩
        rcases Set.mem_iUnion.mp h2 with ⟨hj₁, h2⟩
        rcases Set.mem_iUnion.mp h2 with ⟨j₂, h2⟩
        rcases Set.mem_iUnion.mp h2 with ⟨hj₂, h2⟩
        rcases Set.mem_iUnion.mp h2 with ⟨hj₂₁, h2⟩
        refine Set.mem_iUnion₂.mpr ⟨(j₁, j₂), Finset.mem_product.mpr ⟨hj₁, hj₂⟩, ?_⟩
        dsimp only [F_pair]; split_ifs with h
        · exact h2
        · exact absurd ⟨hj₁, hj₂, hj₂₁⟩ h
    have h1 : μ.real (AEvent S {w : ℂ | R / 3 ≤ dist w d.p} y) ≤ μ.real (EvA ∪ ⋃ q ∈ S_fin, F_pair q) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hcov')
    have h2 : μ.real (EvA ∪ ⋃ q ∈ S_fin, F_pair q) ≤ μ.real EvA + ∑ q ∈ S_fin, μ.real (F_pair q) :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le S_fin F_pair))
    have h3 : ∑ q ∈ S_fin, μ.real (F_pair q) ≤ ∑ _q ∈ S_fin, Q := by
      refine Finset.sum_le_sum fun q _ => ?_
      dsimp only [F_pair]; split_ifs with h
      · exact hPair_le q.1 h.1 q.2 h.2.1 h.2.2
      · simp [Measure.real]; exact (Real.exp_pos _).le
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, ← sq] at h3
    linarith only [h1, h2, h3, hEvA_le]
  exact hfin_union.trans sl.hexp_le_D

/-- **Main 3-Stage Theorem:**
For any compact connected non-subsingleton `S ⊆ ℂ`, `x ∉ S`, and Makarov-good conformal slice
package `d : MakarovSliceData S x`, there exist `δ₀ > 0` and `0 < R₀ ≤ diam S / 4` such that for
all `0 < s < δ₀`, `s < R ≤ R₀` with `10 ≤ log (R / s)` and ALL `y : ℂ`, both inward and outward
`p`-centered `AEvent` probabilities are bounded by `landingBound C_threeStage s R`. -/
theorem threeStage_local_AEvent_bounds {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_conn : IsConnected S) (hS_ns : ¬ S.Subsingleton)
    {x : ℂ} (d : MakarovSliceData S x) :
    ∃ δ₀ R₀ : ℝ, 0 < δ₀ ∧ 0 < R₀ ∧ R₀ ≤ Metric.diam S / 4 ∧
      ∀ s R : ℝ, 0 < s → s < δ₀ → s < R → R ≤ R₀ → 10 ≤ Real.log (R / s) →
        ∀ y : ℂ,
          (R / 9 ≤ dist y d.p → (P.prod P).real (AEvent S (Metric.closedBall d.p (9 * s)) y) ≤
            landingBound C_threeStage s R) ∧
          (dist y d.p ≤ 9 * s → (P.prod P).real (AEvent S {w : ℂ | R / 3 ≤ dist w d.p} y) ≤
            landingBound C_threeStage s R) := by
  have hC₀_ge1 : (1 : ℝ) ≤ C_threeStage := by unfold C_threeStage; norm_num
  obtain ⟨y₁, hy₁S, y₂, hy₂S, hy₁₂⟩ := Set.not_subsingleton_iff.mp hS_ns
  have hdiam_pos : 0 < Metric.diam S :=
    (dist_pos.mpr hy₁₂).trans_le (Metric.dist_le_diam_of_mem hS_comp.isBounded hy₁S hy₂S)
  have hy_far_ex : ∃ y_far ∈ S, Metric.diam S / 2 ≤ dist y_far d.p := by
    have hcont : Continuous (fun w : ℂ => dist w d.p) := continuous_id.dist continuous_const
    obtain ⟨w_max, hw_maxS, hw_max⟩ := hS_comp.exists_isMaxOn hS_conn.nonempty hcont.continuousOn
    refine ⟨w_max, hw_maxS, ?_⟩
    by_contra hlt; push Not at hlt
    have hdiam_le : Metric.diam S ≤ 2 * dist w_max d.p := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb => ?_
      calc dist a b ≤ dist a d.p + dist b d.p := by rw [dist_comm b d.p]; exact dist_triangle a d.p b
        _ ≤ dist w_max d.p + dist w_max d.p := add_le_add (hw_max ha) (hw_max hb)
        _ = 2 * dist w_max d.p := by ring
    linarith
  rcases hy_far_ex with ⟨y_far, hy_farS, hy_far_dist⟩
  obtain ⟨K_good, hK_good_ge, hK_good⟩ := exists_K_good d hdiam_pos
  let R₀ : ℝ := min (Metric.diam S / 4) (dScale d (K_good + 10) * Real.exp (-100))
  have hR₀_pos : 0 < R₀ := lt_min (by positivity) (mul_pos (dScale_pos d _) (Real.exp_pos _))
  have hR₀_le_diam : R₀ ≤ Metric.diam S / 4 := min_le_left _ _
  let δ₀ : ℝ := min (R₀ * Real.exp (-100)) (Real.exp (-1000))
  have hδ₀_pos : 0 < δ₀ := lt_min (mul_pos hR₀_pos (Real.exp_pos _)) (Real.exp_pos _)
  refine ⟨δ₀, R₀, hδ₀_pos, hR₀_pos, hR₀_le_diam, fun s R hs hsδ hsR hR_le hl y => ?_⟩
  have hs_exp : s < Real.exp (-1000) := hsδ.trans_le (min_le_right _ _)
  have h1s_gt : Real.exp 1000 < 1 / s := by
    have h1 : s < (Real.exp 1000)⁻¹ := by rwa [Real.exp_neg] at hs_exp
    rw [lt_div_iff₀ hs]
    have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos 1000)
    rwa [mul_inv_cancel₀ (Real.exp_pos 1000).ne'] at h2
  have hlog1s_gt : 1000 < Real.log (1 / s) := by
    have := Real.log_lt_log (Real.exp_pos 1000) h1s_gt; rwa [Real.log_exp] at this
  have hLs_pos : 0 < tsLs s := Real.log_pos (by linarith only [hlog1s_gt])
  by_cases hsmall : tsL s R ≤ C_threeStage ^ 2 * tsLs s
  · have hone : 1 ≤ landingBound C_threeStage s R :=
      one_le_landingBound_of_small_l hC₀_ge1 hs hsR hLs_pos.le hsmall
    exact ⟨fun _ => probReal_le_one.trans hone, fun _ => probReal_le_one.trans hone⟩
  push Not at hsmall
  obtain ⟨c⟩ := build_threeStageCtx hS_comp d hy_farS hy_far_dist hK_good_ge hK_good hs hsR hs_exp
    (hR_le.trans hR₀_le_diam) (hR_le.trans (min_le_right _ _)) hl hsmall
  obtain ⟨sl⟩ := build_threeStageSlices hS_comp hS_conn c
  exact ⟨fun hy_ge => threeStage_inward_bound hB hS_comp hS_conn hS_ns c sl hy_ge,
    fun hy_le => threeStage_outward_bound hB hS_comp hS_conn hS_ns c sl hy_le⟩

end

end Conjectures.BrownianBuriedPoints.LandingThreeStage
