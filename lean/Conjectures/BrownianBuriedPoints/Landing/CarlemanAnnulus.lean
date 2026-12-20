import Conjectures.BrownianBuriedPoints.Landing.CarlemanLift
import Conjectures.BrownianBuriedPoints.Landing.CarlemanStrip
import Conjectures.BrownianBuriedPoints.Landing.HarmonicLaw
import Conjectures.BrownianBuriedPoints.Avoidance.AnnulusExit
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingCarlemanAnnulus

open Complex Set Topology Filter Metric MeasureTheory ProbabilityTheory
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceHarmonicMVP
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open Conjectures.BrownianBuriedPoints.AvoidanceAnnulusExit
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.LandingAux
open Conjectures.BrownianBuriedPoints.LandingCarlemanStrip
open Conjectures.BrownianBuriedPoints.LandingHarmonicLaw
open scoped ENNReal NNReal Real

noncomputable section

/-- **Outward single-crossing Carleman bound** for any `z₀ ∈ V` with `1 < ‖z₀‖ ≤ exp 1`. -/
theorem single_cross_out_carleman {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l : ℝ} (hl : 10 ≤ l) {S' V : Set ℂ}
    (hS'_conn : IsConnected S')
    (hS'_in : (S' ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hS'_out : (S' ∩ (Metric.ball (0 : ℂ) (Real.exp l))ᶜ).Nonempty)
    (hV_open : IsOpen V)
    (hV_sub : V ⊆ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ S')
    {z₀ : ℂ} (hz₀_V : z₀ ∈ V) (hz₀_le : ‖z₀‖ ≤ Real.exp 1) :
    (P.prod P).real (ReachOpenInOpen V {w ∈ V | Real.exp (l - 1 / 2) < ‖w‖} z₀) ≤
      1024 * Real.exp (-∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (sliceAngle V t + 1 / l)) := by
  classical
  let μ := P.prod P
  have hl_pos : 0 < l := by linarith
  have hz₀_norm : 1 < ‖z₀‖ ∧ ‖z₀‖ < Real.exp l := (hV_sub hz₀_V).1
  have hz₀_pos : 0 < ‖z₀‖ := zero_lt_one.trans hz₀_norm.1
  set r : ℝ := Real.log ‖z₀‖
  have hr_pos : 0 < r := Real.log_pos hz₀_norm.1
  have hr_le1 : r ≤ 1 := by
    have := Real.log_le_log hz₀_pos hz₀_le; rwa [Real.log_exp] at this
  set y₀ : ℝ := Complex.arg z₀
  set p₀ : ℝ × ℝ := (r, y₀)
  have hEp₀ : E p₀ = z₀ := by
    unfold E p₀ r y₀
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hz₀_pos,
      Complex.norm_mul_exp_arg_mul_I]
  let Vt : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < l ∧ E p ∈ V}
  have hVt_open : IsOpen Vt := by
    change IsOpen ({p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | p.1 < l} ∩ E ⁻¹' V))
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter (hV_open.preimage continuous_E))
  have hp₀_Vt : p₀ ∈ Vt := ⟨hr_pos, by linarith, hEp₀.symm ▸ hz₀_V⟩
  let Wt : Set (ℝ × ℝ) := connectedComponentIn Vt p₀
  have hWt_open : IsOpen Wt := hVt_open.connectedComponentIn
  have hWt_sub : Wt ⊆ Vt := connectedComponentIn_subset Vt p₀
  have hinj : Set.InjOn E Wt :=
    exp_injOn_component_avoiding_crossing hl_pos hS'_conn hS'_in hS'_out hV_open hV_sub hp₀_Vt
  have hp₀_Wt : p₀ ∈ Wt := mem_connectedComponentIn hp₀_Vt
  -- Exhaust `Wt` by `U_N := interior (⋃ c ∈ gridExhaust Wt N, gridCell (2⁻¹^N) c)`
  let U : ℕ → Set (ℝ × ℝ) := fun N => interior (⋃ c ∈ gridExhaust Wt N, gridCell ((2 : ℝ)⁻¹ ^ N) c)
  let D : ℕ → Set ℂ := fun N => E '' U N
  let O : ℕ → Set ℂ := fun N => {w ∈ D N | Real.exp (l - 1 / 2) < ‖w‖}
  let Ev : ℕ → Set Ω := fun N => ReachOpenInOpen (D N) (O N) z₀
  -- Step 1: Bound `μ.real (Ev N)` for every `N` with `p₀ ∈ U N` via right-shift `a = 1 - r ≥ 0`!
  set a : ℝ := 1 - r
  have ha_nn : 0 ≤ a := by linarith
  have ha_lt1 : a < 1 := by linarith
  set l' : ℝ := l + a
  have hl'_ge : 10 ≤ l' := by linarith
  have hbound_N : ∀ N : ℕ, p₀ ∈ U N →
      μ.real (Ev N) ≤ 1024 * Real.exp (-∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (sliceAngle V t + 1 / l)) := by
    intro N hp₀N
    set h : ℝ := (2 : ℝ)⁻¹ ^ N
    have hh_pos : 0 < h := by dsimp [h]; positivity
    have hUN_open : IsOpen (U N) := isOpen_interior
    have hUN_sub_W : U N ⊆ Wt :=
      interior_subset.trans (Set.iUnion₂_subset fun c hc => (Finset.mem_filter.mp hc).2)
    have hDN_open : IsOpen (D N) := isOpen_image_E hUN_open
    have hON_open : IsOpen (O N) := hDN_open.inter (isOpen_lt continuous_const continuous_norm)
    let U_harm : Set (ℝ × ℝ) := {p ∈ U N | p.1 < l - 1 / 2}
    have hUharm_open : IsOpen U_harm := hUN_open.inter (isOpen_lt continuous_fst continuous_const)
    let D_harm : Set ℂ := E '' U_harm
    have hDharm_open : IsOpen D_harm := isOpen_image_E hUharm_open
    have hDharm_sub : D_harm ⊆ D N \ O N := by
      rintro w ⟨p, ⟨hpU, hpx⟩, rfl⟩
      refine ⟨⟨p, hpU, rfl⟩, fun hO => ?_⟩
      have h1 := hO.2; rw [norm_E] at h1
      exact not_lt_of_ge (Real.exp_le_exp.mpr hpx.le) h1
    -- Shift right by `a = 1 - r`: `U_s := (fun q => (q.1 - a, q.2)) ⁻¹' U_harm ⊆ (0, l') × (-M, M)`
    let sh : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - a, q.2)
    have hsh_cont : Continuous sh := (continuous_fst.sub continuous_const).prodMk continuous_snd
    let U_s : Set (ℝ × ℝ) := sh ⁻¹' U_harm
    have hUs_open : IsOpen U_s := hUharm_open.preimage hsh_cont
    have hK_bdd : Bornology.IsBounded (U N) :=
      ((gridExhaust Wt N).finite_toSet.isCompact_biUnion fun c _ => isCompact_gridCell h c).isBounded.subset interior_subset
    obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall ((0 : ℝ), (0 : ℝ))).mp hK_bdd
    set M : ℝ := max M₀ 0 + 1
    have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right M₀ 0]
    have hUs_sub : U_s ⊆ Set.Ioo (0 : ℝ) l' ×ˢ Set.Ioo (-M) M := by
      rintro ⟨x, y⟩ ⟨hpU, hpx⟩
      have hW := hWt_sub (hUN_sub_W hpU)
      have hbd := Metric.mem_closedBall.mp (hM₀ hpU)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hbd
      have hy_abs : |y| ≤ M₀ := (le_max_right _ _).trans hbd
      refine ⟨⟨by linarith [hW.1], by linarith [hpx]⟩, ?_⟩
      exact ⟨by linarith [(abs_le.mp hy_abs).1, le_max_left M₀ 0], by linarith [(abs_le.mp hy_abs).2, le_max_left M₀ 0]⟩
    -- Define `u_s q := μ.real (ReachOpenInOpen (D N) (O N) (E (sh q)))`
    let v_raw : ℝ × ℝ → ℝ := fun q => μ.real (ReachOpenInOpen (D N) (O N) ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
    let u_raw : ℝ × ℝ → ℝ := fun p => μ.real (ReachOpenInOpen (D N) (O N) (E p))
    let u_s : ℝ × ℝ → ℝ := fun q => u_raw (sh q)
    have hu_bd : ∀ q, 0 ≤ u_s q ∧ u_s q ≤ 1 := fun _ => ⟨measureReal_nonneg, probReal_le_one⟩
    have hu_raw_harm : ∀ p ∈ U_harm, ContDiffAt ℝ 2 u_raw p ∧
        deriv (fun x => deriv (fun x' => u_raw (x', p.2)) x) p.1 +
        deriv (fun y => deriv (fun y' => u_raw (p.1, y')) y) p.2 = 0 := by
      intro p hp
      have hEp_mem : E p ∈ D_harm := ⟨p, hp, rfl⟩
      have hloc := exitProb_contDiff_harmonic_of_local hB hDharm_open (ReachOpenInOpen (D N) (O N))
        ((hDharm_open.measurableSet.preimage measurable_fst).inter (measurableSet_reachOpenInOpen hDN_open hON_open))
        (fun z _ r' _ hball t₀ f hstay => reachOpenInOpen_local (hball.trans hDharm_sub) t₀ f hstay)
        hEp_mem
      have hpb := contDiff_harmonic_pullback_E hloc.1 hloc.2
      have hfun_eq : (fun q : ℝ × ℝ => v_raw ((E q).re, (E q).im)) = u_raw := by
        ext q; simp only [v_raw, u_raw, Complex.re_add_im]
      rwa [hfun_eq] at hpb
    have hu_s_c2 : ∀ q ∈ U_s, ContDiffAt ℝ 2 u_s q := fun q hq =>
      (hu_raw_harm (sh q) hq).1.comp q ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffAt
    have hu_s_harm : ∀ q ∈ U_s,
        deriv (fun x => deriv (fun x' => u_s (x', q.2)) x) q.1 +
        deriv (fun y => deriv (fun y' => u_s (q.1, y')) y) q.2 = 0 := fun q hq => by
      have h1 : (fun x' => u_s (x', q.2)) = (fun x' => u_raw (x' - a, q.2)) := rfl
      have hdx1 : (fun x => deriv (fun x' => u_raw (x' - a, q.2)) x) =
          fun x => deriv (fun x' => u_raw (x', q.2)) (x - a) := by
        ext x; exact deriv_comp_sub_const (fun x' => u_raw (x', q.2)) a x
      have hdx2 : deriv (fun x => deriv (fun x' => u_s (x', q.2)) x) q.1 =
          deriv (fun x => deriv (fun x' => u_raw (x', (sh q).2)) x) (sh q).1 := by
        rw [h1, hdx1]; exact deriv_comp_sub_const (fun x => deriv (fun x' => u_raw (x', q.2)) x) a q.1
      rw [hdx2]
      exact (hu_raw_harm (sh q) hq).2
    -- Boundary vanishing on `{q ∈ U_s | q.1 ≤ l' - 1}` via `grid_exitProb_vanish`!
    have hmargin : 0 < (Real.exp (l - 1 / 2) - Real.exp (l - 3 / 4)) / 2 :=
      half_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    have hvanish_raw := grid_exitProb_vanish hB hh_pos hWt_open (fun p hp => ⟨⟨(hWt_sub hp).1, (hWt_sub hp).2.1⟩, trivial⟩) hinj
      (gridExhaust Wt N) (fun c hc => (Finset.mem_filter.mp hc).2) hON_open
      (S_p := {p : ℝ × ℝ | p.1 ≤ l - 1}) (S_q := {q' : ℝ × ℝ | q'.1 ≤ l - 3 / 4}) hmargin
      (fun q' _ hq'x => Set.disjoint_left.mpr fun w hwB hwO => by
        have h1 : ‖w‖ < ‖E q'‖ + (Real.exp (l - 1 / 2) - Real.exp (l - 3 / 4)) / 2 := by
          have htri := norm_add_le (w - E q') (E q')
          rw [sub_add_cancel] at htri
          have hd : ‖w - E q'‖ < (Real.exp (l - 1 / 2) - Real.exp (l - 3 / 4)) / 2 := by
            simpa [Metric.mem_ball, dist_eq_norm] using hwB
          linarith
        have h2 : ‖E q'‖ ≤ Real.exp (l - 3 / 4) := by rw [norm_E]; exact Real.exp_le_exp.mpr hq'x
        linarith [hwO.2])
      (fun p _ q' _ hdp hpSafe => by
        have h1 : q'.1 - p.1 ≤ dist p q' := by
          rw [dist_comm, Prod.dist_eq, Real.dist_eq]; exact (le_abs_self _).trans (le_max_left _ _)
        change q'.1 ≤ l - 3 / 4
        change p.1 ≤ l - 1 at hpSafe
        linarith)
    have hu_s_vanish : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
        ∀ q ∈ U_s, q.1 ≤ l' - 1 → Metric.infDist q U_sᶜ < η → u_s q ≤ δ := by
      intro δ hδ
      obtain ⟨η, hη_pos, hη_lt, hη_bd⟩ := hvanish_raw δ hδ
      refine ⟨η, hη_pos, fun q hq hqx hinf => ?_⟩
      have hUsc_ne : U_sᶜ.Nonempty := by
        refine ⟨(0, 0), fun h0 => ?_⟩
        linarith [(hUs_sub h0).1.1]
      obtain ⟨w, hw_notUs, hdist_qw⟩ := (Metric.infDist_lt_iff hUsc_ne).mp hinf
      have hsh_dist : dist (sh q) (sh w) = dist q w := by
        simp only [Prod.dist_eq, Real.dist_eq, sh]; congr 1; ring_nf
      have hshq_x : (sh q).1 ≤ l - 1 := by dsimp [sh]; linarith
      have hshw_x : (sh w).1 < l - 1 / 2 := by
        have h1 : (sh w).1 - (sh q).1 ≤ dist (sh q) (sh w) := by
          rw [dist_comm, Prod.dist_eq, Real.dist_eq]; exact (le_abs_self _).trans (le_max_left _ _)
        linarith [hsh_dist, hdist_qw, hη_lt]
      have hshw_notU : sh w ∉ U N := fun hmem => hw_notUs ⟨hmem, hshw_x⟩
      have hinf_U : Metric.infDist (sh q) (U N)ᶜ < η :=
        lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hshw_notU) (hsh_dist.symm ▸ hdist_qw)
      exact hη_bd (sh q) hq.1 hshq_x hinf_U
    -- Slice width `L' x := if a < x ∧ x < l' then sliceAngle V (x - a) else 0`
    let L' : ℝ → ℝ := Set.indicator (Set.Ioo a l') (fun x => sliceAngle V (x - a))
    have hL'_meas : Measurable L' :=
      ((measurable_sliceAngle hV_open).comp (measurable_id.sub measurable_const)).indicator measurableSet_Ioo
    have hL'_nn : ∀ x, 0 ≤ L' x := fun x => by
      dsimp only [L']; by_cases hx : x ∈ Set.Ioo a l'
      · rw [Set.indicator_of_mem hx]; exact sliceAngle_nonneg V _
      · rw [Set.indicator_of_notMem hx]
    have hL'_le : ∀ x, L' x ≤ 4 * Real.pi := fun x => by
      dsimp only [L']; by_cases hx : x ∈ Set.Ioo a l'
      · rw [Set.indicator_of_mem hx]; linarith [sliceAngle_le_two_pi V (x - a), Real.pi_pos]
      · rw [Set.indicator_of_notMem hx]; positivity
    have hL'_slice : ∀ x ∈ Set.Ioo (0 : ℝ) l', volume {y : ℝ | (x, y) ∈ U_s} ≤ ENNReal.ofReal (L' x) := by
      intro x hx
      by_cases hxa : a < x
      · have hmem : x ∈ Set.Ioo a l' := ⟨hxa, hx.2⟩
        dsimp only [L']; rw [Set.indicator_of_mem hmem]
        have hsub_y : {y : ℝ | (x, y) ∈ U_s} ⊆ {y : ℝ | (x - a, y) ∈ Wt} := fun y hy => hUN_sub_W hy.1
        exact (measure_mono hsub_y).trans (slice_measure_le_sliceAngle hWt_open hinj (fun p hp => (hWt_sub hp).2.2) (x - a))
      · have hemp : {y : ℝ | (x, y) ∈ U_s} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hy; linarith [(hWt_sub (hUN_sub_W hy.1)).1]
        rw [hemp, measure_empty]; exact bot_le
    have h1y₀ : (1, y₀) ∈ U_s := by
      refine ⟨?_, ?_⟩
      · have heq : sh (1, y₀) = p₀ := by ext <;> simp [sh, p₀, a]
        rwa [heq]
      · dsimp [sh, a]; linarith
    have hcarl := carleman_harmonic_exit_bound_general hl'_ge hM_ge1 hUs_open hUs_sub hUs_open Subset.rfl
      hL'_meas hL'_nn hL'_le hL'_slice hu_bd hu_s_c2 hu_s_harm hu_s_vanish h1y₀
    have hu_val : u_s (1, y₀) = μ.real (Ev N) := by
      have heq : sh (1, y₀) = p₀ := by ext <;> simp [sh, p₀, a]
      simp only [u_s, u_raw, heq, hEp₀, Ev]
    rw [hu_val] at hcarl
    -- Compare the integral on `[3/2, l' - 5/2]` with `[3/2, l - 5/2]`!
    have hint_ge : (∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (sliceAngle V t + 1 / l)) ≤
        ∫ t in (3 / 2 : ℝ)..(l' - 5 / 2), Real.pi / (L' t + 1 / l') := by
      have hcongr : ∫ t in (3 / 2 : ℝ)..(l' - 5 / 2), Real.pi / (L' t + 1 / l') =
          ∫ t in (3 / 2 : ℝ)..(l' - 5 / 2), Real.pi / (sliceAngle V (t - a) + 1 / l') := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        have hmem : t ∈ Set.Ioo a l' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp only [L', Set.indicator_of_mem hmem]
      rw [hcongr, intervalIntegral.integral_comp_sub_right (fun s => Real.pi / (sliceAngle V s + 1 / l')) a]
      have hsub_end : l' - 5 / 2 - a = l - 5 / 2 := by dsimp [l']; ring
      rw [hsub_end]
      have hint_a : IntervalIntegrable (fun s => Real.pi / (sliceAngle V s + 1 / l')) volume (3 / 2 - a) (3 / 2) := by
        refine (IntervalIntegrable.mono_fun' (g := fun _ => Real.pi * l') intervalIntegrable_const ?_ ?_)
        · exact (measurable_const.div ((measurable_sliceAngle hV_open).add measurable_const)).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun s => by
            dsimp only
            have hsa := sliceAngle_nonneg V s
            rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le (by positivity))]
            have hden : 1 / l' ≤ sliceAngle V s + 1 / l' := by linarith
            calc Real.pi / (sliceAngle V s + 1 / l') ≤ Real.pi / (1 / l') :=
                  div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
              _ = Real.pi * l' := by field_simp [(show (0 : ℝ) < l' by linarith).ne']
      have hint_b : IntervalIntegrable (fun s => Real.pi / (sliceAngle V s + 1 / l')) volume (3 / 2) (l - 5 / 2) := by
        refine (IntervalIntegrable.mono_fun' (g := fun _ => Real.pi * l') intervalIntegrable_const ?_ ?_)
        · exact (measurable_const.div ((measurable_sliceAngle hV_open).add measurable_const)).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun s => by
            dsimp only
            have hsa := sliceAngle_nonneg V s
            rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le (by positivity))]
            have hden : 1 / l' ≤ sliceAngle V s + 1 / l' := by linarith
            calc Real.pi / (sliceAngle V s + 1 / l') ≤ Real.pi / (1 / l') :=
                  div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
              _ = Real.pi * l' := by field_simp [(show (0 : ℝ) < l' by linarith).ne']
      have hint_c : IntervalIntegrable (fun s => Real.pi / (sliceAngle V s + 1 / l)) volume (3 / 2) (l - 5 / 2) := by
        refine (IntervalIntegrable.mono_fun' (g := fun _ => Real.pi * l) intervalIntegrable_const ?_ ?_)
        · exact (measurable_const.div ((measurable_sliceAngle hV_open).add measurable_const)).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun s => by
            dsimp only
            have hsa := sliceAngle_nonneg V s
            rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le (by positivity))]
            have hden : 1 / l ≤ sliceAngle V s + 1 / l := by linarith
            calc Real.pi / (sliceAngle V s + 1 / l) ≤ Real.pi / (1 / l) :=
                  div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
              _ = Real.pi * l := by field_simp [hl_pos.ne']
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_a hint_b]
      have hnn_a : 0 ≤ ∫ s in (3 / 2 - a)..(3 / 2), Real.pi / (sliceAngle V s + 1 / l') :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ =>
          div_nonneg Real.pi_pos.le (add_nonneg (sliceAngle_nonneg V s) (by positivity))
      have hmono_b : (∫ s in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (sliceAngle V s + 1 / l)) ≤
          ∫ s in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (sliceAngle V s + 1 / l') := by
        refine intervalIntegral.integral_mono_on (by linarith) hint_c hint_b fun s _ => ?_
        have hinv : 1 / l' ≤ 1 / l := one_div_le_one_div_of_le hl_pos (by linarith)
        exact div_le_div_of_nonneg_left Real.pi_pos.le
          (add_pos_of_nonneg_of_pos (sliceAngle_nonneg V s) (by positivity)) (by linarith)
      linarith
    exact hcarl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint_ge)) (by norm_num))
  -- Step 2: Exhaust `ReachOpenInOpen V {w ∈ V | exp (l - 1/2) < ‖w‖} z₀` a.e. by monotone `Ev N`!
  have hEv_mono : Monotone Ev := fun N₁ N₂ hle =>
    reachOpenInOpen_mono (D₁ := D N₁) (D₂ := D N₂) (O₁ := O N₁) (O₂ := O N₂)
      (Set.image_mono (gridExhaust_mono hle))
      (fun _ hw => ⟨Set.image_mono (gridExhaust_mono hle) hw.1, hw.2⟩) z₀
  have hEv_cov_ae : ∀ᵐ f ∂μ, f ∈ ReachOpenInOpen V {w ∈ V | Real.exp (l - 1 / 2) < ‖w‖} z₀ →
      f ∈ ⋃ N : ℕ, Ev N := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with f hX0 hf
    rcases hf with ⟨t, ht0, htO, htV⟩
    have hnorm1 : ∀ s ∈ Set.Icc (0 : ℝ) t, 1 ≤ ‖Y z₀ f s‖ := fun s hs => ((hV_sub (htV s hs)).1.1).le
    have hY0 : E p₀ = Y z₀ f 0 := by rw [hEp₀, Y, hX0, add_zero]
    obtain ⟨Z, hZ_cont, hZ0, hZE⟩ := exists_lift_E_Icc ht0 (continuous_Y z₀ f).continuousOn hnorm1 hY0
    have hZ_Vt : ∀ s ∈ Set.Icc (0 : ℝ) t, Z s ∈ Vt := fun s hs => by
      have hmemV : E (Z s) ∈ V := by rw [hZE s hs]; exact htV s hs
      have hn : 1 < ‖E (Z s)‖ ∧ ‖E (Z s)‖ < Real.exp l := (hV_sub hmemV).1
      rw [norm_E] at hn
      exact ⟨Real.exp_lt_exp.mp (by simpa using hn.1), Real.exp_lt_exp.mp hn.2, hmemV⟩
    have hZ_Wt : Z '' Set.Icc 0 t ⊆ Wt := by
      have hconn : IsConnected (Z '' Set.Icc 0 t) := (isConnected_Icc ht0).image Z hZ_cont
      have hp0_mem : p₀ ∈ Z '' Set.Icc 0 t := ⟨0, ⟨le_rfl, ht0⟩, hZ0⟩
      have hsub_Vt : Z '' Set.Icc 0 t ⊆ Vt := by rintro _ ⟨s, hs, rfl⟩; exact hZ_Vt s hs
      exact hconn.isPreconnected.subset_connectedComponentIn hp0_mem hsub_Vt
    have hZ_comp : IsCompact (Z '' Set.Icc 0 t) := isCompact_Icc.image_of_continuousOn hZ_cont
    obtain ⟨N, hN⟩ := compact_subset_gridExhaust hWt_open hZ_comp hZ_Wt
    refine Set.mem_iUnion.mpr ⟨N, t, ht0, ?_, fun s hs => ?_⟩
    · exact ⟨⟨Z t, hN ⟨t, ⟨ht0, le_rfl⟩, rfl⟩, hZE t ⟨ht0, le_rfl⟩⟩, htO.2⟩
    · exact ⟨Z s, hN ⟨s, hs, rfl⟩, hZE s hs⟩
  obtain ⟨N₀, hN₀⟩ := compact_subset_gridExhaust hWt_open isCompact_singleton
    (Set.singleton_subset_iff.mpr hp₀_Wt)
  have hp₀_in : ∀ N ≥ N₀, p₀ ∈ U N := fun N hN =>
    gridExhaust_mono hN (hN₀ (Set.mem_singleton p₀))
  have hle_union : μ (ReachOpenInOpen V {w ∈ V | Real.exp (l - 1 / 2) < ‖w‖} z₀) ≤ μ (⋃ N : ℕ, Ev N) :=
    measure_mono_ae hEv_cov_ae
  have hle_real : μ.real (ReachOpenInOpen V {w ∈ V | Real.exp (l - 1 / 2) < ‖w‖} z₀) ≤
      μ.real (⋃ N : ℕ, Ev N) := ENNReal.toReal_mono (measure_ne_top μ _) hle_union
  have htend_enn : Tendsto (fun N => μ (Ev N)) atTop (𝓝 (μ (⋃ N : ℕ, Ev N))) :=
    MeasureTheory.tendsto_measure_iUnion_atTop hEv_mono
  have htend_real : Tendsto (fun N => μ.real (Ev N)) atTop (𝓝 (μ.real (⋃ N : ℕ, Ev N))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend_enn
  have hunion_le : μ.real (⋃ N : ℕ, Ev N) ≤
      1024 * Real.exp (-∫ t in (3 / 2 : ℝ)..(l - 5 / 2), Real.pi / (sliceAngle V t + 1 / l)) :=
    le_of_tendsto htend_real ((Filter.eventually_ge_atTop N₀).mono fun N hN => hbound_N N (hp₀_in N hN))
  exact hle_real.trans hunion_le

/-- **Inward single-crossing Carleman bound** for any `z₀ ∈ V` with `exp (l - 1) ≤ ‖z₀‖ < exp l`. -/
theorem single_cross_in_carleman {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l : ℝ} (hl : 10 ≤ l) {S' V : Set ℂ}
    (hS'_conn : IsConnected S')
    (hS'_in : (S' ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hS'_out : (S' ∩ (Metric.ball (0 : ℂ) (Real.exp l))ᶜ).Nonempty)
    (hV_open : IsOpen V)
    (hV_sub : V ⊆ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ S')
    {z₀ : ℂ} (hz₀_V : z₀ ∈ V) (hz₀_ge : Real.exp (l - 1) ≤ ‖z₀‖) :
    (P.prod P).real (ReachOpenInOpen V {w ∈ V | ‖w‖ < Real.exp (1 / 2)} z₀) ≤
      1024 * Real.exp (-∫ t in (5 / 2 : ℝ)..(l - 3 / 2), Real.pi / (sliceAngle V t + 1 / l)) := by
  classical
  let μ := P.prod P
  have hl_pos : 0 < l := by linarith
  have hz₀_norm : 1 < ‖z₀‖ ∧ ‖z₀‖ < Real.exp l := (hV_sub hz₀_V).1
  have hz₀_pos : 0 < ‖z₀‖ := zero_lt_one.trans hz₀_norm.1
  set r : ℝ := Real.log ‖z₀‖
  have hr_ge : l - 1 ≤ r := by
    have := Real.log_le_log (Real.exp_pos (l - 1)) hz₀_ge; rwa [Real.log_exp] at this
  have hr_lt : r < l := by
    have := Real.log_lt_log hz₀_pos hz₀_norm.2; rwa [Real.log_exp] at this
  set y₀ : ℝ := Complex.arg z₀
  set p₀ : ℝ × ℝ := (r, y₀)
  have hEp₀ : E p₀ = z₀ := by
    unfold E p₀ r y₀
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hz₀_pos,
      Complex.norm_mul_exp_arg_mul_I]
  let Vt : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < l ∧ E p ∈ V}
  have hVt_open : IsOpen Vt := by
    change IsOpen ({p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | p.1 < l} ∩ E ⁻¹' V))
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter (hV_open.preimage continuous_E))
  have hp₀_Vt : p₀ ∈ Vt := ⟨by linarith, hr_lt, hEp₀.symm ▸ hz₀_V⟩
  let Wt : Set (ℝ × ℝ) := connectedComponentIn Vt p₀
  have hWt_open : IsOpen Wt := hVt_open.connectedComponentIn
  have hWt_sub : Wt ⊆ Vt := connectedComponentIn_subset Vt p₀
  have hinj : Set.InjOn E Wt :=
    exp_injOn_component_avoiding_crossing hl_pos hS'_conn hS'_in hS'_out hV_open hV_sub hp₀_Vt
  have hp₀_Wt : p₀ ∈ Wt := mem_connectedComponentIn hp₀_Vt
  let U : ℕ → Set (ℝ × ℝ) := fun N => interior (⋃ c ∈ gridExhaust Wt N, gridCell ((2 : ℝ)⁻¹ ^ N) c)
  let D : ℕ → Set ℂ := fun N => E '' U N
  let O : ℕ → Set ℂ := fun N => {w ∈ D N | ‖w‖ < Real.exp (1 / 2)}
  let Ev : ℕ → Set Ω := fun N => ReachOpenInOpen (D N) (O N) z₀
  set a : ℝ := 1 - (l - r)
  have ha_nn : 0 ≤ a := by linarith
  have ha_lt1 : a < 1 := by linarith
  set l' : ℝ := l + a
  have hl'_ge : 10 ≤ l' := by linarith
  have hbound_N : ∀ N : ℕ, p₀ ∈ U N →
      μ.real (Ev N) ≤ 1024 * Real.exp (-∫ t in (5 / 2 : ℝ)..(l - 3 / 2), Real.pi / (sliceAngle V t + 1 / l)) := by
    intro N hp₀N
    set h : ℝ := (2 : ℝ)⁻¹ ^ N
    have hh_pos : 0 < h := by dsimp [h]; positivity
    have hUN_open : IsOpen (U N) := isOpen_interior
    have hUN_sub_W : U N ⊆ Wt :=
      interior_subset.trans (Set.iUnion₂_subset fun c hc => (Finset.mem_filter.mp hc).2)
    have hDN_open : IsOpen (D N) := isOpen_image_E hUN_open
    have hON_open : IsOpen (O N) := by
      change IsOpen (D N ∩ {w : ℂ | ‖w‖ < Real.exp (1 / 2)})
      exact hDN_open.inter (isOpen_lt continuous_norm continuous_const)
    let U_harm : Set (ℝ × ℝ) := {p ∈ U N | 1 / 2 < p.1}
    have hUharm_open : IsOpen U_harm := by
      change IsOpen (U N ∩ {p : ℝ × ℝ | 1 / 2 < p.1})
      exact hUN_open.inter (isOpen_lt continuous_const continuous_fst)
    let D_harm : Set ℂ := E '' U_harm
    have hDharm_open : IsOpen D_harm := isOpen_image_E hUharm_open
    have hDharm_sub : D_harm ⊆ D N \ O N := by
      rintro w ⟨p, ⟨hpU, hpx⟩, rfl⟩
      refine ⟨⟨p, hpU, rfl⟩, fun hO => ?_⟩
      have h1 := hO.2; rw [norm_E] at h1
      exact not_lt_of_ge (Real.exp_le_exp.mpr hpx.le) h1
    -- Reflect & shift: `ref q := (l' - q.1, q.2)` maps `(1, y₀) ↦ (r, y₀) = p₀`!
    let ref : ℝ × ℝ → ℝ × ℝ := fun q => (l' - q.1, q.2)
    have href_cont : Continuous ref := (continuous_const.sub continuous_fst).prodMk continuous_snd
    let U_s : Set (ℝ × ℝ) := ref ⁻¹' U_harm
    have hUs_open : IsOpen U_s := hUharm_open.preimage href_cont
    have hK_bdd : Bornology.IsBounded (U N) :=
      ((gridExhaust Wt N).finite_toSet.isCompact_biUnion fun c _ => isCompact_gridCell h c).isBounded.subset interior_subset
    obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall ((0 : ℝ), (0 : ℝ))).mp hK_bdd
    set M : ℝ := max M₀ 0 + 1
    have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right M₀ 0]
    have hUs_sub : U_s ⊆ Set.Ioo (0 : ℝ) l' ×ˢ Set.Ioo (-M) M := by
      rintro ⟨x, y⟩ ⟨hpU, hpx⟩
      have hW := hWt_sub (hUN_sub_W hpU)
      have hbd := Metric.mem_closedBall.mp (hM₀ hpU)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hbd
      have hy_abs : |y| ≤ M₀ := (le_max_right _ _).trans hbd
      refine ⟨⟨by linarith [hW.2.1], by linarith [hpx]⟩, ?_⟩
      exact ⟨by linarith [(abs_le.mp hy_abs).1, le_max_left M₀ 0], by linarith [(abs_le.mp hy_abs).2, le_max_left M₀ 0]⟩
    let v_raw : ℝ × ℝ → ℝ := fun q => μ.real (ReachOpenInOpen (D N) (O N) ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
    let u_raw : ℝ × ℝ → ℝ := fun p => μ.real (ReachOpenInOpen (D N) (O N) (E p))
    let u_s : ℝ × ℝ → ℝ := fun q => u_raw (ref q)
    have hu_bd : ∀ q, 0 ≤ u_s q ∧ u_s q ≤ 1 := fun _ => ⟨measureReal_nonneg, probReal_le_one⟩
    have hu_raw_harm : ∀ p ∈ U_harm, ContDiffAt ℝ 2 u_raw p ∧
        deriv (fun x => deriv (fun x' => u_raw (x', p.2)) x) p.1 +
        deriv (fun y => deriv (fun y' => u_raw (p.1, y')) y) p.2 = 0 := by
      intro p hp
      have hEp_mem : E p ∈ D_harm := ⟨p, hp, rfl⟩
      have hloc := exitProb_contDiff_harmonic_of_local hB hDharm_open (ReachOpenInOpen (D N) (O N))
        ((hDharm_open.measurableSet.preimage measurable_fst).inter (measurableSet_reachOpenInOpen hDN_open hON_open))
        (fun z _ r' _ hball t₀ f hstay => reachOpenInOpen_local (hball.trans hDharm_sub) t₀ f hstay)
        hEp_mem
      have hpb := contDiff_harmonic_pullback_E hloc.1 hloc.2
      have hfun_eq : (fun q : ℝ × ℝ => v_raw ((E q).re, (E q).im)) = u_raw := by
        ext q; simp only [v_raw, u_raw, Complex.re_add_im]
      rwa [hfun_eq] at hpb
    have hu_s_c2 : ∀ q ∈ U_s, ContDiffAt ℝ 2 u_s q := fun q hq =>
      (hu_raw_harm (ref q) hq).1.comp q ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffAt
    have hu_s_harm : ∀ q ∈ U_s,
        deriv (fun x => deriv (fun x' => u_s (x', q.2)) x) q.1 +
        deriv (fun y => deriv (fun y' => u_s (q.1, y')) y) q.2 = 0 := fun q hq => by
      have h1 : (fun x' => u_s (x', q.2)) = (fun x' => u_raw (l' - x', q.2)) := rfl
      have hdx1 : (fun x => deriv (fun x' => u_raw (l' - x', q.2)) x) =
          fun x => -deriv (fun x' => u_raw (x', q.2)) (l' - x) := by
        ext x; exact deriv_comp_const_sub (fun x' => u_raw (x', q.2)) l' x
      have hdx2 : deriv (fun x => deriv (fun x' => u_s (x', q.2)) x) q.1 =
          deriv (fun x => deriv (fun x' => u_raw (x', (ref q).2)) x) (ref q).1 := by
        have hneg : (fun x => -deriv (fun x' => u_raw (x', q.2)) (l' - x)) =
            fun x => (-1 : ℝ) * deriv (fun x' => u_raw (x', q.2)) (l' - x) := by ext x; ring
        rw [h1, hdx1, hneg, deriv_const_mul_field (-1 : ℝ),
          deriv_comp_const_sub (fun x => deriv (fun x' => u_raw (x', q.2)) x) l' q.1]
        ring
      rw [hdx2]
      exact (hu_raw_harm (ref q) hq).2
    have hmargin : 0 < (Real.exp (3 / 4) - Real.exp (1 / 2)) / 2 :=
      half_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
    have hvanish_raw := grid_exitProb_vanish hB hh_pos hWt_open (fun p hp => ⟨⟨(hWt_sub hp).1, (hWt_sub hp).2.1⟩, trivial⟩) hinj
      (gridExhaust Wt N) (fun c hc => (Finset.mem_filter.mp hc).2) hON_open
      (S_p := {p : ℝ × ℝ | 1 ≤ p.1}) (S_q := {q' : ℝ × ℝ | 3 / 4 ≤ q'.1}) hmargin
      (fun q' _ hq'x => Set.disjoint_left.mpr fun w hwB hwO => by
        have h1 : ‖E q'‖ < ‖w‖ + (Real.exp (3 / 4) - Real.exp (1 / 2)) / 2 := by
          have htri := norm_add_le (E q' - w) w
          rw [sub_add_cancel] at htri
          have hd : ‖E q' - w‖ < (Real.exp (3 / 4) - Real.exp (1 / 2)) / 2 := by
            rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hwB
          linarith
        have h2 : Real.exp (3 / 4) ≤ ‖E q'‖ := by rw [norm_E]; exact Real.exp_le_exp.mpr hq'x
        linarith [hwO.2])
      (fun p _ q' _ hdp hpSafe => by
        have h1 : p.1 - q'.1 ≤ dist p q' := by
          rw [Prod.dist_eq, Real.dist_eq]; exact (le_abs_self _).trans (le_max_left _ _)
        change 3 / 4 ≤ q'.1
        change 1 ≤ p.1 at hpSafe
        linarith)
    have hu_s_vanish : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
        ∀ q ∈ U_s, q.1 ≤ l' - 1 → Metric.infDist q U_sᶜ < η → u_s q ≤ δ := by
      intro δ hδ
      obtain ⟨η, hη_pos, hη_lt, hη_bd⟩ := hvanish_raw δ hδ
      refine ⟨η, hη_pos, fun q hq hqx hinf => ?_⟩
      have hUsc_ne : U_sᶜ.Nonempty := by
        refine ⟨(0, 0), fun h0 => ?_⟩
        linarith [(hUs_sub h0).1.1]
      obtain ⟨w, hw_notUs, hdist_qw⟩ := (Metric.infDist_lt_iff hUsc_ne).mp hinf
      have href_dist : dist (ref q) (ref w) = dist q w := by
        simp only [Prod.dist_eq, Real.dist_eq, ref]; congr 1
        rw [show (l' - q.1) - (l' - w.1) = -(q.1 - w.1) by ring, abs_neg]
      have hrefq_x : 1 ≤ (ref q).1 := by dsimp [ref]; linarith
      have hrefw_x : 1 / 2 < (ref w).1 := by
        have h1 : (ref q).1 - (ref w).1 ≤ dist (ref q) (ref w) := by
          rw [Prod.dist_eq, Real.dist_eq]; exact (le_abs_self _).trans (le_max_left _ _)
        linarith [href_dist, hdist_qw, hη_lt]
      have hrefw_notU : ref w ∉ U N := fun hmem => hw_notUs ⟨hmem, hrefw_x⟩
      have hinf_U : Metric.infDist (ref q) (U N)ᶜ < η :=
        lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hrefw_notU) (href_dist.symm ▸ hdist_qw)
      exact hη_bd (ref q) hq.1 hrefq_x hinf_U
    let L' : ℝ → ℝ := Set.indicator (Set.Ioo a l') (fun x => sliceAngle V (l' - x))
    have hL'_meas : Measurable L' :=
      ((measurable_sliceAngle hV_open).comp (measurable_const.sub measurable_id)).indicator measurableSet_Ioo
    have hL'_nn : ∀ x, 0 ≤ L' x := fun x => by
      dsimp only [L']; by_cases hx : x ∈ Set.Ioo a l'
      · rw [Set.indicator_of_mem hx]; exact sliceAngle_nonneg V _
      · rw [Set.indicator_of_notMem hx]
    have hL'_le : ∀ x, L' x ≤ 4 * Real.pi := fun x => by
      dsimp only [L']; by_cases hx : x ∈ Set.Ioo a l'
      · rw [Set.indicator_of_mem hx]; linarith [sliceAngle_le_two_pi V (l' - x), Real.pi_pos]
      · rw [Set.indicator_of_notMem hx]; positivity
    have hL'_slice : ∀ x ∈ Set.Ioo (0 : ℝ) l', volume {y : ℝ | (x, y) ∈ U_s} ≤ ENNReal.ofReal (L' x) := by
      intro x hx
      by_cases hxa : a < x
      · have hmem : x ∈ Set.Ioo a l' := ⟨hxa, hx.2⟩
        dsimp only [L']; rw [Set.indicator_of_mem hmem]
        have hsub_y : {y : ℝ | (x, y) ∈ U_s} ⊆ {y : ℝ | (l' - x, y) ∈ Wt} := fun y hy => hUN_sub_W hy.1
        exact (measure_mono hsub_y).trans (slice_measure_le_sliceAngle hWt_open hinj (fun p hp => (hWt_sub hp).2.2) (l' - x))
      · have hemp : {y : ℝ | (x, y) ∈ U_s} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hy; linarith [(hWt_sub (hUN_sub_W hy.1)).2.1]
        rw [hemp, measure_empty]; exact bot_le
    have h1y₀ : (1, y₀) ∈ U_s := by
      refine ⟨?_, ?_⟩
      · have heq : ref (1, y₀) = p₀ := by ext <;> simp [ref, p₀, l', a]; ring
        rwa [heq]
      · dsimp [ref, l', a]; linarith
    have hcarl := carleman_harmonic_exit_bound_general hl'_ge hM_ge1 hUs_open hUs_sub hUs_open Subset.rfl
      hL'_meas hL'_nn hL'_le hL'_slice hu_bd hu_s_c2 hu_s_harm hu_s_vanish h1y₀
    have hu_val : u_s (1, y₀) = μ.real (Ev N) := by
      have heq : ref (1, y₀) = p₀ := by ext <;> simp [ref, p₀, l', a]; ring
      simp only [u_s, u_raw, heq, hEp₀, Ev]
    rw [hu_val] at hcarl
    have hint_ge : (∫ t in (5 / 2 : ℝ)..(l - 3 / 2), Real.pi / (sliceAngle V t + 1 / l)) ≤
        ∫ t in (3 / 2 : ℝ)..(l' - 5 / 2), Real.pi / (L' t + 1 / l') := by
      have hcongr : ∫ t in (3 / 2 : ℝ)..(l' - 5 / 2), Real.pi / (L' t + 1 / l') =
          ∫ t in (3 / 2 : ℝ)..(l' - 5 / 2), Real.pi / (sliceAngle V (l' - t) + 1 / l') := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        have hmem : t ∈ Set.Ioo a l' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp only [L', Set.indicator_of_mem hmem]
      rw [hcongr, intervalIntegral.integral_comp_sub_left (fun s => Real.pi / (sliceAngle V s + 1 / l')) l']
      have h1 : l' - (l' - 5 / 2) = 5 / 2 := by ring
      have h2 : l' - 3 / 2 = l + a - 3 / 2 := rfl
      rw [h1, h2]
      have hint_mk : ∀ u v : ℝ,
          IntervalIntegrable (fun s => Real.pi / (sliceAngle V s + 1 / l')) volume u v := fun u v => by
        refine IntervalIntegrable.mono_fun' (g := fun _ => Real.pi * l') intervalIntegrable_const ?_ ?_
        · exact (measurable_const.div ((measurable_sliceAngle hV_open).add measurable_const)).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun s => by
            dsimp only
            have hsa := sliceAngle_nonneg V s
            rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le (by positivity))]
            have hden : 1 / l' ≤ sliceAngle V s + 1 / l' := by linarith
            calc Real.pi / (sliceAngle V s + 1 / l') ≤ Real.pi / (1 / l') :=
                  div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
              _ = Real.pi * l' := by field_simp [(show (0 : ℝ) < l' by linarith).ne']
      have hint_c : IntervalIntegrable (fun s => Real.pi / (sliceAngle V s + 1 / l)) volume (5 / 2) (l - 3 / 2) := by
        refine IntervalIntegrable.mono_fun' (g := fun _ => Real.pi * l) intervalIntegrable_const ?_ ?_
        · exact (measurable_const.div ((measurable_sliceAngle hV_open).add measurable_const)).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun s => by
            dsimp only
            have hsa := sliceAngle_nonneg V s
            rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le (by positivity))]
            have hden : 1 / l ≤ sliceAngle V s + 1 / l := by linarith
            calc Real.pi / (sliceAngle V s + 1 / l) ≤ Real.pi / (1 / l) :=
                  div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
              _ = Real.pi * l := by field_simp [hl_pos.ne']
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_mk (5 / 2) (l - 3 / 2)) (hint_mk (l - 3 / 2) (l + a - 3 / 2))]
      have hnn_tail : 0 ≤ ∫ s in (l - 3 / 2)..(l + a - 3 / 2), Real.pi / (sliceAngle V s + 1 / l') :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ =>
          div_nonneg Real.pi_pos.le (add_nonneg (sliceAngle_nonneg V s) (by positivity))
      have hmono_main : (∫ s in (5 / 2 : ℝ)..(l - 3 / 2), Real.pi / (sliceAngle V s + 1 / l)) ≤
          ∫ s in (5 / 2 : ℝ)..(l - 3 / 2), Real.pi / (sliceAngle V s + 1 / l') := by
        refine intervalIntegral.integral_mono_on (by linarith) hint_c (hint_mk (5 / 2) (l - 3 / 2)) fun s _ => ?_
        have hinv : 1 / l' ≤ 1 / l := one_div_le_one_div_of_le hl_pos (by linarith)
        exact div_le_div_of_nonneg_left Real.pi_pos.le
          (add_pos_of_nonneg_of_pos (sliceAngle_nonneg V s) (by positivity)) (by linarith)
      linarith
    exact hcarl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint_ge)) (by norm_num))
  have hEv_mono : Monotone Ev := fun N₁ N₂ hle =>
    reachOpenInOpen_mono (D₁ := D N₁) (D₂ := D N₂) (O₁ := O N₁) (O₂ := O N₂)
      (Set.image_mono (gridExhaust_mono hle))
      (fun _ hw => ⟨Set.image_mono (gridExhaust_mono hle) hw.1, hw.2⟩) z₀
  have hEv_cov_ae : ∀ᵐ f ∂μ, f ∈ ReachOpenInOpen V {w ∈ V | ‖w‖ < Real.exp (1 / 2)} z₀ →
      f ∈ ⋃ N : ℕ, Ev N := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with f hX0 hf
    rcases hf with ⟨t, ht0, htO, htV⟩
    have hnorm1 : ∀ s ∈ Set.Icc (0 : ℝ) t, 1 ≤ ‖Y z₀ f s‖ := fun s hs => ((hV_sub (htV s hs)).1.1).le
    have hY0 : E p₀ = Y z₀ f 0 := by rw [hEp₀, Y, hX0, add_zero]
    obtain ⟨Z, hZ_cont, hZ0, hZE⟩ := exists_lift_E_Icc ht0 (continuous_Y z₀ f).continuousOn hnorm1 hY0
    have hZ_Vt : ∀ s ∈ Set.Icc (0 : ℝ) t, Z s ∈ Vt := fun s hs => by
      have hmemV : E (Z s) ∈ V := by rw [hZE s hs]; exact htV s hs
      have hn : 1 < ‖E (Z s)‖ ∧ ‖E (Z s)‖ < Real.exp l := (hV_sub hmemV).1
      rw [norm_E] at hn
      exact ⟨Real.exp_lt_exp.mp (by simpa using hn.1), Real.exp_lt_exp.mp hn.2, hmemV⟩
    have hZ_Wt : Z '' Set.Icc 0 t ⊆ Wt := by
      have hconn : IsConnected (Z '' Set.Icc 0 t) := (isConnected_Icc ht0).image Z hZ_cont
      have hp0_mem : p₀ ∈ Z '' Set.Icc 0 t := ⟨0, ⟨le_rfl, ht0⟩, hZ0⟩
      have hsub_Vt : Z '' Set.Icc 0 t ⊆ Vt := by rintro _ ⟨s, hs, rfl⟩; exact hZ_Vt s hs
      exact hconn.isPreconnected.subset_connectedComponentIn hp0_mem hsub_Vt
    have hZ_comp : IsCompact (Z '' Set.Icc 0 t) := isCompact_Icc.image_of_continuousOn hZ_cont
    obtain ⟨N, hN⟩ := compact_subset_gridExhaust hWt_open hZ_comp hZ_Wt
    refine Set.mem_iUnion.mpr ⟨N, t, ht0, ?_, fun s hs => ?_⟩
    · exact ⟨⟨Z t, hN ⟨t, ⟨ht0, le_rfl⟩, rfl⟩, hZE t ⟨ht0, le_rfl⟩⟩, htO.2⟩
    · exact ⟨Z s, hN ⟨s, hs, rfl⟩, hZE s hs⟩
  obtain ⟨N₀, hN₀⟩ := compact_subset_gridExhaust hWt_open isCompact_singleton
    (Set.singleton_subset_iff.mpr hp₀_Wt)
  have hp₀_in : ∀ N ≥ N₀, p₀ ∈ U N := fun N hN =>
    gridExhaust_mono hN (hN₀ (Set.mem_singleton p₀))
  have hle_real : μ.real (ReachOpenInOpen V {w ∈ V | ‖w‖ < Real.exp (1 / 2)} z₀) ≤
      μ.real (⋃ N : ℕ, Ev N) := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hEv_cov_ae)
  have htend_real : Tendsto (fun N => μ.real (Ev N)) atTop (𝓝 (μ.real (⋃ N : ℕ, Ev N))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
      (MeasureTheory.tendsto_measure_iUnion_atTop hEv_mono)
  have hunion_le : μ.real (⋃ N : ℕ, Ev N) ≤
      1024 * Real.exp (-∫ t in (5 / 2 : ℝ)..(l - 3 / 2), Real.pi / (sliceAngle V t + 1 / l)) :=
    le_of_tendsto htend_real ((Filter.eventually_ge_atTop N₀).mono fun N hN => hbound_N N (hp₀_in N hN))
  exact hle_real.trans hunion_le

/-! ### 5. Arbitrary-start annulus crossing Carleman bounds (outward and inward) -/

/-- Event that planar BM started at `z` reaches `{‖w‖ ≥ exp l}` while avoiding closed obstacle `K`. -/
def AnnulusAvoidOut (K : Set ℂ) (l : ℝ) (z : ℂ) : Set Ω :=
  {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ Real.exp l ≤ ‖Y z f t‖ ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, Y z f s ∉ K}

/-- Event that planar BM started at `z` reaches `{‖w‖ ≤ 1}` while avoiding closed obstacle `K`. -/
def AnnulusAvoidIn (K : Set ℂ) (_l : ℝ) (z : ℂ) : Set Ω :=
  {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ ‖Y z f t‖ ≤ 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, Y z f s ∉ K}

lemma annulusHitInner_prob_eq {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {z : ℂ} (hz1 : R₁ < ‖z‖) (hz2 : ‖z‖ < R₂) :
    (P.prod P).real (AnnulusHitInner R₁ R₂ z) = 1 - Real.log (‖z‖ / R₁) / Real.log (R₂ / R₁) := by
  let μ := P.prod P
  have hout := annulusExitProb_eq_log hB hR₁ hR hz1 hz2
  have hdisj : Disjoint (AnnulusHitOuter R₁ R₂ z) (AnnulusHitInner R₁ R₂ z) := by
    rw [Set.disjoint_left]
    rintro f ⟨T₁, hT₁0, hT₁stay, hT₁hit⟩ ⟨T₂, hT₂0, hT₂stay, hT₂hit⟩
    rcases lt_trichotomy T₁ T₂ with hlt | rfl | hgt
    · linarith [(hT₂stay T₁ ⟨hT₁0.le, hlt⟩).2]
    · linarith
    · linarith [(hT₁stay T₂ ⟨hT₂0.le, hgt⟩).1]
  have hm_in : MeasurableSet (AnnulusHitInner R₁ R₂ z) := by
    have h := (measurableSet_annulusHitInner hR).preimage
      (measurable_const.prodMk measurable_id : Measurable (fun f : Ω => (z, f)))
    exact h
  have hunion_enn : μ (AnnulusHitOuter R₁ R₂ z ∪ AnnulusHitInner R₁ R₂ z) = 1 := by
    refine le_antisymm prob_le_one ?_
    have hle : μ Set.univ ≤ μ (AnnulusHitOuter R₁ R₂ z ∪ AnnulusHitInner R₁ R₂ z) :=
      measure_mono_ae ((ae_annulusHitOuter_or_inner hB hz1 hz2).mono fun f hf _ => hf)
    rwa [measure_univ] at hle
  rw [measure_union hdisj hm_in] at hunion_enn
  have hsum : μ.real (AnnulusHitOuter R₁ R₂ z) + μ.real (AnnulusHitInner R₁ R₂ z) = 1 := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      hunion_enn, ENNReal.toReal_one]
  linarith

private lemma intervalIntegral_sliceAngle_mono_sub {V : Set ℂ} (hV : IsOpen V)
    {l a b c d : ℝ} (hl : 0 < l) (hab : a ≤ b) (_hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ t in b..c, Real.pi / (sliceAngle V t + 1 / l)) ≤
      ∫ t in a..d, Real.pi / (sliceAngle V t + 1 / l) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t => Real.pi / (sliceAngle V t + 1 / l)) volume u v := fun u v => by
    refine IntervalIntegrable.mono_fun' (g := fun _ => Real.pi * l) intervalIntegrable_const ?_ ?_
    · exact (measurable_const.div ((measurable_sliceAngle hV).add measurable_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        dsimp only
        have hsa := sliceAngle_nonneg V t
        rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le (by positivity))]
        have hden : 1 / l ≤ sliceAngle V t + 1 / l := by linarith
        calc Real.pi / (sliceAngle V t + 1 / l) ≤ Real.pi / (1 / l) :=
              div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
          _ = Real.pi * l := by field_simp [hl.ne']
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a c) (hint c d),
    ← intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b c)]
  have h1 : 0 ≤ ∫ t in a..b, Real.pi / (sliceAngle V t + 1 / l) :=
    intervalIntegral.integral_nonneg hab fun t _ =>
      div_nonneg Real.pi_pos.le (add_nonneg (sliceAngle_nonneg V t) (by positivity))
  have h2 : 0 ≤ ∫ t in c..d, Real.pi / (sliceAngle V t + 1 / l) :=
    intervalIntegral.integral_nonneg hcd fun t _ =>
      div_nonneg Real.pi_pos.le (add_nonneg (sliceAngle_nonneg V t) (by positivity))
  linarith

/-- **Arbitrary-start outward annulus crossing Carleman bound**: for `10 ≤ l`, closed obstacle
`K ⊇ S'` containing a crossing continuum `S'`, and ANY `z` with `‖z‖ ≤ 1`,
`μ.real (AnnulusAvoidOut K l z) ≤ 4096 * l * exp (-∫_{5/2}^{l-5/2} π / (sliceAngle V t + 1/l) dt)`. -/
theorem annulus_outward_crossing_carleman {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l : ℝ} (hl : 10 ≤ l) {S' K : Set ℂ}
    (hS'_conn : IsConnected S')
    (hS'_in : (S' ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hS'_out : (S' ∩ (Metric.ball (0 : ℂ) (Real.exp l))ᶜ).Nonempty)
    (hK_closed : IsClosed K) (hS'_sub_K : S' ⊆ K)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (P.prod P).real (AnnulusAvoidOut K l z) ≤
      4096 * l * Real.exp (-∫ t in (5 / 2 : ℝ)..(l - 5 / 2),
        Real.pi / (sliceAngle ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ K) t + 1 / l)) := by
  let μ := P.prod P
  have hl_pos : 0 < l := by linarith
  let V : Set ℂ := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ K
  have hV_open : IsOpen V := by
    change IsOpen (({w : ℂ | 1 < ‖w‖} ∩ {w : ℂ | ‖w‖ < Real.exp l}) \ K)
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).sdiff hK_closed
  have hV_sub : V ⊆ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ S' :=
    fun w ⟨hw1, hwK⟩ => ⟨hw1, fun hwS => hwK (hS'_sub_K hwS)⟩
  set q : ℝ := 1024 * Real.exp (-∫ t in (5 / 2 : ℝ)..(l - 5 / 2), Real.pi / (sliceAngle V t + 1 / l))
  let Ev_out : ℂ → Set Ω := ReachOpenInOpen Kᶜ {w ∈ Kᶜ | Real.exp (l - 1 / 4) < ‖w‖}
  have hEv_meas : MeasurableSet {p : ℂ × Ω | p.2 ∈ Ev_out p.1} :=
    measurableSet_reachOpenInOpen hK_closed.isOpen_compl
      (by
        change IsOpen (Kᶜ ∩ {w : ℂ | Real.exp (l - 1 / 4) < ‖w‖})
        exact hK_closed.isOpen_compl.inter (isOpen_lt continuous_const continuous_norm))
  let S_sup : Set ℝ := {r : ℝ | ∃ w : ℂ, ‖w‖ < Real.exp (1 / 4) ∧ r = μ.real (Ev_out w)}
  have hS_ne : S_sup.Nonempty := ⟨μ.real (Ev_out 0), 0, by simp [Real.exp_pos], rfl⟩
  have hS_bdd : BddAbove S_sup := ⟨1, by rintro _ ⟨w, _, rfl⟩; exact probReal_le_one⟩
  set M_out : ℝ := sSup S_sup
  have hM_nn : 0 ≤ M_out := le_csSup_of_le hS_bdd hS_ne.some_mem (by
    rcases hS_ne.some_mem with ⟨w, _, hw⟩; rw [hw]; exact measureReal_nonneg)
  have hM_ub : ∀ w : ℂ, ‖w‖ < Real.exp (1 / 4) → μ.real (Ev_out w) ≤ M_out := fun w hw =>
    le_csSup hS_bdd ⟨w, hw, rfl⟩
  -- Step 1: For every `ζ ∈ O_mid = {e^{1/2} < ‖ζ‖ < e^1} \ K`, `μ.real (Ev_out ζ) ≤ q + (1 - 1/(4*l)) * M_out`
  let O_mid : Set ℂ := {ζ : ℂ | Real.exp (1 / 2) < ‖ζ‖ ∧ ‖ζ‖ < Real.exp 1} \ K
  have hOmid_open : IsOpen O_mid :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).sdiff hK_closed
  have hmid_bd : ∀ ζ ∈ O_mid, μ.real (Ev_out ζ) ≤ q + (1 - 1 / (4 * l)) * M_out := by
    intro ζ hζ
    have hζV : ζ ∈ V := ⟨⟨(Real.one_lt_exp_iff.mpr (by norm_num)).trans hζ.1.1,
      hζ.1.2.trans (Real.exp_lt_exp.mpr (by linarith))⟩, hζ.2⟩
    let O_in : Set ℂ := {w : ℂ | ‖w‖ < Real.exp (1 / 4)} \ K
    let Stop₂ : Set ℂ := {w : ℂ | Real.exp (l - 1 / 4) ≤ ‖w‖} ∪ K
    have hOin_open : IsOpen O_in := (isOpen_lt continuous_norm continuous_const).sdiff hK_closed
    have hStop₂_closed : IsClosed Stop₂ := (isClosed_le continuous_const continuous_norm).union hK_closed
    let Case1 : Set Ω := ReachOpenInOpen V {w ∈ V | Real.exp (l - 1 / 2) < ‖w‖} ζ
    let Case2 : Set Ω := {g ∈ Ev_out ζ | X g 0 = 0 ∧
      ∃ s : ℝ, 0 ≤ s ∧ Y ζ g s ∈ O_in ∧ (∀ u ∈ Set.Icc (0 : ℝ) s, Y ζ g u ∉ Stop₂) ∧
        ∀ t₀ : ℝ≥0, (t₀ : ℝ) ≤ s → Y ζ g t₀ ∈ O_in → (∀ u ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), Y ζ g u ∉ Stop₂) →
          shiftMap2 t₀ g ∈ Ev_out (Y ζ g t₀)}
    have hsplit_ae : ∀ᵐ g ∂μ, g ∈ Ev_out ζ → g ∈ Case1 ∪ Case2 := by
      filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 hg
      rcases hg with ⟨t, ht0, htO, htK⟩
      have hcont : Continuous (fun u : ℝ => ‖Y ζ g u‖) := continuous_norm.comp (continuous_Y ζ g)
      set A_hi : Set ℝ := {u ∈ Set.Icc (0 : ℝ) t | Real.exp (l - 1 / 4) ≤ ‖Y ζ g u‖}
      have hA_ne : A_hi.Nonempty := ⟨t, ⟨ht0, le_rfl⟩, htO.2.le⟩
      have hA_closed : IsClosed A_hi := isClosed_Icc.inter (isClosed_le continuous_const hcont)
      set t_star : ℝ := sInf A_hi
      have htstar_mem : t_star ∈ A_hi := hA_closed.csInf_mem hA_ne ⟨0, fun _ (h : _ ∈ A_hi) => h.1.1⟩
      have hY0_lt : ‖Y ζ g 0‖ < Real.exp (l - 1 / 4) := by
        simp only [Y, hX0, add_zero]
        exact hζ.1.2.trans (Real.exp_lt_exp.mpr (by linarith))
      have htstar_pos : 0 < t_star := lt_of_le_of_ne htstar_mem.1.1 fun h0 => by
        have := htstar_mem.2; rw [← h0] at this; linarith
      have hlt_before : ∀ u ∈ Set.Ico (0 : ℝ) t_star, ‖Y ζ g u‖ < Real.exp (l - 1 / 4) := fun u hu => by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (csInf_le ⟨0, fun _ (h : _ ∈ A_hi) => h.1.1⟩ ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩, hge⟩) hu.2
      by_cases hdip : ∃ s ∈ Set.Icc (0 : ℝ) t_star, ‖Y ζ g s‖ < Real.exp (1 / 4)
      · right
        rcases hdip with ⟨s, hs, hs_lt⟩
        have hs_lt_star : s < t_star := lt_of_le_of_ne hs.2 fun heq => by
          have h1 := htstar_mem.2; rw [← heq] at h1
          have h2 : Real.exp (1 / 4) < Real.exp (l - 1 / 4) := Real.exp_lt_exp.mpr (by linarith)
          linarith
        refine ⟨⟨t, ht0, htO, htK⟩, hX0, s, hs.1, ⟨hs_lt, htK s ⟨hs.1, hs.2.trans htstar_mem.1.2⟩⟩, ?_, ?_⟩
        · intro u hu hStop
          rcases hStop with hnorm | hK
          · exact not_lt_of_ge hnorm (hlt_before u ⟨hu.1, hu.2.trans_lt hs_lt_star⟩)
          · exact htK u ⟨hu.1, (hu.2.trans hs.2).trans htstar_mem.1.2⟩ hK
        · intro t₀ ht₀_le _ _
          have ht₀_le_t : (t₀ : ℝ) ≤ t := ht₀_le.trans (hs.2.trans htstar_mem.1.2)
          refine ⟨t - (t₀ : ℝ), sub_nonneg.mpr ht₀_le_t, ?_, fun u hu => ?_⟩
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_le_t), add_sub_cancel]; exact htO
          · rw [Y_shiftMap2 t₀ g hu.1]; exact htK _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
      · left
        push Not at hdip
        have hY0_lt38 : ‖Y ζ g 0‖ < Real.exp (l - 3 / 8) := by
          simp only [Y, hX0, add_zero]; exact hζ.1.2.trans (Real.exp_lt_exp.mpr (by linarith))
        have hmem_ivt : Real.exp (l - 3 / 8) ∈ Set.Icc (‖Y ζ g 0‖) (‖Y ζ g t_star‖) :=
          ⟨hY0_lt38.le, (Real.exp_le_exp.mpr (by linarith)).trans htstar_mem.2⟩
        obtain ⟨t', ht', ht'_eq⟩ := intermediate_value_Icc htstar_pos.le hcont.continuousOn hmem_ivt
        dsimp only at ht'_eq
        have ht'_lt_star : t' < t_star := lt_of_le_of_ne ht'.2 fun heq => by
          have h1 := htstar_mem.2; rw [← heq, ht'_eq] at h1
          exact not_lt_of_ge h1 (Real.exp_lt_exp.mpr (by linarith))
        have hstay_V : ∀ u ∈ Set.Icc (0 : ℝ) t', Y ζ g u ∈ V := fun u hu =>
          ⟨⟨(Real.one_lt_exp_iff.mpr (by norm_num)).trans_le (hdip u ⟨hu.1, hu.2.trans ht'.2⟩),
            (hlt_before u ⟨hu.1, hu.2.trans_lt ht'_lt_star⟩).trans (Real.exp_lt_exp.mpr (by linarith))⟩,
            htK u ⟨hu.1, (hu.2.trans ht'.2).trans htstar_mem.1.2⟩⟩
        refine ⟨t', ht'.1, ⟨hstay_V t' ⟨ht'.1, le_rfl⟩, ?_⟩, hstay_V⟩
        rw [ht'_eq]; exact Real.exp_lt_exp.mpr (by linarith)
    have hcase1_le : μ.real Case1 ≤ q := by
      have h1 := single_cross_out_carleman hB hl hS'_conn hS'_in hS'_out hV_open hV_sub hζV hζ.1.2.le
      have hint := intervalIntegral_sliceAngle_mono_sub hV_open hl_pos (a := 3 / 2) (b := 5 / 2) (c := l - 5 / 2)
        (d := l - 5 / 2) (by norm_num) (by linarith) le_rfl
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint)) (by norm_num))
    have hcase2_le : μ.real Case2 ≤ (1 - 1 / (4 * l)) * M_out := by
      have hsm := strongMarkov_first_hit_open hB hOin_open hStop₂_closed (y := ζ) (After := Ev_out)
        ((hOin_open.measurableSet.preimage measurable_fst).inter hEv_meas)
        hM_nn (fun w hw => hM_ub w hw.1) (Full := Case2) (fun g hg => hg.2.2)
      -- Bound pre-event by `AnnulusHitInner (e^{1/4}) (e^{l - 1/4}) ζ`!
      have hpre_sub : ∀ᵐ g ∂μ, (∃ s : ℝ, 0 ≤ s ∧ Y ζ g s ∈ O_in ∧
            ∀ u ∈ Set.Icc (0 : ℝ) s, Y ζ g u ∉ Stop₂) →
          g ∈ AnnulusHitInner (Real.exp (1 / 4)) (Real.exp (l - 1 / 4)) ζ := by
        filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 ⟨s, hs0, hsO, hsStop⟩
        have hcont : Continuous (fun u : ℝ => ‖ζ + X g u‖) := continuous_norm.comp (continuous_Y ζ g)
        set A_lo : Set ℝ := {u ∈ Set.Icc (0 : ℝ) s | ‖ζ + X g u‖ ≤ Real.exp (1 / 4)}
        have hAlo_ne : A_lo.Nonempty := ⟨s, ⟨hs0, le_rfl⟩, hsO.1.le⟩
        have hAlo_closed : IsClosed A_lo := isClosed_Icc.inter (isClosed_le hcont continuous_const)
        set T : ℝ := sInf A_lo
        have hT_mem : T ∈ A_lo := hAlo_closed.csInf_mem hAlo_ne ⟨0, fun _ (h : _ ∈ A_lo) => h.1.1⟩
        have h0_gt : Real.exp (1 / 4) < ‖ζ + X g 0‖ := by
          rw [hX0, add_zero]; exact (Real.exp_lt_exp.mpr (by norm_num)).trans hζ.1.1
        have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 => by
          have := hT_mem.2; rw [← h0] at this; linarith
        have hgt_before : ∀ u ∈ Set.Ico (0 : ℝ) T, Real.exp (1 / 4) < ‖ζ + X g u‖ := fun u hu => by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (csInf_le ⟨0, fun _ (h : _ ∈ A_lo) => h.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hT_mem.1.2⟩, hle⟩) hu.2
        have hT_eq : ‖ζ + X g T‖ = Real.exp (1 / 4) := by
          refine le_antisymm hT_mem.2 ?_
          have htend : Tendsto (fun u => ‖ζ + X g u‖) (𝓝[<] T) (𝓝 ‖ζ + X g T‖) :=
            hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact ge_of_tendsto htend (by
            filter_upwards [Ioo_mem_nhdsLT hT_pos] with u hu using (hgt_before u ⟨hu.1.le, hu.2⟩).le)
        refine ⟨T, hT_pos, fun u hu => ⟨hgt_before u hu, ?_⟩, hT_eq⟩
        by_contra hge; push Not at hge
        exact hsStop u ⟨hu.1, hu.2.le.trans hT_mem.1.2⟩ (Or.inl hge)
      have hpre_le : μ.real {g : Ω | ∃ s : ℝ, 0 ≤ s ∧ Y ζ g s ∈ O_in ∧
            ∀ u ∈ Set.Icc (0 : ℝ) s, Y ζ g u ∉ Stop₂} ≤ 1 - 1 / (4 * l) := by
        have h1 : μ.real {g : Ω | ∃ s : ℝ, 0 ≤ s ∧ Y ζ g s ∈ O_in ∧
              ∀ u ∈ Set.Icc (0 : ℝ) s, Y ζ g u ∉ Stop₂} ≤
            μ.real (AnnulusHitInner (Real.exp (1 / 4)) (Real.exp (l - 1 / 4)) ζ) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hpre_sub)
        have h2 := annulusHitInner_prob_eq hB (R₁ := Real.exp (1 / 4)) (R₂ := Real.exp (l - 1 / 4))
          (Real.exp_pos (1 / 4)) (Real.exp_lt_exp.mpr (by linarith))
          ((Real.exp_lt_exp.mpr (by norm_num)).trans hζ.1.1)
          (hζ.1.2.trans (Real.exp_lt_exp.mpr (by linarith)))
        rw [h2] at h1
        have hlog_num : 1 / 4 ≤ Real.log (‖ζ‖ / Real.exp (1 / 4)) := by
          have hpos : 0 < ‖ζ‖ := (Real.exp_pos (1 / 2)).trans hζ.1.1
          rw [Real.log_div hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
          have hgt : 1 / 2 < Real.log ‖ζ‖ := by
            have := Real.log_lt_log (Real.exp_pos (1 / 2)) hζ.1.1; rwa [Real.log_exp] at this
          linarith
        have hlog_den : Real.log (Real.exp (l - 1 / 4) / Real.exp (1 / 4)) = l - 1 / 2 := by
          rw [← Real.exp_sub, Real.log_exp]; ring
        rw [hlog_den] at h1
        have hfrac : 1 / (4 * l) ≤ Real.log (‖ζ‖ / Real.exp (1 / 4)) / (l - 1 / 2) := by
          calc 1 / (4 * l) = (1 / 4) / l := by field_simp [hl_pos.ne']
            _ ≤ (1 / 4) / (l - 1 / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
            _ ≤ Real.log (‖ζ‖ / Real.exp (1 / 4)) / (l - 1 / 2) :=
                div_le_div_of_nonneg_right hlog_num (by linarith)
        linarith
      exact hsm.trans (mul_le_mul_of_nonneg_right hpre_le hM_nn)
    have htot : μ.real (Ev_out ζ) ≤ μ.real Case1 + μ.real Case2 :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsplit_ae)).trans (measureReal_union_le _ _)
    linarith
  -- Step 2: For every `w` with `‖w‖ < e^{1/4}`, hitting `O_mid` gives `μ.real (Ev_out w) ≤ q + (1 - 1/(4*l)) * M_out`
  have hM_le : M_out ≤ q + (1 - 1 / (4 * l)) * M_out := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    let Full_w : Set Ω := Ev_out w ∩ {f : Ω | X f 0 = 0}
    have hB_nn : 0 ≤ q + (1 - 1 / (4 * l)) * M_out := by
      have h14 : 1 / (4 * l) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h1m : 0 ≤ 1 - 1 / (4 * l) := by linarith
      positivity
    have hsm := strongMarkov_first_hit_open hB hOmid_open hK_closed (y := w) (After := Ev_out)
      ((hOmid_open.measurableSet.preimage measurable_fst).inter hEv_meas)
      hB_nn
      hmid_bd (Full := Full_w) (fun g ⟨⟨t, ht0, htO, htK⟩, hX0⟩ => by
        have hcont : Continuous (fun u : ℝ => ‖Y w g u‖) := continuous_norm.comp (continuous_Y w g)
        have hY0 : ‖Y w g 0‖ < Real.exp (3 / 4) := by
          have hX0' : X g 0 = 0 := hX0
          rw [Y, hX0', add_zero]; exact hw.trans (Real.exp_lt_exp.mpr (by norm_num))
        have hmem_ivt : Real.exp (3 / 4) ∈ Set.Icc (‖Y w g 0‖) (‖Y w g t‖) :=
          ⟨hY0.le, (Real.exp_le_exp.mpr (by linarith)).trans htO.2.le⟩
        obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc ht0 hcont.continuousOn hmem_ivt
        dsimp only at ht₁_eq
        refine ⟨t₁, ht₁.1, ⟨⟨?_, ?_⟩, htK t₁ ht₁⟩, fun s hs => htK s ⟨hs.1, hs.2.trans ht₁.2⟩,
          fun t₀ ht₀ _ _ => ?_⟩
        · rw [ht₁_eq]; exact Real.exp_lt_exp.mpr (by norm_num)
        · rw [ht₁_eq]; exact Real.exp_lt_exp.mpr (by norm_num)
        · have ht₀_le : (t₀ : ℝ) ≤ t := ht₀.trans ht₁.2
          refine ⟨t - (t₀ : ℝ), sub_nonneg.mpr ht₀_le, ?_, fun u hu => ?_⟩
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_le), add_sub_cancel]; exact htO
          · rw [Y_shiftMap2 t₀ g hu.1]; exact htK _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩)
    have hEq_ae : μ (Ev_out w) ≤ μ Full_w :=
      measure_mono_ae ((ae_X_zero hB.toIsPreBrownianReal).mono fun f hX0 hf => ⟨hf, hX0⟩)
    have h1 : μ.real (Ev_out w) ≤ μ.real Full_w := ENNReal.toReal_mono (measure_ne_top μ _) hEq_ae
    have h2 : μ.real {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y w g t ∈ O_mid ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, Y w g s ∉ K} ≤ 1 :=
      probReal_le_one
    exact h1.trans (hsm.trans (by nlinarith))
  have hM_final : M_out ≤ 4 * l * q := by
    have h1 : (1 / (4 * l)) * M_out ≤ q := by linarith
    have h4l : 0 < 4 * l := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h4l.le
    rw [← mul_assoc, mul_one_div_cancel h4l.ne', one_mul] at h2
    exact h2
  have hsub_ev : AnnulusAvoidOut K l z ⊆ Ev_out z := fun f ⟨t, ht0, htn, htK⟩ =>
    ⟨t, ht0, ⟨htK t ⟨ht0, le_rfl⟩, (Real.exp_lt_exp.mpr (by linarith)).trans_le htn⟩, htK⟩
  have hz_lt : ‖z‖ < Real.exp (1 / 4) := hz.trans_lt (Real.one_lt_exp_iff.mpr (by norm_num))
  have hfinal := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_ev)).trans
    ((hM_ub z hz_lt).trans hM_final)
  change (P.prod P).real (AnnulusAvoidOut K l z) ≤ _ at hfinal
  dsimp only [q, V] at hfinal
  exact hfinal.trans_eq (by ring)

/-- **Arbitrary-start inward annulus crossing Carleman bound**: for `10 ≤ l`, closed obstacle
`K ⊇ S'` containing a crossing continuum `S'`, and ANY `z` with `exp l ≤ ‖z‖`,
`μ.real (AnnulusAvoidIn K l z) ≤ 4096 * l * exp (-∫_{5/2}^{l-5/2} π / (sliceAngle V t + 1/l) dt)`. -/
theorem annulus_inward_crossing_carleman {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l : ℝ} (hl : 10 ≤ l) {S' K : Set ℂ}
    (hS'_conn : IsConnected S')
    (hS'_in : (S' ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hS'_out : (S' ∩ (Metric.ball (0 : ℂ) (Real.exp l))ᶜ).Nonempty)
    (hK_closed : IsClosed K) (hS'_sub_K : S' ⊆ K)
    {z : ℂ} (hz : Real.exp l ≤ ‖z‖) :
    (P.prod P).real (AnnulusAvoidIn K l z) ≤
      4096 * l * Real.exp (-∫ t in (5 / 2 : ℝ)..(l - 5 / 2),
        Real.pi / (sliceAngle ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ K) t + 1 / l)) := by
  let μ := P.prod P
  have hl_pos : 0 < l := by linarith
  let V : Set ℂ := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ K
  have hV_open : IsOpen V := by
    change IsOpen (({w : ℂ | 1 < ‖w‖} ∩ {w : ℂ | ‖w‖ < Real.exp l}) \ K)
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).sdiff hK_closed
  have hV_sub : V ⊆ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp l} \ S' :=
    fun w ⟨hw1, hwK⟩ => ⟨hw1, fun hwS => hwK (hS'_sub_K hwS)⟩
  set q : ℝ := 1024 * Real.exp (-∫ t in (5 / 2 : ℝ)..(l - 5 / 2), Real.pi / (sliceAngle V t + 1 / l))
  let Ev_in : ℂ → Set Ω := ReachOpenInOpen Kᶜ {w ∈ Kᶜ | ‖w‖ < Real.exp (1 / 4)}
  have hEv_meas : MeasurableSet {p : ℂ × Ω | p.2 ∈ Ev_in p.1} :=
    measurableSet_reachOpenInOpen hK_closed.isOpen_compl
      (by
        change IsOpen (Kᶜ ∩ {w : ℂ | ‖w‖ < Real.exp (1 / 4)})
        exact hK_closed.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const))
  let S_sup : Set ℝ := {r : ℝ | ∃ w : ℂ, Real.exp (l - 1 / 4) < ‖w‖ ∧ r = μ.real (Ev_in w)}
  have hS_ne : S_sup.Nonempty := ⟨μ.real (Ev_in ((Real.exp l : ℝ) : ℂ)), ((Real.exp l : ℝ) : ℂ), by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos l)]
    exact Real.exp_lt_exp.mpr (by linarith), rfl⟩
  have hS_bdd : BddAbove S_sup := ⟨1, by rintro _ ⟨w, _, rfl⟩; exact probReal_le_one⟩
  set M_in : ℝ := sSup S_sup
  have hM_nn : 0 ≤ M_in := le_csSup_of_le hS_bdd hS_ne.some_mem (by
    rcases hS_ne.some_mem with ⟨w, _, hw⟩; rw [hw]; exact measureReal_nonneg)
  have hM_ub : ∀ w : ℂ, Real.exp (l - 1 / 4) < ‖w‖ → μ.real (Ev_in w) ≤ M_in := fun w hw =>
    le_csSup hS_bdd ⟨w, hw, rfl⟩
  let O_mid : Set ℂ := {ζ : ℂ | Real.exp (l - 1) < ‖ζ‖ ∧ ‖ζ‖ < Real.exp (l - 1 / 2)} \ K
  have hOmid_open : IsOpen O_mid :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).sdiff hK_closed
  have hmid_bd : ∀ ζ ∈ O_mid, μ.real (Ev_in ζ) ≤ q + (1 - 1 / (4 * l)) * M_in := by
    intro ζ hζ
    have hζV : ζ ∈ V := ⟨⟨(Real.one_lt_exp_iff.mpr (by linarith)).trans hζ.1.1,
      hζ.1.2.trans (Real.exp_lt_exp.mpr (by linarith))⟩, hζ.2⟩
    let O_out : Set ℂ := {w : ℂ | Real.exp (l - 1 / 4) < ‖w‖} \ K
    let Stop₂ : Set ℂ := {w : ℂ | ‖w‖ ≤ Real.exp (1 / 4)} ∪ K
    have hOout_open : IsOpen O_out := (isOpen_lt continuous_const continuous_norm).sdiff hK_closed
    have hStop₂_closed : IsClosed Stop₂ := (isClosed_le continuous_norm continuous_const).union hK_closed
    let Case1 : Set Ω := ReachOpenInOpen V {w ∈ V | ‖w‖ < Real.exp (1 / 2)} ζ
    let Case2 : Set Ω := {g ∈ Ev_in ζ | X g 0 = 0 ∧
      ∃ s : ℝ, 0 ≤ s ∧ Y ζ g s ∈ O_out ∧ (∀ u ∈ Set.Icc (0 : ℝ) s, Y ζ g u ∉ Stop₂) ∧
        ∀ t₀ : ℝ≥0, (t₀ : ℝ) ≤ s → Y ζ g t₀ ∈ O_out → (∀ u ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), Y ζ g u ∉ Stop₂) →
          shiftMap2 t₀ g ∈ Ev_in (Y ζ g t₀)}
    have hsplit_ae : ∀ᵐ g ∂μ, g ∈ Ev_in ζ → g ∈ Case1 ∪ Case2 := by
      filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 hg
      rcases hg with ⟨t, ht0, htO, htK⟩
      have hcont : Continuous (fun u : ℝ => ‖Y ζ g u‖) := continuous_norm.comp (continuous_Y ζ g)
      set A_lo : Set ℝ := {u ∈ Set.Icc (0 : ℝ) t | ‖Y ζ g u‖ ≤ Real.exp (1 / 4)}
      have hA_ne : A_lo.Nonempty := ⟨t, ⟨ht0, le_rfl⟩, htO.2.le⟩
      have hA_closed : IsClosed A_lo := isClosed_Icc.inter (isClosed_le hcont continuous_const)
      set t_star : ℝ := sInf A_lo
      have htstar_mem : t_star ∈ A_lo := hA_closed.csInf_mem hA_ne ⟨0, fun _ (h : _ ∈ A_lo) => h.1.1⟩
      have hY0_gt : Real.exp (1 / 4) < ‖Y ζ g 0‖ := by
        simp only [Y, hX0, add_zero]
        exact (Real.exp_lt_exp.mpr (by linarith)).trans hζ.1.1
      have htstar_pos : 0 < t_star := lt_of_le_of_ne htstar_mem.1.1 fun h0 => by
        have := htstar_mem.2; rw [← h0] at this; linarith
      have hgt_before : ∀ u ∈ Set.Ico (0 : ℝ) t_star, Real.exp (1 / 4) < ‖Y ζ g u‖ := fun u hu => by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le ⟨0, fun _ (h : _ ∈ A_lo) => h.1.1⟩ ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩, hle⟩) hu.2
      by_cases hbump : ∃ s ∈ Set.Icc (0 : ℝ) t_star, Real.exp (l - 1 / 4) < ‖Y ζ g s‖
      · right
        rcases hbump with ⟨s, hs, hs_gt⟩
        have hs_lt_star : s < t_star := lt_of_le_of_ne hs.2 fun heq => by
          have h1 := htstar_mem.2; rw [← heq] at h1
          have h2 : Real.exp (1 / 4) < Real.exp (l - 1 / 4) := Real.exp_lt_exp.mpr (by linarith)
          linarith
        refine ⟨⟨t, ht0, htO, htK⟩, hX0, s, hs.1, ⟨hs_gt, htK s ⟨hs.1, hs.2.trans htstar_mem.1.2⟩⟩, ?_, ?_⟩
        · intro u hu hStop
          rcases hStop with hnorm | hK
          · exact not_lt_of_ge hnorm (hgt_before u ⟨hu.1, hu.2.trans_lt hs_lt_star⟩)
          · exact htK u ⟨hu.1, (hu.2.trans hs.2).trans htstar_mem.1.2⟩ hK
        · intro t₀ ht₀_le _ _
          have ht₀_le_t : (t₀ : ℝ) ≤ t := ht₀_le.trans (hs.2.trans htstar_mem.1.2)
          refine ⟨t - (t₀ : ℝ), sub_nonneg.mpr ht₀_le_t, ?_, fun u hu => ?_⟩
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_le_t), add_sub_cancel]; exact htO
          · rw [Y_shiftMap2 t₀ g hu.1]; exact htK _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
      · left
        push Not at hbump
        have hY0_gt38 : Real.exp (3 / 8) < ‖Y ζ g 0‖ := by
          simp only [Y, hX0, add_zero]; exact (Real.exp_lt_exp.mpr (by linarith)).trans hζ.1.1
        have hmem_ivt : Real.exp (3 / 8) ∈ Set.Icc (‖Y ζ g t_star‖) (‖Y ζ g 0‖) :=
          ⟨htstar_mem.2.trans (Real.exp_le_exp.mpr (by norm_num)), hY0_gt38.le⟩
        obtain ⟨t', ht', ht'_eq⟩ := intermediate_value_Icc' htstar_pos.le hcont.continuousOn hmem_ivt
        dsimp only at ht'_eq
        have ht'_lt_star : t' < t_star := lt_of_le_of_ne ht'.2 fun heq => by
          have h1 := htstar_mem.2; rw [← heq, ht'_eq] at h1
          exact not_lt_of_ge h1 (Real.exp_lt_exp.mpr (by norm_num))
        have hstay_V : ∀ u ∈ Set.Icc (0 : ℝ) t', Y ζ g u ∈ V := fun u hu =>
          ⟨⟨(Real.one_lt_exp_iff.mpr (by norm_num)).trans (hgt_before u ⟨hu.1, hu.2.trans_lt ht'_lt_star⟩),
            (hbump u ⟨hu.1, hu.2.trans ht'.2⟩).trans_lt (Real.exp_lt_exp.mpr (by linarith))⟩,
            htK u ⟨hu.1, (hu.2.trans ht'.2).trans htstar_mem.1.2⟩⟩
        refine ⟨t', ht'.1, ⟨hstay_V t' ⟨ht'.1, le_rfl⟩, ?_⟩, hstay_V⟩
        rw [ht'_eq]; exact Real.exp_lt_exp.mpr (by norm_num)
    have hcase1_le : μ.real Case1 ≤ q := by
      have h1 := single_cross_in_carleman hB hl hS'_conn hS'_in hS'_out hV_open hV_sub hζV hζ.1.1.le
      have hint := intervalIntegral_sliceAngle_mono_sub hV_open hl_pos (a := 5 / 2) (b := 5 / 2)
        (c := l - 5 / 2) (d := l - 3 / 2) le_rfl (by linarith) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint)) (by norm_num))
    have hcase2_le : μ.real Case2 ≤ (1 - 1 / (4 * l)) * M_in := by
      have hsm := strongMarkov_first_hit_open hB hOout_open hStop₂_closed (y := ζ) (After := Ev_in)
        ((hOout_open.measurableSet.preimage measurable_fst).inter hEv_meas)
        hM_nn (fun w hw => hM_ub w hw.1) (Full := Case2) (fun g hg => hg.2.2)
      have hpre_sub : ∀ᵐ g ∂μ, (∃ s : ℝ, 0 ≤ s ∧ Y ζ g s ∈ O_out ∧
            ∀ u ∈ Set.Icc (0 : ℝ) s, Y ζ g u ∉ Stop₂) →
          g ∈ AnnulusHitOuter (Real.exp (1 / 4)) (Real.exp (l - 1 / 4)) ζ := by
        filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 ⟨s, hs0, hsO, hsStop⟩
        have hcont : Continuous (fun u : ℝ => ‖ζ + X g u‖) := continuous_norm.comp (continuous_Y ζ g)
        set A_hi : Set ℝ := {u ∈ Set.Icc (0 : ℝ) s | Real.exp (l - 1 / 4) ≤ ‖ζ + X g u‖}
        have hAhi_ne : A_hi.Nonempty := ⟨s, ⟨hs0, le_rfl⟩, hsO.1.le⟩
        have hAhi_closed : IsClosed A_hi := isClosed_Icc.inter (isClosed_le continuous_const hcont)
        set T : ℝ := sInf A_hi
        have hT_mem : T ∈ A_hi := hAhi_closed.csInf_mem hAhi_ne ⟨0, fun _ (h : _ ∈ A_hi) => h.1.1⟩
        have h0_lt : ‖ζ + X g 0‖ < Real.exp (l - 1 / 4) := by
          rw [hX0, add_zero]; exact hζ.1.2.trans (Real.exp_lt_exp.mpr (by linarith))
        have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 => by
          have := hT_mem.2; rw [← h0] at this; linarith
        have hlt_before : ∀ u ∈ Set.Ico (0 : ℝ) T, ‖ζ + X g u‖ < Real.exp (l - 1 / 4) := fun u hu => by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (csInf_le ⟨0, fun _ (h : _ ∈ A_hi) => h.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hT_mem.1.2⟩, hge⟩) hu.2
        have hT_eq : ‖ζ + X g T‖ = Real.exp (l - 1 / 4) := by
          refine le_antisymm ?_ hT_mem.2
          have htend : Tendsto (fun u => ‖ζ + X g u‖) (𝓝[<] T) (𝓝 ‖ζ + X g T‖) :=
            hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact le_of_tendsto htend (by
            filter_upwards [Ioo_mem_nhdsLT hT_pos] with u hu using (hlt_before u ⟨hu.1.le, hu.2⟩).le)
        refine ⟨T, hT_pos, fun u hu => ⟨?_, hlt_before u hu⟩, hT_eq⟩
        by_contra hle; push Not at hle
        exact hsStop u ⟨hu.1, hu.2.le.trans hT_mem.1.2⟩ (Or.inl hle)
      have hpre_le : μ.real {g : Ω | ∃ s : ℝ, 0 ≤ s ∧ Y ζ g s ∈ O_out ∧
            ∀ u ∈ Set.Icc (0 : ℝ) s, Y ζ g u ∉ Stop₂} ≤ 1 - 1 / (4 * l) := by
        have h1 : μ.real {g : Ω | ∃ s : ℝ, 0 ≤ s ∧ Y ζ g s ∈ O_out ∧
              ∀ u ∈ Set.Icc (0 : ℝ) s, Y ζ g u ∉ Stop₂} ≤
            μ.real (AnnulusHitOuter (Real.exp (1 / 4)) (Real.exp (l - 1 / 4)) ζ) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hpre_sub)
        have h2 := annulusExitProb_eq_log hB (R₁ := Real.exp (1 / 4)) (R₂ := Real.exp (l - 1 / 4))
          (Real.exp_pos (1 / 4)) (Real.exp_lt_exp.mpr (by linarith))
          ((Real.exp_lt_exp.mpr (by linarith)).trans hζ.1.1)
          (hζ.1.2.trans (Real.exp_lt_exp.mpr (by linarith)))
        rw [h2] at h1
        have hlog_num : Real.log (‖ζ‖ / Real.exp (1 / 4)) ≤ l - 3 / 4 := by
          have hpos : 0 < ‖ζ‖ := (Real.exp_pos (l - 1)).trans hζ.1.1
          rw [Real.log_div hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
          have hlt : Real.log ‖ζ‖ < l - 1 / 2 := by
            have := Real.log_lt_log hpos hζ.1.2; rwa [Real.log_exp] at this
          linarith
        have hlog_den : Real.log (Real.exp (l - 1 / 4) / Real.exp (1 / 4)) = l - 1 / 2 := by
          rw [← Real.exp_sub, Real.log_exp]; ring
        rw [hlog_den] at h1
        have hfrac : Real.log (‖ζ‖ / Real.exp (1 / 4)) / (l - 1 / 2) ≤ 1 - 1 / (4 * l) := by
          have hden_pos : (0 : ℝ) < l - 1 / 2 := by linarith
          calc Real.log (‖ζ‖ / Real.exp (1 / 4)) / (l - 1 / 2)
              ≤ (l - 3 / 4) / (l - 1 / 2) := div_le_div_of_nonneg_right hlog_num hden_pos.le
            _ = 1 - (1 / 4) / (l - 1 / 2) := by
                rw [show l - 3 / 4 = (l - 1 / 2) - 1 / 4 by ring, sub_div, div_self hden_pos.ne']
            _ ≤ 1 - (1 / 4) / l := by
                have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4) hden_pos (by linarith : l - 1 / 2 ≤ l)
                linarith
            _ = 1 - 1 / (4 * l) := by field_simp [hl_pos.ne']
        linarith
      exact hsm.trans (mul_le_mul_of_nonneg_right hpre_le hM_nn)
    have htot : μ.real (Ev_in ζ) ≤ μ.real Case1 + μ.real Case2 :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsplit_ae)).trans (measureReal_union_le _ _)
    linarith
  have hM_le : M_in ≤ q + (1 - 1 / (4 * l)) * M_in := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    let Full_w : Set Ω := Ev_in w ∩ {f : Ω | X f 0 = 0}
    have hB_nn : 0 ≤ q + (1 - 1 / (4 * l)) * M_in := by
      have h14 : 1 / (4 * l) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h1m : 0 ≤ 1 - 1 / (4 * l) := by linarith
      positivity
    have hsm := strongMarkov_first_hit_open hB hOmid_open hK_closed (y := w) (After := Ev_in)
      ((hOmid_open.measurableSet.preimage measurable_fst).inter hEv_meas)
      hB_nn
      hmid_bd (Full := Full_w) (fun g ⟨⟨t, ht0, htO, htK⟩, hX0⟩ => by
        have hcont : Continuous (fun u : ℝ => ‖Y w g u‖) := continuous_norm.comp (continuous_Y w g)
        have hY0 : Real.exp (l - 3 / 4) < ‖Y w g 0‖ := by
          have hX0' : X g 0 = 0 := hX0
          rw [Y, hX0', add_zero]; exact (Real.exp_lt_exp.mpr (by linarith)).trans hw
        have hmem_ivt : Real.exp (l - 3 / 4) ∈ Set.Icc (‖Y w g t‖) (‖Y w g 0‖) :=
          ⟨htO.2.le.trans (Real.exp_le_exp.mpr (by linarith)), hY0.le⟩
        obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc' ht0 hcont.continuousOn hmem_ivt
        dsimp only at ht₁_eq
        refine ⟨t₁, ht₁.1, ⟨⟨?_, ?_⟩, htK t₁ ht₁⟩, fun s hs => htK s ⟨hs.1, hs.2.trans ht₁.2⟩,
          fun t₀ ht₀ _ _ => ?_⟩
        · rw [ht₁_eq]; exact Real.exp_lt_exp.mpr (by linarith)
        · rw [ht₁_eq]; exact Real.exp_lt_exp.mpr (by linarith)
        · have ht₀_le : (t₀ : ℝ) ≤ t := ht₀.trans ht₁.2
          refine ⟨t - (t₀ : ℝ), sub_nonneg.mpr ht₀_le, ?_, fun u hu => ?_⟩
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_le), add_sub_cancel]; exact htO
          · rw [Y_shiftMap2 t₀ g hu.1]; exact htK _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩)
    have hEq_ae : μ (Ev_in w) ≤ μ Full_w :=
      measure_mono_ae ((ae_X_zero hB.toIsPreBrownianReal).mono fun f hX0 hf => ⟨hf, hX0⟩)
    have h1 : μ.real (Ev_in w) ≤ μ.real Full_w := ENNReal.toReal_mono (measure_ne_top μ _) hEq_ae
    have h2 : μ.real {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y w g t ∈ O_mid ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, Y w g s ∉ K} ≤ 1 :=
      probReal_le_one
    exact h1.trans (hsm.trans (by nlinarith))
  have hM_final : M_in ≤ 4 * l * q := by
    have h1 : (1 / (4 * l)) * M_in ≤ q := by linarith
    have h4l : 0 < 4 * l := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h4l.le
    rw [← mul_assoc, mul_one_div_cancel h4l.ne', one_mul] at h2
    exact h2
  have hsub_ev : AnnulusAvoidIn K l z ⊆ Ev_in z := fun f ⟨t, ht0, htn, htK⟩ =>
    ⟨t, ht0, ⟨htK t ⟨ht0, le_rfl⟩, htn.trans_lt (Real.one_lt_exp_iff.mpr (by norm_num))⟩, htK⟩
  have hz_gt : Real.exp (l - 1 / 4) < ‖z‖ := (Real.exp_lt_exp.mpr (by linarith)).trans_le hz
  have hfinal := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_ev)).trans
    ((hM_ub z hz_gt).trans hM_final)
  change (P.prod P).real (AnnulusAvoidIn K l z) ≤ _ at hfinal
  dsimp only [q, V] at hfinal
  exact hfinal.trans_eq (by ring)

end

end Conjectures.BrownianBuriedPoints.LandingCarlemanAnnulus