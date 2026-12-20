import Conjectures.BrownianBuriedPoints.Landing.HarmonicLaw
import Conjectures.BrownianBuriedPoints.Landing.CarlemanLift
import Conjectures.BrownianBuriedPoints.Landing.CarlemanAnnulus
import Conjectures.BrownianBuriedPoints.Avoidance.AnnulusExit
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingPassReduction

open Complex Set Topology Filter Metric MeasureTheory ProbabilityTheory
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open Conjectures.BrownianBuriedPoints.AvoidanceAnnulusExit
open Conjectures.BrownianBuriedPoints.LandingAux
open Conjectures.BrownianBuriedPoints.LandingHarmonicLaw
open Conjectures.BrownianBuriedPoints.LandingCarlemanAnnulus
open scoped ENNReal NNReal Real

noncomputable section

/-! ### 1. Shifted annulus exit probabilities -/

private lemma exp_one_gt_two_pt_six : (2.6 : ℝ) < Real.exp 1 := by
  have h4 : (65 / 64 : ℝ) ≤ Real.exp (1 / 64) := by linarith [Real.add_one_le_exp (1 / 64 : ℝ)]
  have h5 : (65 / 64 : ℝ) ^ 64 ≤ Real.exp 1 := by
    rw [show (1 : ℝ) = ((64 : ℕ) : ℝ) * (1 / 64) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h4 64
  exact lt_of_lt_of_le (by norm_num) h5

private lemma exp_one_lt_two_pt_eight : Real.exp 1 < 2.77 := by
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

private lemma annulusHitInner_prob_eq_shifted {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {c z : ℂ}
    (hz1 : R₁ < dist z c) (hz2 : dist z c < R₂) :
    (P.prod P).real (AnnulusHitInner R₁ R₂ (z - c)) =
      1 - Real.log (dist z c / R₁) / Real.log (R₂ / R₁) := by
  rw [dist_eq_norm]
  exact annulusHitInner_prob_eq hB hR₁ hR (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm])

/-! ### 2. Measurability helper for closed-interval avoidance -/

private lemma measurableSet_avoid_Icc_rat {K : Set ℂ} (hK : IsClosed K) (a b : ℚ) (hab : (a : ℝ) ≤ (b : ℝ)) :
    MeasurableSet {p : ℂ × Ω | ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), Y p.1 p.2 t ∉ K} := by
  by_cases hemp : K = ∅
  · simp [hemp]
  · have hne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have heq : {p : ℂ × Ω | ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), Y p.1 p.2 t ∉ K} =
        ⋃ m : ℕ, ⋂ r : ℚ, ⋂ (_ : (a : ℝ) ≤ (r : ℝ)), ⋂ (_ : (r : ℝ) ≤ (b : ℝ)),
          {p : ℂ × Ω | 1 / ((m : ℝ) + 1) ≤ Metric.infDist (Y p.1 p.2 (r : ℝ)) K} := by
      ext ⟨z, f⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hns
        have hcont : Continuous (fun s : ℝ => Metric.infDist (Y z f s) K) :=
          (Metric.continuous_infDist_pt K).comp (continuous_Y z f)
        obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(a : ℝ), le_rfl, hab⟩ hcont.continuousOn
        have hpos : 0 < Metric.infDist (Y z f s₀) K :=
          (hK.notMem_iff_infDist_pos hne).mp (hns s₀ hs₀)
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / Metric.infDist (Y z f s₀) K)
        refine ⟨m, fun r hra hrb => ?_⟩
        have h1 : 1 / ((m : ℝ) + 1) < Metric.infDist (Y z f s₀) K := by
          rw [div_lt_iff₀ (by positivity)]; have h2 := (div_lt_iff₀ hpos).mp hm; nlinarith
        exact h1.le.trans (hmin ⟨hra, hrb⟩)
      · rintro ⟨m, hm⟩ t ht htK
        rcases eq_or_lt_of_le hab with heq_ab | hlt_ab
        · have hta : t = (a : ℝ) := le_antisymm (heq_ab ▸ ht.2) ht.1
          subst hta
          have h1 := hm a le_rfl hab
          rw [Metric.infDist_zero_of_mem htK] at h1
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        · let g : ℝ → ℝ := fun u => -Metric.infDist (Y z f ((a : ℝ) + u)) K
          have hg_cont : Continuous g :=
            ((Metric.continuous_infDist_pt K).comp ((continuous_Y z f).comp (continuous_const.add continuous_id))).neg
          have hle := AvoidanceRotationalTube.le_on_Icc_of_rat hg_cont (sub_pos.mpr hlt_ab)
            (fun r hr0 hrb => by
              dsimp only [g]
              have hr_a : (a : ℝ) ≤ ((a + r : ℚ) : ℝ) := by push_cast; linarith
              have hr_b : ((a + r : ℚ) : ℝ) ≤ (b : ℝ) := by push_cast; linarith
              have h := hm (a + r) hr_a hr_b
              push_cast at h; exact neg_le_neg h)
            (t - (a : ℝ)) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
          dsimp only [g] at hle
          rw [add_sub_cancel, Metric.infDist_zero_of_mem htK, neg_zero] at hle
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
    rw [heq]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const
        ((Metric.continuous_infDist_pt K).measurable.comp (measurable_Y_eval (r : ℝ)))

/-! ### 3. Outward `passEvent` reduction via Strong Markov `sSup` bootstrap -/

/-- Open-excursion proxy containing `passEvent S c s R z` and shift-invariant on `ball c (3*s/2)`. -/
private def PassOutAux (S : Set ℂ) (c : ℂ) (s R : ℝ) (z : ℂ) : Set Ω :=
  {g : Ω | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
    dist (Y z g a) c < 3 * s / 2 ∧ R / 2 < dist (Y z g b) c ∧
    (∀ t ∈ Set.Icc (0 : ℝ) b, dist (Y z g t) c < R) ∧
    (∀ t ∈ Set.Icc a b, Y z g t ∉ S)}

private lemma measurableSet_passOutAux {S : Set ℂ} (hS : IsClosed S) (c : ℂ) (s R : ℝ) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ PassOutAux S c s R p.1} := by
  have hStop_cl : IsClosed {w : ℂ | R ≤ dist w c} := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have heq : {p : ℂ × Ω | p.2 ∈ PassOutAux S c s R p.1} =
      ⋃ q₁ : ℚ, ⋃ (_ : 0 ≤ (q₁ : ℝ)), ⋃ q₂ : ℚ, ⋃ (_ : (q₁ : ℝ) < (q₂ : ℝ)),
        {p : ℂ × Ω | dist (Y p.1 p.2 (q₁ : ℝ)) c < 3 * s / 2} ∩
        {p : ℂ × Ω | R / 2 < dist (Y p.1 p.2 (q₂ : ℝ)) c} ∩
        {p : ℂ × Ω | ∀ t ∈ Set.Icc ((0 : ℚ) : ℝ) (q₂ : ℝ), Y p.1 p.2 t ∉ {w : ℂ | R ≤ dist w c}} ∩
        {p : ℂ × Ω | ∀ t ∈ Set.Icc (q₁ : ℝ) (q₂ : ℝ), Y p.1 p.2 t ∉ S} := by
    ext ⟨z, g⟩
    simp only [PassOutAux, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc,
      Rat.cast_zero, not_le]
    constructor
    · rintro ⟨a, b, ha0, hab, ha_lt, hb_gt, hltR, hnotS⟩
      have hcont : Continuous (fun t : ℝ => dist (Y z g t) c) := (continuous_Y z g).dist continuous_const
      have hop1 : IsOpen {t : ℝ | dist (Y z g t) c < 3 * s / 2} := isOpen_lt hcont continuous_const
      have hop2 : IsOpen {t : ℝ | R / 2 < dist (Y z g t) c} := isOpen_lt continuous_const hcont
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hop1 a ha_lt
      obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hop2 b hb_gt
      set δ : ℝ := min (min δ₁ δ₂) ((b - a) / 3)
      have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (lt_add_of_pos_right a hδ_pos)
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (sub_lt_self b hδ_pos)
      have hq₁_lt_q₂ : (q₁ : ℝ) < (q₂ : ℝ) := by
        have : δ ≤ (b - a) / 3 := min_le_right _ _; linarith
      refine ⟨q₁, ha0.trans hq₁a.le, q₂, hq₁_lt_q₂, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · apply hb₁; rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq₁a)]
        have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _); linarith
      · apply hb₂; rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hq₂b), neg_sub]
        have : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _); linarith
      · intro t ht; exact hltR t ⟨ht.1, ht.2.trans hq₂b.le⟩
      · intro t ht; exact hnotS t ⟨hq₁a.le.trans ht.1, ht.2.trans hq₂b.le⟩
    · rintro ⟨q₁, hq₁0, q₂, hq₁₂, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      exact ⟨q₁, q₂, hq₁0, hq₁₂, h1, h2, fun t ht => h3 t ht, fun t ht => h4 t ht⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q₁ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun q₂ => MeasurableSet.iUnion fun hq₁₂ => ?_
  refine ((measurableSet_lt ((measurable_Y_eval (q₁ : ℝ)).dist measurable_const) measurable_const).inter
    (measurableSet_lt measurable_const ((measurable_Y_eval (q₂ : ℝ)).dist measurable_const))).inter ?_ |>.inter ?_
  · by_cases h02 : ((0 : ℚ) : ℝ) ≤ (q₂ : ℝ)
    · exact measurableSet_avoid_Icc_rat hStop_cl 0 q₂ h02
    · have hemp : {p : ℂ × Ω | ∀ t ∈ Set.Icc ((0 : ℚ) : ℝ) (q₂ : ℝ), Y p.1 p.2 t ∉ {w : ℂ | R ≤ dist w c}} = Set.univ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro t ht; linarith [ht.1, ht.2]
      rw [hemp]; exact MeasurableSet.univ
  · exact measurableSet_avoid_Icc_rat hS q₁ q₂ hq₁₂.le

/-- **Outward `passEvent` reduction:** for `10 ≤ log (R / s)`, `passEvent S c s R y` (from `dist y c ≤ s`)
is bounded by `4 * log (R / s)` times the supremum of `AEvent S (sphere c (R / 2))` over `closedBall c (8 * s)`. -/
theorem passEvent_out_le_of_AEvent {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS : IsClosed S) {c : ℂ} {s R : ℝ}
    (hs : 0 < s) (hsR : s < R) (hl : 10 ≤ Real.log (R / s))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hA : ∀ z : ℂ, dist z c ≤ 8 * s → (P.prod P).real (AEvent S (Metric.sphere c (R / 2)) z) ≤ B)
    {y : ℂ} (hy : dist y c ≤ s) :
    (P.prod P).real (passEvent S c s R y) ≤ 4 * Real.log (R / s) * B := by
  let μ := P.prod P
  set l : ℝ := Real.log (R / s)
  have hR_pos : 0 < R := hs.trans hsR
  have hR_gt : 1000 * s < R := by
    have hexp10 : (1000 : ℝ) < Real.exp 10 := by
      have h1 : (2.6 : ℝ) < Real.exp 1 := exp_one_gt_two_pt_six
      have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (1000 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
    have hRs : Real.exp 10 ≤ R / s := by
      have h1 := Real.exp_le_exp.mpr hl; rwa [Real.exp_log (div_pos hR_pos hs)] at h1
    exact (lt_div_iff₀ hs).mp (hexp10.trans_le hRs)
  let O_in : Set ℂ := Metric.ball c (3 * s / 2)
  let O_out : Set ℂ := {w : ℂ | 2 * s < dist w c ∧ dist w c < 4 * s}
  let StopR : Set ℂ := {w : ℂ | R ≤ dist w c}
  have hOin_open : IsOpen O_in := Metric.isOpen_ball
  have hOout_open : IsOpen O_out :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hStopR_closed : IsClosed StopR := isClosed_le continuous_const (continuous_id.dist continuous_const)
  -- `passEvent S c s R y ⊆ PassOutAux S c s R y` a.e.
  have hpass_sub : ∀ᵐ g ∂μ, g ∈ passEvent S c s R y → g ∈ PassOutAux S c s R y := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 ⟨a, b, ha0, hab, ha_eq, hb_eq, hnoR, hopen⟩
    have hcont : Continuous (fun t : ℝ => dist (Y y g t) c) := (continuous_Y y g).dist continuous_const
    have hltR_Ico : ∀ t ∈ Set.Ico (0 : ℝ) b, dist (Y y g t) c < R := by
      intro t ht
      by_contra hge; push Not at hge
      have hgt : R < dist (Y y g t) c := lt_of_le_of_ne hge (hnoR t ht).symm
      have h0 : dist (Y y g 0) c ≤ s := by simpa [Y, hX0] using hy
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht.1 hcont.continuousOn ⟨by linarith, hgt.le⟩
      exact hnoR u ⟨hu.1, hu.2.trans_lt ht.2⟩ hu_eq
    have hmem_a : 5 * s / 4 ∈ Set.Icc (dist (Y y g a) c) (dist (Y y g b) c) := by
      rw [ha_eq, hb_eq]; constructor <;> linarith
    obtain ⟨a', ha', ha'_eq⟩ := intermediate_value_Icc hab.le hcont.continuousOn hmem_a
    dsimp only at ha'_eq
    have ha'_gt : a < a' := lt_of_le_of_ne ha'.1 fun h => by rw [← h, ha_eq] at ha'_eq; linarith
    have ha'_lt : a' < b := lt_of_le_of_ne ha'.2 fun h => by rw [h, hb_eq] at ha'_eq; linarith
    have hmem_b : 3 * R / 4 ∈ Set.Icc (dist (Y y g a') c) (dist (Y y g b) c) := by
      rw [ha'_eq, hb_eq]; constructor <;> linarith
    obtain ⟨b', hb', hb'_eq⟩ := intermediate_value_Icc ha'_lt.le hcont.continuousOn hmem_b
    dsimp only at hb'_eq
    have hb'_gt : a' < b' := lt_of_le_of_ne hb'.1 fun h => by rw [← h, ha'_eq] at hb'_eq; linarith
    have hb'_lt : b' < b := lt_of_le_of_ne hb'.2 fun h => by rw [h, hb_eq] at hb'_eq; linarith
    refine ⟨a', b', ha0.trans ha'_gt.le, hb'_gt, by rw [ha'_eq]; linarith, by rw [hb'_eq]; linarith,
      fun t ht => hltR_Ico t ⟨ht.1, ht.2.trans_lt hb'_lt⟩,
      fun t ht => (hopen t ⟨ha'_gt.trans_le ht.1, ht.2.trans_lt hb'_lt⟩).2⟩
  -- Define `M := sSup_{z ∈ O_in} μ.real (PassOutAux z)`
  set M : ℝ := sSup ((fun z => μ.real (PassOutAux S c s R z)) '' O_in)
  have hM_bdd : BddAbove ((fun z => μ.real (PassOutAux S c s R z)) '' O_in) :=
    ⟨1, by rintro _ ⟨_, _, rfl⟩; exact probReal_le_one⟩
  have hM_ne : ((fun z => μ.real (PassOutAux S c s R z)) '' O_in).Nonempty :=
    ⟨μ.real (PassOutAux S c s R c), c, Metric.mem_ball_self (by positivity), rfl⟩
  have hM_ub : ∀ z ∈ O_in, μ.real (PassOutAux S c s R z) ≤ M := fun z hz =>
    le_csSup hM_bdd ⟨z, hz, rfl⟩
  have hM_nn : 0 ≤ M := measureReal_nonneg.trans (hM_ub c (Metric.mem_ball_self (by positivity)))
  -- Bound on `O_out`: `μ.real (PassOutAux w) ≤ (1 - log (4 / 3) / l) * M`
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hOout_aux : ∀ w ∈ O_out, μ.real (PassOutAux S c s R w) ≤ (1 - Real.log (4 / 3) / l) * M := by
    intro w hw
    have hsm := strongMarkov_first_hit_open hB hOin_open hStopR_closed (y := w) (After := PassOutAux S c s R)
      ((hOin_open.measurableSet.preimage measurable_fst).inter (measurableSet_passOutAux hS c s R))
      hM_nn hM_ub (Full := PassOutAux S c s R w) (fun g ⟨a, b, ha0, hab, ha_lt, hb_gt, hltR, hnotS⟩ => by
        refine ⟨a, ha0, ha_lt, fun u hu hStop => not_lt_of_ge hStop (hltR u ⟨hu.1, hu.2.trans hab.le⟩), ?_⟩
        intro t₀ ht₀_le ht₀_in _
        have ht₀_lt_b : (t₀ : ℝ) < b := ht₀_le.trans_lt hab
        refine ⟨a - (t₀ : ℝ), b - (t₀ : ℝ), sub_nonneg.mpr ht₀_le, sub_lt_sub_right hab _, ?_, ?_, ?_, ?_⟩
        · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_le), add_sub_cancel]; exact ha_lt
        · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_lt_b.le), add_sub_cancel]; exact hb_gt
        · intro u hu; rw [Y_shiftMap2 t₀ g hu.1]; exact hltR _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
        · intro u hu; rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_le |>.trans hu.1)]
          exact hnotS _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    -- Bound pre-event by `AnnulusHitInner (3 * s / 2) R (w - c)`
    have hpre_sub : ∀ᵐ g ∂μ, (∃ t : ℝ, 0 ≤ t ∧ Y w g t ∈ O_in ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y w g u ∉ StopR) →
        g ∈ AnnulusHitInner (3 * s / 2) R (w - c) := by
      filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 ⟨t, ht0, htIn, htStop⟩
      have hcont : Continuous (fun u : ℝ => ‖(w - c) + X g u‖) :=
        continuous_norm.comp (continuous_const.add (continuous_X g))
      have hnorm_eq : ∀ u : ℝ, ‖(w - c) + X g u‖ = dist (Y w g u) c := fun u => by
        rw [dist_eq_norm]; unfold Y; congr 1; ring
      set A_lo : Set ℝ := {u ∈ Set.Icc (0 : ℝ) t | ‖(w - c) + X g u‖ ≤ 3 * s / 2}
      have hAne : A_lo.Nonempty := ⟨t, ⟨ht0, le_rfl⟩, by rw [hnorm_eq]; exact htIn.le⟩
      have hAcl : IsClosed A_lo := isClosed_Icc.inter (isClosed_le hcont continuous_const)
      set T : ℝ := sInf A_lo
      have hT_mem : T ∈ A_lo := hAcl.csInf_mem hAne ⟨0, fun _ (h : _ ∈ A_lo) => h.1.1⟩
      have h0_gt : 3 * s / 2 < ‖(w - c) + X g 0‖ := by rw [hnorm_eq, Y, hX0, add_zero]; linarith [hw.1]
      have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 => by rw [← h0] at hT_mem; linarith [hT_mem.2]
      have hgt_before : ∀ u ∈ Set.Ico (0 : ℝ) T, 3 * s / 2 < ‖(w - c) + X g u‖ := fun u hu => by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le ⟨0, fun _ (h : _ ∈ A_lo) => h.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hT_mem.1.2⟩, hle⟩) hu.2
      have hT_eq : ‖(w - c) + X g T‖ = 3 * s / 2 := by
        refine le_antisymm hT_mem.2 ?_
        have htend : Tendsto (fun u => ‖(w - c) + X g u‖) (𝓝[<] T) (𝓝 ‖(w - c) + X g T‖) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with u hu using (hgt_before u ⟨hu.1.le, hu.2⟩).le)
      refine ⟨T, hT_pos, fun u hu => ⟨hgt_before u hu, ?_⟩, hT_eq⟩
      rw [hnorm_eq]; by_contra hge; push Not at hge
      exact htStop u ⟨hu.1, hu.2.le.trans hT_mem.1.2⟩ hge
    have hpre_le : μ.real {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y w g t ∈ O_in ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y w g u ∉ StopR} ≤
        1 - Real.log (4 / 3) / l := by
      have h1 : μ {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y w g t ∈ O_in ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y w g u ∉ StopR} ≤
          μ (AnnulusHitInner (3 * s / 2) R (w - c)) := measure_mono_ae hpre_sub
      have h2 := ENNReal.toReal_mono (measure_ne_top μ _) h1
      change μ.real _ ≤ (P.prod P).real (AnnulusHitInner (3 * s / 2) R (w - c)) at h2
      rw [annulusHitInner_prob_eq_shifted hB (by positivity) (by linarith) (by linarith [hw.1]) (by linarith [hw.2])] at h2
      have hlog_num : Real.log (4 / 3) ≤ Real.log (dist w c / (3 * s / 2)) := by
        apply Real.log_le_log (by norm_num)
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [hw.1]
      have hlog_den_pos : 0 < Real.log (R / (3 * s / 2)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
      have hlog_den_le : Real.log (R / (3 * s / 2)) ≤ l :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hR_pos.le hs (by linarith))
      have hdiv : Real.log (4 / 3) / l ≤ Real.log (dist w c / (3 * s / 2)) / Real.log (R / (3 * s / 2)) :=
        calc Real.log (4 / 3) / l ≤ Real.log (4 / 3) / Real.log (R / (3 * s / 2)) :=
              div_le_div_of_nonneg_left hlog43_pos.le hlog_den_pos hlog_den_le
          _ ≤ Real.log (dist w c / (3 * s / 2)) / Real.log (R / (3 * s / 2)) :=
              div_le_div_of_nonneg_right hlog_num hlog_den_pos.le
      linarith
    exact hsm.trans (mul_le_mul_of_nonneg_right hpre_le hM_nn)
  -- Define `HitA w := ReachOpenInOpen Sᶜ {w' | R / 2 < dist w' c} w`
  let HitA : ℂ → Set Ω := ReachOpenInOpen Sᶜ {w' : ℂ | R / 2 < dist w' c}
  have hHitA_meas : MeasurableSet {p : ℂ × Ω | p.2 ∈ HitA p.1} :=
    measurableSet_reachOpenInOpen hS.isOpen_compl (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have hHitA_le : ∀ w ∈ O_out, μ.real (HitA w) ≤ B := fun w hw => by
    have hsub : ∀ᵐ g ∂μ, g ∈ HitA w → g ∈ AEvent S (Metric.sphere c (R / 2)) w := by
      filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 ⟨t, ht0, ht_gt, hnotS⟩
      have hcont : Continuous (fun u : ℝ => dist (Y w g u) c) := (continuous_Y w g).dist continuous_const
      have h0 : dist (Y w g 0) c < R / 2 := by rw [Y, hX0, add_zero]; linarith [hw.2]
      obtain ⟨t', ht', ht'_eq⟩ := intermediate_value_Icc ht0 hcont.continuousOn ⟨h0.le, ht_gt.le⟩
      refine ⟨t', ht'.1, ht'_eq, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨u, hu, rfl⟩ huS
      exact hnotS u ⟨hu.1, hu.2.le.trans ht'.2⟩ huS
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans (hA w (by linarith [hw.2]))
  -- Step 1: for every `z ∈ O_in`, `μ.real (PassOutAux z) ≤ B + (1 - log (4 / 3) / l) * M`
  let After₁ : ℂ → Set Ω := fun w => PassOutAux S c s R w ∪ HitA w
  have hAfter₁_meas : MeasurableSet {p : ℂ × Ω | p.1 ∈ O_out ∧ p.2 ∈ After₁ p.1} :=
    (hOout_open.measurableSet.preimage measurable_fst).inter
      ((measurableSet_passOutAux hS c s R).union hHitA_meas)
  have hAfter₁_le : ∀ w ∈ O_out, μ.real (After₁ w) ≤ B + (1 - Real.log (4 / 3) / l) * M := fun w hw => by
    have h1 : μ.real (After₁ w) ≤ μ.real (PassOutAux S c s R w) + μ.real (HitA w) := measureReal_union_le _ _
    linarith [hOout_aux w hw, hHitA_le w hw]
  have hM_step : ∀ z ∈ O_in, μ.real (PassOutAux S c s R z) ≤ B + (1 - Real.log (4 / 3) / l) * M := by
    intro z hz
    have hsub : ∀ᵐ g ∂μ, g ∈ PassOutAux S c s R z → g ∈ PassOutAux S c s R z ∧ X g 0 = 0 := by
      filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 hg using ⟨hg, hX0⟩
    have heq_m : μ.real (PassOutAux S c s R z) ≤ μ.real {g ∈ PassOutAux S c s R z | X g 0 = 0} :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
    have hB_rhs_nn : 0 ≤ B + (1 - Real.log (4 / 3) / l) * M := by
      have h1 : Real.log (4 / 3) < 1 := by
        calc Real.log (4 / 3) < 4 / 3 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
          _ < 1 := by norm_num
      have h2 : Real.log (4 / 3) / l ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    have hsm := strongMarkov_first_hit_open hB hOout_open hStopR_closed (y := z) hAfter₁_meas hB_rhs_nn hAfter₁_le
      (Full := {g ∈ PassOutAux S c s R z | X g 0 = 0})
      (fun g ⟨⟨a, b, ha0, hab, ha_lt, hb_gt, hltR, hnotS⟩, hX0⟩ => by
        have hcont : Continuous (fun u : ℝ => dist (Y z g u) c) := (continuous_Y z g).dist continuous_const
        have h0 : dist (Y z g 0) c < 3 * s / 2 := by rw [Y, hX0, add_zero]; exact Metric.mem_ball.mp hz
        obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc (ha0.trans hab.le) hcont.continuousOn
          (show (3 * s : ℝ) ∈ Set.Icc (dist (Y z g 0) c) (dist (Y z g b) c) from ⟨by linarith, by linarith⟩)
        dsimp only at ht₁_eq
        refine ⟨t₁, ht₁.1, ⟨by rw [ht₁_eq]; linarith, by rw [ht₁_eq]; linarith⟩,
          fun u hu hStop => not_lt_of_ge hStop (hltR u ⟨hu.1, hu.2.trans ht₁.2⟩), ?_⟩
        intro t₀ ht₀_le ht₀_out _
        have ht₀_lt_b : (t₀ : ℝ) < b := lt_of_le_of_ne (ht₀_le.trans ht₁.2) fun heq => by
          have : dist (Y z g b) c < 4 * s := heq ▸ ht₀_out.2
          linarith
        by_cases hta : (t₀ : ℝ) ≤ a
        · left
          refine ⟨a - (t₀ : ℝ), b - (t₀ : ℝ), sub_nonneg.mpr hta, sub_lt_sub_right hab _, ?_, ?_, ?_, ?_⟩
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr hta), add_sub_cancel]; exact ha_lt
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_lt_b.le), add_sub_cancel]; exact hb_gt
          · intro u hu; rw [Y_shiftMap2 t₀ g hu.1]; exact hltR _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
          · intro u hu; rw [Y_shiftMap2 t₀ g ((sub_nonneg.mpr hta).trans hu.1)]
            exact hnotS _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · right; push Not at hta
          refine ⟨b - (t₀ : ℝ), sub_nonneg.mpr ht₀_lt_b.le, ?_, fun u hu => ?_⟩
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_lt_b.le), add_sub_cancel]; exact hb_gt
          · rw [Y_shiftMap2 t₀ g hu.1]; exact hnotS _ ⟨by linarith [hta, hu.1], by linarith [hu.2]⟩)
    calc μ.real (PassOutAux S c s R z) ≤ μ.real {g ∈ PassOutAux S c s R z | X g 0 = 0} := heq_m
      _ ≤ μ.real _ * (B + (1 - Real.log (4 / 3) / l) * M) := hsm
      _ ≤ 1 * (B + (1 - Real.log (4 / 3) / l) * M) := mul_le_mul_of_nonneg_right probReal_le_one hB_rhs_nn
      _ = B + (1 - Real.log (4 / 3) / l) * M := one_mul _
  -- Solve `M ≤ B + (1 - log (4 / 3) / l) * M`!
  have hM_le : M ≤ B + (1 - Real.log (4 / 3) / l) * M :=
    csSup_le hM_ne (by rintro _ ⟨z, hz, rfl⟩; exact hM_step z hz)
  have hlog43_ge : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
    have h2 : Real.log (4 / 3) = -Real.log (3 / 4) := by
      rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hM_bound : M ≤ 4 * l * B := by
    have h1 : (Real.log (4 / 3) / l) * M ≤ B := by linarith
    have h2 : (1 / (4 * l)) * M ≤ (Real.log (4 / 3) / l) * M := by
      refine mul_le_mul_of_nonneg_right ?_ hM_nn
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have h3 : (1 / (4 * l)) * M ≤ B := h2.trans h1
    have hl4 : 0 < 4 * l := by linarith
    calc M = (4 * l) * ((1 / (4 * l)) * M) := by field_simp [hl4.ne']
      _ ≤ (4 * l) * B := mul_le_mul_of_nonneg_left h3 hl4.le
      _ = 4 * l * B := rfl
  have hy_in : y ∈ O_in := by rw [Metric.mem_ball]; linarith
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hpass_sub)).trans
    ((hM_ub y hy_in).trans hM_bound)

/-! ### 4. Inward `passEvent` reduction via Strong Markov `sSup` bootstrap -/

private def PassInAux (S : Set ℂ) (c : ℂ) (s R : ℝ) (z : ℂ) : Set Ω :=
  {g : Ω | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
    3 * R / 4 < dist (Y z g a) c ∧ dist (Y z g b) c < 8 * s ∧
    (∀ t ∈ Set.Icc (0 : ℝ) b, s < dist (Y z g t) c) ∧
    (∀ t ∈ Set.Icc a b, Y z g t ∉ S)}

private lemma measurableSet_passInAux {S : Set ℂ} (hS : IsClosed S) (c : ℂ) (s R : ℝ) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ PassInAux S c s R p.1} := by
  have hStop_cl : IsClosed (Metric.closedBall c s) := Metric.isClosed_closedBall
  have heq : {p : ℂ × Ω | p.2 ∈ PassInAux S c s R p.1} =
      ⋃ q₁ : ℚ, ⋃ (_ : 0 ≤ (q₁ : ℝ)), ⋃ q₂ : ℚ, ⋃ (_ : (q₁ : ℝ) < (q₂ : ℝ)),
        {p : ℂ × Ω | 3 * R / 4 < dist (Y p.1 p.2 (q₁ : ℝ)) c} ∩
        {p : ℂ × Ω | dist (Y p.1 p.2 (q₂ : ℝ)) c < 8 * s} ∩
        {p : ℂ × Ω | ∀ t ∈ Set.Icc ((0 : ℚ) : ℝ) (q₂ : ℝ), Y p.1 p.2 t ∉ Metric.closedBall c s} ∩
        {p : ℂ × Ω | ∀ t ∈ Set.Icc (q₁ : ℝ) (q₂ : ℝ), Y p.1 p.2 t ∉ S} := by
    ext ⟨z, g⟩
    simp only [PassInAux, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc,
      Rat.cast_zero, Metric.mem_closedBall, not_le]
    constructor
    · rintro ⟨a, b, ha0, hab, ha_gt, hb_lt, hgtS, hnotS⟩
      have hcont : Continuous (fun t : ℝ => dist (Y z g t) c) := (continuous_Y z g).dist continuous_const
      have hop1 : IsOpen {t : ℝ | 3 * R / 4 < dist (Y z g t) c} := isOpen_lt continuous_const hcont
      have hop2 : IsOpen {t : ℝ | dist (Y z g t) c < 8 * s} := isOpen_lt hcont continuous_const
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hop1 a ha_gt
      obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hop2 b hb_lt
      set δ : ℝ := min (min δ₁ δ₂) ((b - a) / 3)
      have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (lt_add_of_pos_right a hδ_pos)
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (sub_lt_self b hδ_pos)
      have hq₁_lt_q₂ : (q₁ : ℝ) < (q₂ : ℝ) := by
        have : δ ≤ (b - a) / 3 := min_le_right _ _; linarith
      refine ⟨q₁, ha0.trans hq₁a.le, q₂, hq₁_lt_q₂, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · apply hb₁; rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq₁a)]
        have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _); linarith
      · apply hb₂; rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hq₂b), neg_sub]
        have : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _); linarith
      · intro t ht; exact hgtS t ⟨ht.1, ht.2.trans hq₂b.le⟩
      · intro t ht; exact hnotS t ⟨hq₁a.le.trans ht.1, ht.2.trans hq₂b.le⟩
    · rintro ⟨q₁, hq₁0, q₂, hq₁₂, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      exact ⟨q₁, q₂, hq₁0, hq₁₂, h1, h2, fun t ht => h3 t ht, fun t ht => h4 t ht⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q₁ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun q₂ => MeasurableSet.iUnion fun hq₁₂ => ?_
  refine ((measurableSet_lt measurable_const ((measurable_Y_eval (q₁ : ℝ)).dist measurable_const)).inter
    (measurableSet_lt ((measurable_Y_eval (q₂ : ℝ)).dist measurable_const) measurable_const)).inter ?_ |>.inter ?_
  · by_cases h02 : ((0 : ℚ) : ℝ) ≤ (q₂ : ℝ)
    · exact measurableSet_avoid_Icc_rat hStop_cl 0 q₂ h02
    · have hemp : {p : ℂ × Ω | ∀ t ∈ Set.Icc ((0 : ℚ) : ℝ) (q₂ : ℝ), Y p.1 p.2 t ∉ Metric.closedBall c s} = Set.univ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro t ht; linarith [ht.1, ht.2]
      rw [hemp]; exact MeasurableSet.univ
  · exact measurableSet_avoid_Icc_rat hS q₁ q₂ hq₁₂.le

/-- **Inward `passEvent` reduction:** for `10 ≤ log (R / s)`, `passEvent S c R s y` (from `R ≤ dist y c`)
is bounded by `3 * log (R / s)` times the supremum of `AEvent S (closedBall c (8 * s))` over `{R / 8 ≤ dist · c}`. -/
theorem passEvent_in_le_of_AEvent {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS : IsClosed S) {c : ℂ} {s R : ℝ}
    (hs : 0 < s) (hsR : s < R) (hl : 10 ≤ Real.log (R / s))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hA : ∀ z : ℂ, R / 8 ≤ dist z c → (P.prod P).real (AEvent S (Metric.closedBall c (8 * s)) z) ≤ B)
    {y : ℂ} (hy : R ≤ dist y c) :
    (P.prod P).real (passEvent S c R s y) ≤ 3 * Real.log (R / s) * B := by
  let μ := P.prod P
  set l : ℝ := Real.log (R / s)
  have hR_pos : 0 < R := hs.trans hsR
  have hR_gt : 1000 * s < R := by
    have hexp10 : (1000 : ℝ) < Real.exp 10 := by
      have h1 : (2.6 : ℝ) < Real.exp 1 := exp_one_gt_two_pt_six
      have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (1000 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
    have hRs : Real.exp 10 ≤ R / s := by
      have h1 := Real.exp_le_exp.mpr hl; rwa [Real.exp_log (div_pos hR_pos hs)] at h1
    exact (lt_div_iff₀ hs).mp (hexp10.trans_le hRs)
  let O_out : Set ℂ := {w : ℂ | 3 * R / 4 < dist w c}
  let O_in : Set ℂ := {w : ℂ | R / 4 < dist w c ∧ dist w c < R / 2}
  let StopS : Set ℂ := Metric.closedBall c s
  have hOout_open : IsOpen O_out := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hOin_open : IsOpen O_in :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hStopS_closed : IsClosed StopS := Metric.isClosed_closedBall
  -- `passEvent S c R s y ⊆ PassInAux S c s R y` a.e.
  have hpass_sub : ∀ᵐ g ∂μ, g ∈ passEvent S c R s y → g ∈ PassInAux S c s R y := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 ⟨a, b, ha0, hab, ha_eq, hb_eq, hnoS, hopen⟩
    have hcont : Continuous (fun t : ℝ => dist (Y y g t) c) := (continuous_Y y g).dist continuous_const
    have hgtS_Ico : ∀ t ∈ Set.Ico (0 : ℝ) b, s < dist (Y y g t) c := by
      intro t ht
      by_contra hle; push Not at hle
      have hlt : dist (Y y g t) c < s := lt_of_le_of_ne hle (hnoS t ht)
      have h0 : R ≤ dist (Y y g 0) c := by simpa [Y, hX0] using hy
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc' ht.1 hcont.continuousOn ⟨hlt.le, by linarith⟩
      exact hnoS u ⟨hu.1, hu.2.trans_lt ht.2⟩ hu_eq
    have hmem_a : 7 * R / 8 ∈ Set.Icc (dist (Y y g b) c) (dist (Y y g a) c) := by
      rw [ha_eq, hb_eq]; constructor <;> linarith
    obtain ⟨a', ha', ha'_eq⟩ := intermediate_value_Icc' hab.le hcont.continuousOn hmem_a
    dsimp only at ha'_eq
    have ha'_gt : a < a' := lt_of_le_of_ne ha'.1 fun h => by rw [← h, ha_eq] at ha'_eq; linarith
    have ha'_lt : a' < b := lt_of_le_of_ne ha'.2 fun h => by rw [h, hb_eq] at ha'_eq; linarith
    have hmem_b : 4 * s ∈ Set.Icc (dist (Y y g b) c) (dist (Y y g a') c) := by
      rw [ha'_eq, hb_eq]; constructor <;> linarith
    obtain ⟨b', hb', hb'_eq⟩ := intermediate_value_Icc' ha'_lt.le hcont.continuousOn hmem_b
    dsimp only at hb'_eq
    have hb'_gt : a' < b' := lt_of_le_of_ne hb'.1 fun h => by rw [← h, ha'_eq] at hb'_eq; linarith
    have hb'_lt : b' < b := lt_of_le_of_ne hb'.2 fun h => by rw [h, hb_eq] at hb'_eq; linarith
    refine ⟨a', b', ha0.trans ha'_gt.le, hb'_gt, by rw [ha'_eq]; linarith, by rw [hb'_eq]; linarith,
      fun t ht => hgtS_Ico t ⟨ht.1, ht.2.trans_lt hb'_lt⟩,
      fun t ht => (hopen t ⟨ha'_gt.trans_le ht.1, ht.2.trans_lt hb'_lt⟩).2⟩
  set M : ℝ := sSup ((fun z => μ.real (PassInAux S c s R z)) '' O_out)
  have hM_bdd : BddAbove ((fun z => μ.real (PassInAux S c s R z)) '' O_out) :=
    ⟨1, by rintro _ ⟨_, _, rfl⟩; exact probReal_le_one⟩
  have hOout_ne : O_out.Nonempty := ⟨c + (R : ℂ), by simp [O_out, dist_eq_norm, abs_of_pos hR_pos]; linarith⟩
  have hM_ne : ((fun z => μ.real (PassInAux S c s R z)) '' O_out).Nonempty := hOout_ne.image _
  have hM_ub : ∀ z ∈ O_out, μ.real (PassInAux S c s R z) ≤ M := fun z hz => le_csSup hM_bdd ⟨z, hz, rfl⟩
  have hM_nn : 0 ≤ M := by rcases hOout_ne with ⟨z₀, hz₀⟩; exact measureReal_nonneg.trans (hM_ub z₀ hz₀)
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hOin_aux : ∀ w ∈ O_in, μ.real (PassInAux S c s R w) ≤ (1 - Real.log (3 / 2) / l) * M := by
    intro w hw
    have hsm := strongMarkov_first_hit_open hB hOout_open hStopS_closed (y := w) (After := PassInAux S c s R)
      ((hOout_open.measurableSet.preimage measurable_fst).inter (measurableSet_passInAux hS c s R))
      hM_nn hM_ub (Full := PassInAux S c s R w) (fun g ⟨a, b, ha0, hab, ha_gt, hb_lt, hgtS, hnotS⟩ => by
        refine ⟨a, ha0, ha_gt, fun u hu hStop => not_lt_of_ge hStop (hgtS u ⟨hu.1, hu.2.trans hab.le⟩), ?_⟩
        intro t₀ ht₀_le _ _
        have ht₀_lt_b : (t₀ : ℝ) < b := ht₀_le.trans_lt hab
        refine ⟨a - (t₀ : ℝ), b - (t₀ : ℝ), sub_nonneg.mpr ht₀_le, sub_lt_sub_right hab _, ?_, ?_, ?_, ?_⟩
        · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_le), add_sub_cancel]; exact ha_gt
        · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_lt_b.le), add_sub_cancel]; exact hb_lt
        · intro u hu; rw [Y_shiftMap2 t₀ g hu.1]; exact hgtS _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
        · intro u hu; rw [Y_shiftMap2 t₀ g ((sub_nonneg.mpr ht₀_le).trans hu.1)]
          exact hnotS _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    -- Bound pre-event by `AnnulusHitOuter s (3 * R / 4) (w - c)`
    have hpre_sub : ∀ᵐ g ∂μ, (∃ t : ℝ, 0 ≤ t ∧ Y w g t ∈ O_out ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y w g u ∉ StopS) →
        g ∈ AnnulusHitOuter s (3 * R / 4) (w - c) := by
      filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 ⟨t, ht0, htOut, htStop⟩
      have hcont : Continuous (fun u : ℝ => ‖(w - c) + X g u‖) :=
        continuous_norm.comp (continuous_const.add (continuous_X g))
      have hnorm_eq : ∀ u : ℝ, ‖(w - c) + X g u‖ = dist (Y w g u) c := fun u => by
        rw [dist_eq_norm]; unfold Y; congr 1; ring
      set A_hi : Set ℝ := {u ∈ Set.Icc (0 : ℝ) t | 3 * R / 4 ≤ ‖(w - c) + X g u‖}
      have hAne : A_hi.Nonempty := ⟨t, ⟨ht0, le_rfl⟩, by rw [hnorm_eq]; exact htOut.le⟩
      have hAcl : IsClosed A_hi := isClosed_Icc.inter (isClosed_le continuous_const hcont)
      set T : ℝ := sInf A_hi
      have hT_mem : T ∈ A_hi := hAcl.csInf_mem hAne ⟨0, fun _ (h : _ ∈ A_hi) => h.1.1⟩
      have h0_lt : ‖(w - c) + X g 0‖ < 3 * R / 4 := by rw [hnorm_eq, Y, hX0, add_zero]; linarith [hw.2]
      have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 => by rw [← h0] at hT_mem; linarith [hT_mem.2]
      have hlt_before : ∀ u ∈ Set.Ico (0 : ℝ) T, ‖(w - c) + X g u‖ < 3 * R / 4 := fun u hu => by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (csInf_le ⟨0, fun _ (h : _ ∈ A_hi) => h.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hT_mem.1.2⟩, hge⟩) hu.2
      have hT_eq : ‖(w - c) + X g T‖ = 3 * R / 4 := by
        refine le_antisymm ?_ hT_mem.2
        have htend : Tendsto (fun u => ‖(w - c) + X g u‖) (𝓝[<] T) (𝓝 ‖(w - c) + X g T‖) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with u hu using (hlt_before u ⟨hu.1.le, hu.2⟩).le)
      refine ⟨T, hT_pos, fun u hu => ⟨?_, hlt_before u hu⟩, hT_eq⟩
      rw [hnorm_eq]; by_contra hle; push Not at hle
      exact htStop u ⟨hu.1, hu.2.le.trans hT_mem.1.2⟩ hle
    have hpre_le : μ.real {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y w g t ∈ O_out ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y w g u ∉ StopS} ≤
        1 - Real.log (3 / 2) / l := by
      have h1 : μ {g : Ω | ∃ t : ℝ, 0 ≤ t ∧ Y w g t ∈ O_out ∧ ∀ u ∈ Set.Icc (0 : ℝ) t, Y w g u ∉ StopS} ≤
          μ (AnnulusHitOuter s (3 * R / 4) (w - c)) := measure_mono_ae hpre_sub
      have h2 := ENNReal.toReal_mono (measure_ne_top μ _) h1
      change μ.real _ ≤ (P.prod P).real (AnnulusHitOuter s (3 * R / 4) (w - c)) at h2
      have hw1 : s < ‖w - c‖ := by rw [← dist_eq_norm]; linarith [hw.1]
      have hw2 : ‖w - c‖ < 3 * R / 4 := by rw [← dist_eq_norm]; linarith [hw.2]
      rw [annulusExitProb_eq_log hB hs (by linarith) hw1 hw2, ← dist_eq_norm] at h2
      have hden_pos : 0 < Real.log (3 * R / 4 / s) :=
        Real.log_pos ((one_lt_div hs).mpr (by linarith))
      have hden_le : Real.log (3 * R / 4 / s) ≤ l :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hs.le)
      have hnum_le : Real.log (dist w c / s) ≤ Real.log (R / 2 / s) :=
        Real.log_le_log (div_pos (by linarith [hw.1]) hs) (div_le_div_of_nonneg_right hw.2.le hs.le)
      have hdiff : Real.log (3 * R / 4 / s) - Real.log (R / 2 / s) = Real.log (3 / 2) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [hs.ne', hR_pos.ne']; ring
      have hfrac : Real.log (dist w c / s) / Real.log (3 * R / 4 / s) ≤ 1 - Real.log (3 / 2) / l := by
        calc Real.log (dist w c / s) / Real.log (3 * R / 4 / s)
            ≤ Real.log (R / 2 / s) / Real.log (3 * R / 4 / s) := div_le_div_of_nonneg_right hnum_le hden_pos.le
          _ = 1 - Real.log (3 / 2) / Real.log (3 * R / 4 / s) := by
              rw [← hdiff, sub_div, div_self hden_pos.ne']; ring
          _ ≤ 1 - Real.log (3 / 2) / l := by
              have := div_le_div_of_nonneg_left hlog32_pos.le hden_pos hden_le; linarith
      exact h2.trans hfrac
    exact hsm.trans (mul_le_mul_of_nonneg_right hpre_le hM_nn)
  let HitA : ℂ → Set Ω := ReachOpenInOpen Sᶜ (Metric.ball c (8 * s))
  have hHitA_meas : MeasurableSet {p : ℂ × Ω | p.2 ∈ HitA p.1} :=
    measurableSet_reachOpenInOpen hS.isOpen_compl Metric.isOpen_ball
  have hHitA_le : ∀ w ∈ O_in, μ.real (HitA w) ≤ B := fun w hw => by
    have hsub : HitA w ⊆ AEvent S (Metric.closedBall c (8 * s)) w := fun g ⟨t, ht0, htB, hnotS⟩ =>
      ⟨t, ht0, Metric.ball_subset_closedBall htB, Set.disjoint_left.mpr fun _ ⟨u, hu, heq⟩ huS =>
        hnotS u ⟨hu.1, hu.2.le⟩ (heq ▸ huS)⟩
    exact (measureReal_mono hsub).trans (hA w (by linarith [hw.1]))
  let After₁ : ℂ → Set Ω := fun w => PassInAux S c s R w ∪ HitA w
  have hAfter₁_meas : MeasurableSet {p : ℂ × Ω | p.1 ∈ O_in ∧ p.2 ∈ After₁ p.1} :=
    (hOin_open.measurableSet.preimage measurable_fst).inter
      ((measurableSet_passInAux hS c s R).union hHitA_meas)
  have hAfter₁_le : ∀ w ∈ O_in, μ.real (After₁ w) ≤ B + (1 - Real.log (3 / 2) / l) * M := fun w hw => by
    have h1 : μ.real (After₁ w) ≤ μ.real (PassInAux S c s R w) + μ.real (HitA w) := measureReal_union_le _ _
    linarith [hOin_aux w hw, hHitA_le w hw]
  have hM_step : ∀ z ∈ O_out, μ.real (PassInAux S c s R z) ≤ B + (1 - Real.log (3 / 2) / l) * M := by
    intro z hz
    have hsub : ∀ᵐ g ∂μ, g ∈ PassInAux S c s R z → g ∈ PassInAux S c s R z ∧ X g 0 = 0 := by
      filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 hg using ⟨hg, hX0⟩
    have heq_m : μ.real (PassInAux S c s R z) ≤ μ.real {g ∈ PassInAux S c s R z | X g 0 = 0} :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
    have hB_rhs_nn : 0 ≤ B + (1 - Real.log (3 / 2) / l) * M := by
      have h1 : Real.log (3 / 2) < 1 := by
        calc Real.log (3 / 2) < 3 / 2 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
          _ < 1 := by norm_num
      have h2 : Real.log (3 / 2) / l ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    have hsm := strongMarkov_first_hit_open hB hOin_open hStopS_closed (y := z) hAfter₁_meas hB_rhs_nn hAfter₁_le
      (Full := {g ∈ PassInAux S c s R z | X g 0 = 0})
      (fun g ⟨⟨a, b, ha0, hab, ha_gt, hb_lt, hgtS, hnotS⟩, hX0⟩ => by
        have hcont : Continuous (fun u : ℝ => dist (Y z g u) c) := (continuous_Y z g).dist continuous_const
        have h0 : 3 * R / 4 < dist (Y z g 0) c := by rw [Y, hX0, add_zero]; exact hz
        obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc' (ha0.trans hab.le) hcont.continuousOn
          (show (3 * R / 8 : ℝ) ∈ Set.Icc (dist (Y z g b) c) (dist (Y z g 0) c) from ⟨by linarith, by linarith⟩)
        dsimp only at ht₁_eq
        refine ⟨t₁, ht₁.1, ⟨by rw [ht₁_eq]; linarith, by rw [ht₁_eq]; linarith⟩,
          fun u hu hStop => not_lt_of_ge hStop (hgtS u ⟨hu.1, hu.2.trans ht₁.2⟩), ?_⟩
        intro t₀ ht₀_le ht₀_in _
        have ht₀_lt_b : (t₀ : ℝ) < b := lt_of_le_of_ne (ht₀_le.trans ht₁.2) fun heq => by
          have : R / 4 < dist (Y z g b) c := heq ▸ ht₀_in.1
          linarith
        by_cases hta : (t₀ : ℝ) ≤ a
        · left
          refine ⟨a - (t₀ : ℝ), b - (t₀ : ℝ), sub_nonneg.mpr hta, sub_lt_sub_right hab _, ?_, ?_, ?_, ?_⟩
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr hta), add_sub_cancel]; exact ha_gt
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_lt_b.le), add_sub_cancel]; exact hb_lt
          · intro u hu; rw [Y_shiftMap2 t₀ g hu.1]; exact hgtS _ ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
          · intro u hu; rw [Y_shiftMap2 t₀ g ((sub_nonneg.mpr hta).trans hu.1)]
            exact hnotS _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · right; push Not at hta
          refine ⟨b - (t₀ : ℝ), sub_nonneg.mpr ht₀_lt_b.le, ?_, fun u hu => ?_⟩
          · rw [Y_shiftMap2 t₀ g (sub_nonneg.mpr ht₀_lt_b.le), add_sub_cancel]; exact hb_lt
          · rw [Y_shiftMap2 t₀ g hu.1]; exact hnotS _ ⟨by linarith [hta, hu.1], by linarith [hu.2]⟩)
    calc μ.real (PassInAux S c s R z) ≤ μ.real {g ∈ PassInAux S c s R z | X g 0 = 0} := heq_m
      _ ≤ μ.real _ * (B + (1 - Real.log (3 / 2) / l) * M) := hsm
      _ ≤ 1 * (B + (1 - Real.log (3 / 2) / l) * M) := mul_le_mul_of_nonneg_right probReal_le_one hB_rhs_nn
      _ = B + (1 - Real.log (3 / 2) / l) * M := one_mul _
  have hM_le : M ≤ B + (1 - Real.log (3 / 2) / l) * M :=
    csSup_le hM_ne (by rintro _ ⟨z, hz, rfl⟩; exact hM_step z hz)
  have hlog32_ge : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    have h2 : Real.log (3 / 2) = -Real.log (2 / 3) := by
      rw [show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hM_bound : M ≤ 3 * l * B := by
    have h1 : (Real.log (3 / 2) / l) * M ≤ B := by linarith
    have h2 : (1 / (3 * l)) * M ≤ (Real.log (3 / 2) / l) * M := by
      refine mul_le_mul_of_nonneg_right ?_ hM_nn
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have h3 : (1 / (3 * l)) * M ≤ B := h2.trans h1
    have hl3 : 0 < 3 * l := by linarith
    calc M = (3 * l) * ((1 / (3 * l)) * M) := by field_simp [hl3.ne']
      _ ≤ (3 * l) * B := mul_le_mul_of_nonneg_left h3 hl3.le
      _ = 3 * l * B := rfl
  have hy_out : y ∈ O_out := by dsimp [O_out]; linarith
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hpass_sub)).trans
    ((hM_ub y hy_out).trans hM_bound)

/-! ### 5. Macroscopic `R` absorption + center shift + assembling all 4 Landing bounds -/

/-- Upgrade local `p`-centered `AEvent` bounds (valid for `0 < s < δ₀`, `s < R ≤ R₀`) to all 4
frozen `Landing` bounds (valid for `0 < s < δ`, `s < R ≤ diam S / 4`, `10 ≤ log (R / s)`,
`dist c p ≤ s`, and every `y : ℂ`), with a universal constant `C = C₀ + 10`. -/
theorem landing_all_four_of_local_AEvent {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S : Set ℂ} (hS : IsClosed S) {p : ℂ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {δ₀ R₀ : ℝ} (hδ₀ : 0 < δ₀) (hR₀ : 0 < R₀) (_hR₀_le : R₀ ≤ Metric.diam S / 4)
    (hloc : ∀ s R : ℝ, 0 < s → s < δ₀ → s < R → R ≤ R₀ → 10 ≤ Real.log (R / s) →
      ∀ y : ℂ,
        (R / 9 ≤ dist y p → (P.prod P).real (AEvent S (Metric.closedBall p (9 * s)) y) ≤ landingBound C₀ s R) ∧
        (dist y p ≤ 9 * s → (P.prod P).real (AEvent S {w : ℂ | R / 3 ≤ dist w p} y) ≤ landingBound C₀ s R)) :
    let C := C₀ + 10
    ∃ δ : ℝ, 0 < δ ∧ ∀ s R : ℝ, 0 < s → s < δ → s < R → R ≤ Metric.diam S / 4 →
      10 ≤ Real.log (R / s) → ∀ c : ℂ, dist c p ≤ s → ∀ y : ℂ,
        (R / 8 ≤ dist y c → (P.prod P).real (AEvent S (Metric.closedBall c (8 * s)) y) ≤ landingBound C s R) ∧
        (dist y c ≤ 8 * s → (P.prod P).real (AEvent S (Metric.sphere c (R / 2)) y) ≤ landingBound C s R) ∧
        (dist y c ≤ s → (P.prod P).real (passEvent S c s R y) ≤ landingBound C s R) ∧
        (R ≤ dist y c → (P.prod P).real (passEvent S c R s y) ≤ landingBound C s R) := by
  intro C
  set D_S : ℝ := max 1 (Metric.diam S)
  set M_macro : ℝ := Real.log (max 1 (D_S / R₀))
  have hM_macro_nn : 0 ≤ M_macro := Real.log_nonneg (le_max_left _ _)
  set δ : ℝ := min (min δ₀ (R₀ * Real.exp (-11)))
    (min (Real.exp (-100) / D_S) (Real.exp (-Real.exp (M_macro ^ 2 / 10))))
  have hDS_pos : 0 < D_S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀ (by positivity))
    (lt_min (div_pos (Real.exp_pos _) hDS_pos) (Real.exp_pos _))
  refine ⟨δ, hδ_pos, fun s R hs hsδ hsR hR_diam hl c hc y => ?_⟩
  set l : ℝ := Real.log (R / s)
  set L_s : ℝ := Real.log (2 + Real.log (1 / s))
  have hs_lt_δ₀ : s < δ₀ := hsδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_lt_R₀ : s < R₀ * Real.exp (-11) := hsδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs_lt_DS : s < Real.exp (-100) / D_S := hsδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs_lt_M : s < Real.exp (-Real.exp (M_macro ^ 2 / 10)) :=
    hsδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hDS_ge1 : 1 ≤ D_S := le_max_left _ _
  have hR_le_DS : R ≤ D_S := by linarith [le_max_right (1 : ℝ) (Metric.diam S), Metric.diam_nonneg (s := S)]
  have h1s_gt : Real.exp 100 < 1 / s := by
    have h1 : s < Real.exp (-100) := hs_lt_DS.trans_le (div_le_self (Real.exp_pos _).le hDS_ge1)
    rw [Real.exp_neg] at h1
    rw [lt_div_iff₀ hs]
    have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos 100)
    rwa [mul_inv_cancel₀ (Real.exp_pos 100).ne'] at h2
  have hlog1s_gt : 100 < Real.log (1 / s) := by
    have := Real.log_lt_log (Real.exp_pos 100) h1s_gt; rwa [Real.log_exp] at this
  have hLs_ge4 : 4 ≤ L_s := by
    have h1 : Real.exp 4 < 2 + Real.log (1 / s) := by
      have h2 : Real.exp 4 < 60 := by
        have he : Real.exp 1 < 2.77 := exp_one_lt_two_pt_eight
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (Real.exp 1) ^ 4 ≤ (2.77 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
          _ < 60 := by norm_num
      linarith
    have hlt := Real.log_lt_log (Real.exp_pos 4) h1
    rw [Real.log_exp] at hlt; exact hlt.le
  have hM_le_sq : M_macro ≤ Real.sqrt (l * L_s) := by
    have h1 : Real.exp (Real.exp (M_macro ^ 2 / 10)) < 1 / s := by
      rw [Real.exp_neg] at hs_lt_M
      rw [lt_div_iff₀ hs]
      have h2 := mul_lt_mul_of_pos_left hs_lt_M (Real.exp_pos (Real.exp (M_macro ^ 2 / 10)))
      rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h2
    have h2 : Real.exp (M_macro ^ 2 / 10) < Real.log (1 / s) := by
      have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h3 : M_macro ^ 2 / 10 < L_s := by
      have := Real.log_lt_log (Real.exp_pos _) (show Real.exp (M_macro ^ 2 / 10) < 2 + Real.log (1 / s) by linarith)
      rwa [Real.log_exp] at this
    have h4 : M_macro ^ 2 ≤ l * L_s := by nlinarith
    calc M_macro = Real.sqrt (M_macro ^ 2) := (Real.sqrt_sq hM_macro_nn).symm
      _ ≤ Real.sqrt (l * L_s) := Real.sqrt_le_sqrt h4
  -- `log (4 * l) ≤ 2 * sqrt (l * L_s)`
  have hlog4l_le : Real.log (4 * l) ≤ 2 * Real.sqrt (l * L_s) := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have h3 : (4 : ℝ) < Real.exp 2 := by
        have he : (2.6 : ℝ) < Real.exp 1 := exp_one_gt_two_pt_six
        have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith
      exact (Real.log_lt_log (by norm_num) h3).le.trans (by rw [Real.log_exp])
    have hlogl : Real.log l ≤ 2 * Real.sqrt l := by
      have h1 : Real.log (Real.sqrt l) ≤ Real.sqrt l - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      have h2 : Real.log l = 2 * Real.log (Real.sqrt l) := by
        rw [Real.log_sqrt (by linarith)]; ring
      linarith
    have hsq_split : 2 * Real.sqrt l ≤ Real.sqrt (l * L_s) := by
      rw [Real.sqrt_mul (by linarith)]
      have : (2 : ℝ) ≤ Real.sqrt L_s := by
        calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt L_s := Real.sqrt_le_sqrt hLs_ge4
      nlinarith [Real.sqrt_nonneg l]
    have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (l * L_s) := by
      calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (l * L_s) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  -- Unified `AEvent` bound for all `R ≤ diam S / 4` (with constant `C₁ := C₀ + 2`, leaving room for `4 * l`!)
  set C₁ : ℝ := C₀ + 2
  have hA_both : ∀ z : ℂ,
      (R / 8 ≤ dist z c → (P.prod P).real (AEvent S (Metric.closedBall c (8 * s)) z) ≤ landingBound C₁ s R) ∧
      (dist z c ≤ 8 * s → (P.prod P).real (AEvent S (Metric.sphere c (R / 2)) z) ≤ landingBound C₁ s R) := by
    intro z
    have hR_gt : 1000 * s < R := by
      have hexp10 : (1000 : ℝ) < Real.exp 10 := by
        have he : (2.6 : ℝ) < Real.exp 1 := exp_one_gt_two_pt_six
        have : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (1000 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
      have hRs : Real.exp 10 ≤ R / s := by
        have h1 := Real.exp_le_exp.mpr hl; rwa [Real.exp_log (div_pos (hs.trans hsR) hs)] at h1
      exact (lt_div_iff₀ hs).mp (hexp10.trans_le hRs)
    set R' : ℝ := min R R₀
    have hR'_le_R₀ : R' ≤ R₀ := min_le_right _ _
    have hR'_le_R : R' ≤ R := min_le_left _ _
    have hl'_ge10 : 10 ≤ Real.log (R' / s) := by
      dsimp only [R']
      rcases le_total R R₀ with hle | hle
      · rwa [min_eq_left hle]
      · rw [min_eq_right hle]
        have h1 : Real.exp 11 < R₀ / s := by
          rw [Real.exp_neg] at hs_lt_R₀
          have := (lt_div_iff₀ hs).mpr (by
            calc Real.exp 11 * s = s * Real.exp 11 := mul_comm _ _
              _ < R₀ * (Real.exp 11)⁻¹ * Real.exp 11 :=
                  mul_lt_mul_of_pos_right hs_lt_R₀ (Real.exp_pos 11)
              _ = R₀ := by field_simp [(Real.exp_pos 11).ne'])
          exact this
        have h2 := Real.log_lt_log (Real.exp_pos 11) h1
        rw [Real.log_exp] at h2; linarith
    have hs_lt_R' : s < R' := by
      dsimp only [R']
      rcases le_total R R₀ with hle | hle
      · rw [min_eq_left hle]; exact hsR
      · rw [min_eq_right hle]
        exact hs_lt_R₀.trans (mul_lt_of_lt_one_right hR₀ (Real.exp_lt_one_iff.mpr (by norm_num)))
    have hR'_gt : 1000 * s < R' := by
      have hexp10 : (1000 : ℝ) < Real.exp 10 := by
        have he : (2.6 : ℝ) < Real.exp 1 := exp_one_gt_two_pt_six
        have : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (1000 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
      have hRs : Real.exp 10 ≤ R' / s := by
        have h1 := Real.exp_le_exp.mpr hl'_ge10; rwa [Real.exp_log (div_pos (hs.trans hs_lt_R') hs)] at h1
      exact (lt_div_iff₀ hs).mp (hexp10.trans_le hRs)
    have hlog_RR' : Real.log (R / R') ≤ M_macro := by
      dsimp only [R']
      rcases le_total R R₀ with hle | hle
      · rw [min_eq_left hle, div_self (hs.trans hsR).ne', Real.log_one]; exact hM_macro_nn
      · rw [min_eq_right hle]
        exact Real.log_le_log (div_pos (hs.trans hsR) hR₀)
          ((div_le_div_of_nonneg_right hR_le_DS hR₀.le).trans (le_max_right _ _))
    have hD_trans : landingBound C₀ s R' ≤ landingBound C₁ s R := by
      unfold landingBound
      have hl'_le_l : Real.log (R' / s) ≤ l :=
        Real.log_le_log (div_pos (hs.trans hs_lt_R') hs) (div_le_div_of_nonneg_right hR'_le_R hs.le)
      have hsub_log : l - Real.log (R' / s) = Real.log (R / R') := by
        rw [← Real.log_div (div_pos (hs.trans hsR) hs).ne' (div_pos (hs.trans hs_lt_R') hs).ne']
        congr 1; field_simp [hs.ne', (hs.trans hs_lt_R').ne']
      have hsq_le : Real.sqrt (Real.log (R' / s) * L_s) ≤ Real.sqrt (l * L_s) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hl'_le_l (by linarith))
      have hexp : Real.exp (-Real.log (R' / s) + C₀ * Real.sqrt (Real.log (R' / s) * L_s)) ≤
          Real.exp (-l + C₁ * Real.sqrt (l * L_s)) := by
        apply Real.exp_le_exp.mpr
        have : -Real.log (R' / s) = -l + Real.log (R / R') := by linarith
        rw [this]
        have hsq_nn : 0 ≤ Real.sqrt (l * L_s) := Real.sqrt_nonneg _
        nlinarith [hlog_RR', hM_le_sq, hsq_le, hC₀]
      exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith)
    have hloc_z := hloc s R' hs hs_lt_δ₀ hs_lt_R' hR'_le_R₀ hl'_ge10 z
    constructor
    · intro hz
      have hzp : R' / 9 ≤ dist z p := by
        have htri : dist z c ≤ dist z p + dist p c := dist_triangle z p c
        rw [dist_comm p c] at htri; linarith
      have hsub : AEvent S (Metric.closedBall c (8 * s)) z ⊆ AEvent S (Metric.closedBall p (9 * s)) z := by
        rintro g ⟨t, ht0, htB, hdisj⟩
        refine ⟨t, ht0, ?_, hdisj⟩
        rw [Metric.mem_closedBall] at htB ⊢
        calc dist (Y z g t) p ≤ dist (Y z g t) c + dist c p := dist_triangle _ _ _
          _ ≤ 8 * s + s := add_le_add htB hc
          _ = 9 * s := by ring
      exact (measureReal_mono hsub).trans ((hloc_z.1 hzp).trans hD_trans)
    · intro hz
      have hzp : dist z p ≤ 9 * s := by
        calc dist z p ≤ dist z c + dist c p := dist_triangle _ _ _
          _ ≤ 8 * s + s := add_le_add hz hc
          _ = 9 * s := by ring
      have hsub : AEvent S (Metric.sphere c (R / 2)) z ⊆ AEvent S {w : ℂ | R' / 3 ≤ dist w p} z := by
        rintro g ⟨t, ht0, htS, hdisj⟩
        refine ⟨t, ht0, ?_, hdisj⟩
        dsimp only [Set.mem_ofPred_eq]
        rw [Metric.mem_sphere] at htS
        have htri : dist (Y z g t) c ≤ dist (Y z g t) p + dist p c := dist_triangle _ _ _
        rw [dist_comm p c] at htri; linarith
      exact (measureReal_mono hsub).trans ((hloc_z.2 hzp).trans hD_trans)
  -- Upgrade `4 * l * landingBound C₁ s R ≤ landingBound C s R`
  have h4l_trans : 4 * l * landingBound C₁ s R ≤ landingBound C s R := by
    unfold landingBound
    have h4l_eq : 4 * l = Real.exp (Real.log (4 * l)) := (Real.exp_log (by linarith)).symm
    calc 4 * l * (C₁ * Real.exp (-l + C₁ * Real.sqrt (l * L_s)))
        = C₁ * (Real.exp (Real.log (4 * l)) * Real.exp (-l + C₁ * Real.sqrt (l * L_s))) := by rw [← h4l_eq]; ring
      _ = C₁ * Real.exp (-l + C₁ * Real.sqrt (l * L_s) + Real.log (4 * l)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ C * Real.exp (-l + C * Real.sqrt (l * L_s)) := by
          apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith [hlog4l_le]))
            (Real.exp_pos _).le (by linarith)
  have hC₁_le_C : landingBound C₁ s R ≤ landingBound C s R := by
    unfold landingBound
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (l * L_s)]))
      (Real.exp_pos _).le (by linarith)
  refine ⟨fun hy1 => ((hA_both y).1 hy1).trans hC₁_le_C,
    fun hy2 => ((hA_both y).2 hy2).trans hC₁_le_C, ?_, ?_⟩
  · intro hy3
    exact (passEvent_out_le_of_AEvent hB hS hs hsR hl (landingBound_pos (by linarith)).le
      (fun z hz => (hA_both z).2 hz) hy3).trans h4l_trans
  · intro hy4
    have h34 : 3 * l * landingBound C₁ s R ≤ 4 * l * landingBound C₁ s R := by
      have := (landingBound_pos (C := C₁) (s := s) (R := R) (by linarith)).le
      nlinarith
    exact (passEvent_in_le_of_AEvent hB hS hs hsR hl (landingBound_pos (by linarith)).le
      (fun z hz => (hA_both z).1 hz) hy4).trans (h34.trans h4l_trans)

end

end Conjectures.BrownianBuriedPoints.LandingPassReduction
