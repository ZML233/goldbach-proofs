import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Conjectures.BrownianBuriedPoints.Avoidance.HarmonicMVP
import Conjectures.BrownianBuriedPoints.Avoidance.RotationalTube
import Conjectures.BrownianBuriedPoints.Avoidance.ExitHarmonic

namespace Conjectures.BrownianBuriedPoints.AvoidanceAnnulusExit

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceHarmonicMVP
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open scoped ENNReal NNReal Real

noncomputable section

/-- Event that planar BM started at `z` hits `{‖w‖ = R₂}` before hitting `{‖w‖ = R₁}`. -/
def AnnulusHitOuter (R₁ R₂ : ℝ) (z : ℂ) : Set Ω :=
  {f : Ω | ∃ T : ℝ, 0 < T ∧
    (∀ t ∈ Set.Ico (0 : ℝ) T, R₁ < ‖z + X f t‖ ∧ ‖z + X f t‖ < R₂) ∧
    ‖z + X f T‖ = R₂}

/-- Event that planar BM started at `z` hits `{‖w‖ = R₁}` before hitting `{‖w‖ = R₂}`. -/
def AnnulusHitInner (R₁ R₂ : ℝ) (z : ℂ) : Set Ω :=
  {f : Ω | ∃ T : ℝ, 0 < T ∧
    (∀ t ∈ Set.Ico (0 : ℝ) T, R₁ < ‖z + X f t‖ ∧ ‖z + X f t‖ < R₂) ∧
    ‖z + X f T‖ = R₁}

lemma measurableSet_annulusHitOuter {R₁ R₂ : ℝ} (hR : R₁ < R₂) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ AnnulusHitOuter R₁ R₂ p.1} := by
  have heq : {p : ℂ × Ω | p.2 ∈ AnnulusHitOuter R₁ R₂ p.1} =
      {p : ℂ × Ω | R₁ < ‖p.1 + X p.2 0‖ ∧ ‖p.1 + X p.2 0‖ < R₂} ∩
      ⋃ q : ℚ, ⋃ (_ : (0 : ℝ) < (q : ℝ)),
        (⋃ k : ℕ, ⋂ r : ℚ, ⋂ (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (q : ℝ)),
          {p : ℂ × Ω | R₁ + 1 / ((k : ℝ) + 1) ≤ ‖p.1 + X p.2 (r : ℝ)‖}) ∩
        (⋂ m : ℕ, ⋃ r : ℚ, ⋃ (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (q : ℝ)),
          {p : ℂ × Ω | R₂ - 1 / ((m : ℝ) + 1) ≤ ‖p.1 + X p.2 (r : ℝ)‖}) := by
    ext ⟨z, f⟩
    simp only [AnnulusHitOuter, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨T, hT0, hstay, hhit⟩
      have h0 : R₁ < ‖z + X f 0‖ ∧ ‖z + X f 0‖ < R₂ := hstay 0 ⟨le_rfl, hT0⟩
      refine ⟨h0, ?_⟩
      have hcont : Continuous (fun t : ℝ => ‖z + X f t‖) :=
        continuous_norm.comp (continuous_const.add (continuous_X f))
      have hcomp : IsCompact ((fun t : ℝ => ‖z + X f t‖) '' Set.Icc 0 T) :=
        isCompact_Icc.image hcont
      have hne : ((fun t : ℝ => ‖z + X f t‖) '' Set.Icc 0 T).Nonempty :=
        ⟨‖z + X f 0‖, 0, ⟨le_rfl, hT0.le⟩, rfl⟩
      obtain ⟨y, ⟨tₘ, htₘ, rfl⟩, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
      have hgt : R₁ < ‖z + X f tₘ‖ := by
        rcases eq_or_lt_of_le htₘ.2 with rfl | hlt
        · rw [hhit]; exact hR
        · exact (hstay tₘ ⟨htₘ.1, hlt⟩).1
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (‖z + X f tₘ‖ - R₁) / 2 by linarith)
      have hmin_ge : ∀ t ∈ Set.Icc (0 : ℝ) T, R₁ + 2 * (1 / ((k : ℝ) + 1)) < ‖z + X f t‖ := fun t ht => by
        have h1 : ‖z + X f tₘ‖ ≤ ‖z + X f t‖ := hmin ⟨t, ht, rfl⟩
        linarith
      have hopen : IsOpen ((fun t : ℝ => ‖z + X f t‖) ⁻¹' Set.Ioi (R₁ + 1 / ((k : ℝ) + 1))) :=
        isOpen_Ioi.preimage hcont
      obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hopen T (by
        simp only [Set.mem_preimage, Set.mem_Ioi]
        have := hmin_ge T ⟨hT0.le, le_rfl⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right T hδ)
      refine ⟨q, hT0.trans hq1, ⟨k, fun r hr => ?_⟩, fun m => ?_⟩
      · by_cases hrT : (r : ℝ) ≤ T
        · have h1 := hmin_ge (r : ℝ) ⟨hr.1, hrT⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        · push Not at hrT
          have hdist : dist (r : ℝ) T < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrT)]
            linarith [hr.2, hq2]
          exact (hbδ hdist).le
      · have hopen2 : IsOpen ((fun t : ℝ => ‖z + X f t‖) ⁻¹' Set.Ioi (R₂ - 1 / ((m : ℝ) + 1))) :=
          isOpen_Ioi.preimage hcont
        obtain ⟨δ2, hδ2, hbδ2⟩ := Metric.isOpen_iff.mp hopen2 T (by
          simp only [Set.mem_preimage, Set.mem_Ioi, hhit]
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith)
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hq1 (lt_add_of_pos_right T hδ2))
        refine ⟨r, ⟨hT0.le.trans hr1.le, (hr2.trans_le (min_le_left _ _)).le⟩, ?_⟩
        have hdist : dist (r : ℝ) T < δ2 := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
          linarith [hr2.trans_le (min_le_right _ _)]
        exact (hbδ2 hdist).le
    · rintro ⟨⟨h01, h02⟩, q, hq0, ⟨k, hlow⟩, hhigh⟩
      have hcont : Continuous (fun t : ℝ => ‖z + X f t‖) :=
        continuous_norm.comp (continuous_const.add (continuous_X f))
      have hlow_all : ∀ t ∈ Set.Icc (0 : ℝ) (q : ℝ), R₁ + 1 / ((k : ℝ) + 1) ≤ ‖z + X f t‖ := by
        intro t ht
        have hneg := le_on_Icc_of_rat hcont.neg hq0
          (fun r hr1 hr2 => neg_le_neg (hlow r ⟨hr1, hr2⟩)) t ht
        dsimp at hneg; linarith
      have hreach : ∃ t₁ ∈ Set.Icc (0 : ℝ) (q : ℝ), R₂ ≤ ‖z + X f t₁‖ := by
        have hcomp : IsCompact ((fun t : ℝ => ‖z + X f t‖) '' Set.Icc (0 : ℝ) (q : ℝ)) :=
          isCompact_Icc.image hcont
        have hne : ((fun t : ℝ => ‖z + X f t‖) '' Set.Icc (0 : ℝ) (q : ℝ)).Nonempty :=
          ⟨‖z + X f 0‖, 0, ⟨le_rfl, hq0.le⟩, rfl⟩
        obtain ⟨y, ⟨t₁, ht₁, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
        refine ⟨t₁, ht₁, ?_⟩
        by_contra hlt; push Not at hlt
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        obtain ⟨r, hr, hrm⟩ := hhigh m
        have hle : ‖z + X f r‖ ≤ ‖z + X f t₁‖ := hmax ⟨r, hr, rfl⟩
        linarith
      rcases hreach with ⟨t₁, ht₁, ht₁R₂⟩
      set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ R₂ ≤ ‖z + X f t‖}
      set T : ℝ := sInf S
      have hS_ne : S.Nonempty := ⟨t₁, ht₁.1, ht₁R₂⟩
      have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
      have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_Ici.preimage hcont)
      have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hT_le_q : T ≤ (q : ℝ) := (csInf_le hS_bdd ⟨ht₁.1, ht₁R₂⟩).trans ht₁.2
      have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 => by
        have h1 := hT_mem.2; rw [← h0] at h1; linarith
      have hlt_R₂ : ∀ t ∈ Set.Ico (0 : ℝ) T, ‖z + X f t‖ < R₂ := fun t ⟨ht0, htT⟩ => by
        by_contra hge; push Not at hge
        exact not_le_of_gt htT (csInf_le hS_bdd ⟨ht0, hge⟩)
      have hT_eq : ‖z + X f T‖ = R₂ := by
        apply le_antisymm _ hT_mem.2
        by_contra hgt; push Not at hgt
        have hopen : IsOpen ((fun s => ‖z + X f s‖) ⁻¹' Set.Ioi R₂) := isOpen_Ioi.preimage hcont
        obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen T hgt
        set s' := max 0 (T - δ / 2)
        have hs'1 : s' < T := max_lt hT_pos (by linarith)
        have hs'2 : s' ∈ Metric.ball T δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) (T - δ / 2)], by linarith⟩
        exact not_lt_of_ge (hlt_R₂ s' ⟨le_max_left _ _, hs'1⟩).le (hb hs'2)
      refine ⟨T, hT_pos, fun t ht => ⟨?_, hlt_R₂ t ht⟩, hT_eq⟩
      have h1 := hlow_all t ⟨ht.1, ht.2.le.trans hT_le_q⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  have hm_norm : ∀ r : ℝ, Measurable (fun p : ℂ × Ω => ‖p.1 + X p.2 r‖) := fun r =>
    (measurable_fst.add ((measurable_X_eval r).comp measurable_snd)).norm
  refine ((measurableSet_lt measurable_const (hm_norm 0)).inter
      (measurableSet_lt (hm_norm 0) measurable_const)).inter ?_
  refine MeasurableSet.iUnion fun (q : ℚ) => MeasurableSet.iUnion fun _ => ?_
  refine (MeasurableSet.iUnion fun (k : ℕ) => MeasurableSet.iInter fun (r : ℚ) => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (hm_norm (r : ℝ))).inter ?_
  exact MeasurableSet.iInter fun (m : ℕ) => MeasurableSet.iUnion fun (r : ℚ) => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (hm_norm (r : ℝ))

lemma measurableSet_annulusHitInner {R₁ R₂ : ℝ} (hR : R₁ < R₂) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ AnnulusHitInner R₁ R₂ p.1} := by
  have heq : {p : ℂ × Ω | p.2 ∈ AnnulusHitInner R₁ R₂ p.1} =
      {p : ℂ × Ω | R₁ < ‖p.1 + X p.2 0‖ ∧ ‖p.1 + X p.2 0‖ < R₂} ∩
      ⋃ q : ℚ, ⋃ (_ : (0 : ℝ) < (q : ℝ)),
        (⋃ k : ℕ, ⋂ r : ℚ, ⋂ (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (q : ℝ)),
          {p : ℂ × Ω | ‖p.1 + X p.2 (r : ℝ)‖ ≤ R₂ - 1 / ((k : ℝ) + 1)}) ∩
        (⋂ m : ℕ, ⋃ r : ℚ, ⋃ (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (q : ℝ)),
          {p : ℂ × Ω | ‖p.1 + X p.2 (r : ℝ)‖ ≤ R₁ + 1 / ((m : ℝ) + 1)}) := by
    ext ⟨z, f⟩
    simp only [AnnulusHitInner, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨T, hT0, hstay, hhit⟩
      have h0 : R₁ < ‖z + X f 0‖ ∧ ‖z + X f 0‖ < R₂ := hstay 0 ⟨le_rfl, hT0⟩
      refine ⟨h0, ?_⟩
      have hcont : Continuous (fun t : ℝ => ‖z + X f t‖) :=
        continuous_norm.comp (continuous_const.add (continuous_X f))
      have hcomp : IsCompact ((fun t : ℝ => ‖z + X f t‖) '' Set.Icc 0 T) :=
        isCompact_Icc.image hcont
      have hne : ((fun t : ℝ => ‖z + X f t‖) '' Set.Icc 0 T).Nonempty :=
        ⟨‖z + X f 0‖, 0, ⟨le_rfl, hT0.le⟩, rfl⟩
      obtain ⟨y, ⟨tₘ, htₘ, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
      have hlt : ‖z + X f tₘ‖ < R₂ := by
        rcases eq_or_lt_of_le htₘ.2 with rfl | hlt'
        · rw [hhit]; exact hR
        · exact (hstay tₘ ⟨htₘ.1, hlt'⟩).2
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (R₂ - ‖z + X f tₘ‖) / 2 by linarith)
      have hmax_le : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖z + X f t‖ < R₂ - 2 * (1 / ((k : ℝ) + 1)) := fun t ht => by
        have h1 : ‖z + X f t‖ ≤ ‖z + X f tₘ‖ := hmax ⟨t, ht, rfl⟩
        linarith
      have hopen : IsOpen ((fun t : ℝ => ‖z + X f t‖) ⁻¹' Set.Iio (R₂ - 1 / ((k : ℝ) + 1))) :=
        isOpen_Iio.preimage hcont
      obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hopen T (by
        simp only [Set.mem_preimage, Set.mem_Iio]
        have := hmax_le T ⟨hT0.le, le_rfl⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right T hδ)
      refine ⟨q, hT0.trans hq1, ⟨k, fun r hr => ?_⟩, fun m => ?_⟩
      · by_cases hrT : (r : ℝ) ≤ T
        · have h1 := hmax_le (r : ℝ) ⟨hr.1, hrT⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        · push Not at hrT
          have hdist : dist (r : ℝ) T < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrT)]
            linarith [hr.2, hq2]
          exact (hbδ hdist).le
      · have hopen2 : IsOpen ((fun t : ℝ => ‖z + X f t‖) ⁻¹' Set.Iio (R₁ + 1 / ((m : ℝ) + 1))) :=
          isOpen_Iio.preimage hcont
        obtain ⟨δ2, hδ2, hbδ2⟩ := Metric.isOpen_iff.mp hopen2 T (by
          simp only [Set.mem_preimage, Set.mem_Iio, hhit]
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith)
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hq1 (lt_add_of_pos_right T hδ2))
        refine ⟨r, ⟨hT0.le.trans hr1.le, (hr2.trans_le (min_le_left _ _)).le⟩, ?_⟩
        have hdist : dist (r : ℝ) T < δ2 := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
          linarith [hr2.trans_le (min_le_right _ _)]
        exact (hbδ2 hdist).le
    · rintro ⟨⟨h01, h02⟩, q, hq0, ⟨k, hhigh⟩, hlow⟩
      have hcont : Continuous (fun t : ℝ => ‖z + X f t‖) :=
        continuous_norm.comp (continuous_const.add (continuous_X f))
      have hhigh_all : ∀ t ∈ Set.Icc (0 : ℝ) (q : ℝ), ‖z + X f t‖ ≤ R₂ - 1 / ((k : ℝ) + 1) :=
        le_on_Icc_of_rat hcont hq0 (fun r hr1 hr2 => hhigh r ⟨hr1, hr2⟩)
      have hreach : ∃ t₁ ∈ Set.Icc (0 : ℝ) (q : ℝ), ‖z + X f t₁‖ ≤ R₁ := by
        have hcomp : IsCompact ((fun t : ℝ => ‖z + X f t‖) '' Set.Icc (0 : ℝ) (q : ℝ)) :=
          isCompact_Icc.image hcont
        have hne : ((fun t : ℝ => ‖z + X f t‖) '' Set.Icc (0 : ℝ) (q : ℝ)).Nonempty :=
          ⟨‖z + X f 0‖, 0, ⟨le_rfl, hq0.le⟩, rfl⟩
        obtain ⟨y, ⟨t₁, ht₁, rfl⟩, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
        refine ⟨t₁, ht₁, ?_⟩
        by_contra hgt; push Not at hgt
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        obtain ⟨r, hr, hrm⟩ := hlow m
        have hle : ‖z + X f t₁‖ ≤ ‖z + X f r‖ := hmin ⟨r, hr, rfl⟩
        linarith
      rcases hreach with ⟨t₁, ht₁, ht₁R₁⟩
      set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ‖z + X f t‖ ≤ R₁}
      set T : ℝ := sInf S
      have hS_ne : S.Nonempty := ⟨t₁, ht₁.1, ht₁R₁⟩
      have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
      have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_Iic.preimage hcont)
      have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hT_le_q : T ≤ (q : ℝ) := (csInf_le hS_bdd ⟨ht₁.1, ht₁R₁⟩).trans ht₁.2
      have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 => by
        have h1 := hT_mem.2; rw [← h0] at h1; linarith
      have hgt_R₁ : ∀ t ∈ Set.Ico (0 : ℝ) T, R₁ < ‖z + X f t‖ := fun t ⟨ht0, htT⟩ => by
        by_contra hle; push Not at hle
        exact not_le_of_gt htT (csInf_le hS_bdd ⟨ht0, hle⟩)
      have hT_eq : ‖z + X f T‖ = R₁ := by
        apply le_antisymm hT_mem.2
        by_contra hlt; push Not at hlt
        have hopen : IsOpen ((fun s => ‖z + X f s‖) ⁻¹' Set.Iio R₁) := isOpen_Iio.preimage hcont
        obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen T hlt
        set s' := max 0 (T - δ / 2)
        have hs'1 : s' < T := max_lt hT_pos (by linarith)
        have hs'2 : s' ∈ Metric.ball T δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) (T - δ / 2)], by linarith⟩
        exact not_lt_of_ge (hgt_R₁ s' ⟨le_max_left _ _, hs'1⟩).le (hb hs'2)
      refine ⟨T, hT_pos, fun t ht => ⟨hgt_R₁ t ht, ?_⟩, hT_eq⟩
      have h1 := hhigh_all t ⟨ht.1, ht.2.le.trans hT_le_q⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  have hm_norm : ∀ r : ℝ, Measurable (fun p : ℂ × Ω => ‖p.1 + X p.2 r‖) := fun r =>
    (measurable_fst.add ((measurable_X_eval r).comp measurable_snd)).norm
  refine ((measurableSet_lt measurable_const (hm_norm 0)).inter
      (measurableSet_lt (hm_norm 0) measurable_const)).inter ?_
  refine MeasurableSet.iUnion fun (q : ℚ) => MeasurableSet.iUnion fun _ => ?_
  refine (MeasurableSet.iUnion fun (k : ℕ) => MeasurableSet.iInter fun (r : ℚ) => MeasurableSet.iInter fun _ =>
      measurableSet_le (hm_norm (r : ℝ)) measurable_const).inter ?_
  exact MeasurableSet.iInter fun (m : ℕ) => MeasurableSet.iUnion fun (r : ℚ) => MeasurableSet.iUnion fun _ =>
    measurableSet_le (hm_norm (r : ℝ)) measurable_const

lemma annulusHitOuter_local {R₁ R₂ : ℝ} {z : ℂ} {t₀ : ℝ≥0} {f : Ω}
    (hstay : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), R₁ < ‖z + X f s‖ ∧ ‖z + X f s‖ < R₂) :
    f ∈ AnnulusHitOuter R₁ R₂ z ↔ shiftMap2 t₀ f ∈ AnnulusHitOuter R₁ R₂ (z + X f (t₀ : ℝ)) := by
  constructor
  · rintro ⟨T, hT0, hTstay, hThit⟩
    have ht₀_lt : (t₀ : ℝ) < T := by
      by_contra hle; push Not at hle
      have h2 := (hstay T ⟨hT0.le, hle⟩).2
      linarith
    refine ⟨T - (t₀ : ℝ), sub_pos.mpr ht₀_lt, fun u hu => ?_, ?_⟩
    · rw [X_shiftMap2 t₀ f hu.1, show (z + X f (t₀ : ℝ)) + (X f ((t₀ : ℝ) + u) - X f (t₀ : ℝ)) =
        z + X f ((t₀ : ℝ) + u) by ring]
      exact hTstay ((t₀ : ℝ) + u) ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
    · rw [X_shiftMap2 t₀ f (sub_nonneg.mpr ht₀_lt.le),
        show (z + X f (t₀ : ℝ)) + (X f ((t₀ : ℝ) + (T - (t₀ : ℝ))) - X f (t₀ : ℝ)) = z + X f T by
          rw [add_sub_cancel]; ring]
      exact hThit
  · rintro ⟨T', hT'0, hT'stay, hT'hit⟩
    refine ⟨(t₀ : ℝ) + T', by linarith [t₀.coe_nonneg, hT'0], fun t ht => ?_, ?_⟩
    · by_cases hle : t ≤ (t₀ : ℝ)
      · exact hstay t ⟨ht.1, hle⟩
      · push Not at hle
        have h1 := hT'stay (t - (t₀ : ℝ)) ⟨sub_nonneg.mpr hle.le, by linarith [ht.2]⟩
        rw [X_shiftMap2 t₀ f (sub_nonneg.mpr hle.le),
          show (z + X f (t₀ : ℝ)) + (X f ((t₀ : ℝ) + (t - (t₀ : ℝ))) - X f (t₀ : ℝ)) = z + X f t by
            rw [add_sub_cancel]; ring] at h1
        exact h1
    · rw [X_shiftMap2 t₀ f hT'0.le,
        show (z + X f (t₀ : ℝ)) + (X f ((t₀ : ℝ) + T') - X f (t₀ : ℝ)) = z + X f ((t₀ : ℝ) + T') by ring] at hT'hit
      exact hT'hit

lemma annulusHitOuter_rot {R₁ R₂ : ℝ} (θ : ℝ) (z : ℂ) :
    rotMap2 θ ⁻¹' AnnulusHitOuter R₁ R₂ (Complex.exp ((θ : ℂ) * Complex.I) * z) =
      AnnulusHitOuter R₁ R₂ z := by
  ext f
  simp only [Set.mem_preimage, AnnulusHitOuter, Set.mem_ofPred_eq, X_rotMap2]
  have hnorm : ∀ t : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) * z +
      Complex.exp ((θ : ℂ) * Complex.I) * X f t‖ = ‖z + X f t‖ := fun t => by
    rw [← mul_add, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [hnorm]

lemma ae_annulusHitOuter_or_inner {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {R₁ R₂ : ℝ} {z : ℂ} (h1 : R₁ < ‖z‖) (h2 : ‖z‖ < R₂) :
    ∀ᵐ f ∂(P.prod P), f ∈ AnnulusHitOuter R₁ R₂ z ∨ f ∈ AnnulusHitInner R₁ R₂ z := by
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal, ae_hits_sphere hB z h2] with f hX0 ⟨t₁, ht₁0, ht₁R₂⟩
  have hcont : Continuous (fun t : ℝ => ‖z + X f t‖) :=
    continuous_norm.comp (continuous_const.add (continuous_X f))
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ (‖z + X f t‖ ≤ R₁ ∨ R₂ ≤ ‖z + X f t‖)}
  set T : ℝ := sInf S
  have hS_ne : S.Nonempty := ⟨t₁, ht₁0, Or.inr ht₁R₂.ge⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter ((isClosed_Iic.preimage hcont).union (isClosed_Ici.preimage hcont))
  have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 => by
    have h := hT_mem.2; rw [← h0, hX0, add_zero] at h
    rcases h with ha | hb <;> linarith
  have hstay : ∀ t ∈ Set.Ico (0 : ℝ) T, R₁ < ‖z + X f t‖ ∧ ‖z + X f t‖ < R₂ := fun t ⟨ht0, htT⟩ => by
    constructor <;> (by_contra hbad; push Not at hbad)
    · exact not_le_of_gt htT (csInf_le hS_bdd ⟨ht0, Or.inl hbad⟩)
    · exact not_le_of_gt htT (csInf_le hS_bdd ⟨ht0, Or.inr hbad⟩)
  rcases hT_mem.2 with hle1 | hge2
  · right
    refine ⟨T, hT_pos, hstay, le_antisymm hle1 ?_⟩
    by_contra hlt; push Not at hlt
    have hopen : IsOpen ((fun s => ‖z + X f s‖) ⁻¹' Set.Iio R₁) := isOpen_Iio.preimage hcont
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen T hlt
    set s' := max 0 (T - δ / 2)
    have hs'1 : s' < T := max_lt hT_pos (by linarith)
    have hs'2 : s' ∈ Metric.ball T δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (T - δ / 2)], by linarith⟩
    exact not_lt_of_ge (hstay s' ⟨le_max_left _ _, hs'1⟩).1.le (hb hs'2)
  · left
    refine ⟨T, hT_pos, hstay, le_antisymm ?_ hge2⟩
    by_contra hgt; push Not at hgt
    have hopen : IsOpen ((fun s => ‖z + X f s‖) ⁻¹' Set.Ioi R₂) := isOpen_Ioi.preimage hcont
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen T hgt
    set s' := max 0 (T - δ / 2)
    have hs'1 : s' < T := max_lt hT_pos (by linarith)
    have hs'2 : s' ∈ Metric.ball T δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (T - δ / 2)], by linarith⟩
    exact not_lt_of_ge (hstay s' ⟨le_max_left _ _, hs'1⟩).2.le (hb hs'2)

set_option maxHeartbeats 600000 in
/-- Exact planar Brownian annulus exit probability: `P_z(hit R₂ before R₁) = log(‖z‖/R₁) / log(R₂/R₁)`. -/
theorem annulusExitProb_eq_log {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {z : ℂ} (hz1 : R₁ < ‖z‖) (hz2 : ‖z‖ < R₂) :
    (P.prod P).real (AnnulusHitOuter R₁ R₂ z) = Real.log (‖z‖ / R₁) / Real.log (R₂ / R₁) := by
  let μ := P.prod P
  set V : Set ℂ := {w : ℂ | R₁ < ‖w‖ ∧ ‖w‖ < R₂}
  have hV_open : IsOpen V :=
    (isOpen_Ioi.preimage continuous_norm).inter (isOpen_Iio.preimage continuous_norm)
  have hEv_meas : MeasurableSet {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ AnnulusHitOuter R₁ R₂ p.1} :=
    (hV_open.measurableSet.preimage measurable_fst).inter (measurableSet_annulusHitOuter hR)
  have hloc : ∀ w ∈ V, ∀ r > 0, Metric.ball w r ⊆ V → ∀ t₀ : ℝ≥0, ∀ f : Ω,
      (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), w + X f s ∈ Metric.ball w r) →
      (f ∈ AnnulusHitOuter R₁ R₂ w ↔ shiftMap2 t₀ f ∈ AnnulusHitOuter R₁ R₂ (w + X f (t₀ : ℝ))) :=
    fun w _ r _ hsub t₀ f hstay => annulusHitOuter_local fun s hs => hsub (hstay s hs)
  -- Radial symmetry: `μ.real (AnnulusHitOuter R₁ R₂ w) = μ.real (AnnulusHitOuter R₁ R₂ (‖w‖ : ℂ))`
  have hrad_C : ∀ w : ℂ, μ.real (AnnulusHitOuter R₁ R₂ w) = μ.real (AnnulusHitOuter R₁ R₂ (‖w‖ : ℂ)) := by
    intro w
    set α : ℝ := Complex.arg w
    have hpolar : w = Complex.exp ((α : ℂ) * Complex.I) * (‖w‖ : ℂ) := by
      rw [mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I w).symm
    have hm : MeasurableSet (AnnulusHitOuter R₁ R₂ w) := by
      have h := (measurableSet_annulusHitOuter hR).preimage
        (measurable_const.prodMk measurable_id : Measurable (fun f : Ω => (w, f)))
      exact h
    have hmp := measurePreserving_rotMap2 hB.toIsPreBrownianReal α
    have hpre : rotMap2 α ⁻¹' AnnulusHitOuter R₁ R₂ w = AnnulusHitOuter R₁ R₂ (‖w‖ : ℂ) := by
      conv_lhs => rw [hpolar]
      exact annulusHitOuter_rot α (‖w‖ : ℂ)
    rw [Measure.real, Measure.real, ← hpre, hmp.measure_preimage hm.nullMeasurableSet]
  let h : ℝ × ℝ → ℝ := fun p => μ.real (AnnulusHitOuter R₁ R₂ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
  let φ : ℝ → ℝ := fun r => μ.real (AnnulusHitOuter R₁ R₂ (r : ℂ))
  have hrad : ∀ p : ℝ × ℝ, R₁ < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) →
      Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < R₂ → h p = φ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    intro p _ _
    have hnorm : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    dsimp only [h, φ]
    rw [hrad_C, hnorm]
  have hc2_harm : ∀ r ∈ Set.Ioo R₁ R₂, ContDiffAt ℝ 2 h (r, 0) ∧
      deriv (fun x => deriv (fun x' => h (x', 0)) x) r +
      deriv (fun y => deriv (fun y' => h (r, y')) y) 0 = 0 := by
    intro r hr
    have hr0 : 0 < r := hR₁.trans hr.1
    have hmemV : (r : ℂ) ∈ V := by
      simp only [V, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact hr
    have hres := exitProb_contDiff_harmonic_of_local hB hV_open (AnnulusHitOuter R₁ R₂) hEv_meas hloc hmemV
    simpa [h] using hres
  -- Boundary limits via `exitProb_scale_decay`
  obtain ⟨c₀, hc₀_pos, hc₀_lt1, hdecay⟩ := exitProb_scale_decay hB
  have hlim1 : Tendsto φ (nhdsWithin R₁ (Set.Ioi R₁)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have htend0 : Tendsto (fun M : ℕ => (1 - c₀) ^ M) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    obtain ⟨M, hM⟩ := (tendsto_order.mp htend0).2 ε hε |>.exists
    set δ : ℝ := min (R₁ / (4 * (8 : ℝ) ^ M)) ((R₂ - R₁) / (2 * (8 : ℝ) ^ M))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hR) (by positivity))
    refine ⟨δ, hδ_pos, fun r hrI hrδ => ?_⟩
    rw [Set.mem_Ioi] at hrI
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrI)] at hrδ
    have h8M_pos : (0 : ℝ) < (8 : ℝ) ^ M := by positivity
    have h8M_R₁ : (8 : ℝ) ^ M * δ ≤ R₁ / 4 := by
      have h1 : δ ≤ R₁ / (4 * (8 : ℝ) ^ M) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have h8M_diff : (8 : ℝ) ^ M * δ ≤ (R₂ - R₁) / 2 := by
      have h1 : δ ≤ (R₂ - R₁) / (2 * (8 : ℝ) ^ M) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have hbound : φ r ≤ (1 - c₀) ^ M := by
      refine hdecay M (R₁ : ℂ) δ hδ_pos
        (fun k => ((R₁ - 2 * ((8 : ℝ) ^ k * δ) : ℝ) : ℂ))
        (fun k hk => ?_) (AnnulusHitOuter R₁ R₂)
        ((Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter (measurableSet_annulusHitOuter hR))
        ?_ ?_ (r : ℂ) ?_
      · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : R₁ - 2 * (8 ^ k * δ) - R₁ = -(2 * (8 ^ k * δ)) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
        linarith [show (0 : ℝ) < (8 : ℝ) ^ k * δ by positivity]
      · intro k hk w hw f hf1 hf2 hfEv
        rcases hfEv with ⟨T, hT0, hTstay, hThit⟩
        set ρ := (8 : ℝ) ^ k * δ
        have hρ_le : ρ ≤ (8 : ℝ) ^ M * δ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk.le) hδ_pos.le
        have hlt_R₂ : ∀ s ∈ Set.Icc (0 : ℝ) (ρ ^ 2), ‖w + X f s‖ < R₂ := fun s hs => by
          have h1 : dist (w + X f s) (R₁ : ℂ) < 7 * ρ := hf2 s hs
          have htri : ‖w + X f s‖ ≤ ‖(R₁ : ℂ)‖ + dist (w + X f s) (R₁ : ℂ) := by
            rw [dist_eq_norm]
            calc ‖w + X f s‖ = ‖(R₁ : ℂ) + (w + X f s - (R₁ : ℂ))‖ := by ring_nf
              _ ≤ ‖(R₁ : ℂ)‖ + ‖w + X f s - (R₁ : ℂ)‖ := norm_add_le _ _
          have h8k1 : 7 * ρ ≤ (8 : ℝ) ^ M * δ := by
            have hpow : (8 : ℝ) ^ (k + 1) ≤ (8 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hk
            have : 8 * ρ = (8 : ℝ) ^ (k + 1) * δ := by dsimp [ρ]; ring
            nlinarith [show (0 : ℝ) < ρ by positivity]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁] at htri
          linarith
        have hρ2_lt_T : ρ ^ 2 < T := by
          by_contra hle; push Not at hle
          linarith [hlt_R₂ T ⟨hT0.le, hle⟩]
        have hgt_R₁ : R₁ < ‖w + X f (ρ ^ 2)‖ := (hTstay (ρ ^ 2) ⟨sq_nonneg ρ, hρ2_lt_T⟩).1
        have hwk_pos : 0 ≤ R₁ - 2 * ρ := by linarith
        have hnorm_end : ‖w + X f (ρ ^ 2)‖ < R₁ := by
          have htri : ‖w + X f (ρ ^ 2)‖ ≤ ‖((R₁ - 2 * ρ : ℝ) : ℂ)‖ +
              ‖w + X f (ρ ^ 2) - ((R₁ - 2 * ρ : ℝ) : ℂ)‖ := by
            calc ‖w + X f (ρ ^ 2)‖ = ‖((R₁ - 2 * ρ : ℝ) : ℂ) + (w + X f (ρ ^ 2) - ((R₁ - 2 * ρ : ℝ) : ℂ))‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwk_pos] at htri
          linarith [show (0 : ℝ) < ρ by positivity]
        linarith
      · intro w _ t₀ f hstay hfEv
        rcases hfEv with ⟨T, hT0, hTstay, hThit⟩
        have hlt_R₂ : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), ‖w + X f s‖ < R₂ := fun s hs => by
          have htri : ‖w + X f s‖ ≤ ‖(R₁ : ℂ)‖ + dist (w + X f s) (R₁ : ℂ) := by
            rw [dist_eq_norm]
            calc ‖w + X f s‖ = ‖(R₁ : ℂ) + (w + X f s - (R₁ : ℂ))‖ := by ring_nf
              _ ≤ ‖(R₁ : ℂ)‖ + ‖w + X f s - (R₁ : ℂ)‖ := norm_add_le _ _
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁] at htri
          linarith [hstay s hs]
        have ht₀_lt : (t₀ : ℝ) < T := by
          by_contra hle; push Not at hle
          linarith [hlt_R₂ T ⟨hT0.le, hle⟩]
        exact (annulusHitOuter_local fun s hs => hTstay s ⟨hs.1, hs.2.trans_lt ht₀_lt⟩).mp ⟨T, hT0, hTstay, hThit⟩
      · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hrI)]
        exact hrδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hbound.trans_lt hM
  have hlim2 : Tendsto φ (nhdsWithin R₂ (Set.Iio R₂)) (nhds 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have htend0 : Tendsto (fun M : ℕ => (1 - c₀) ^ M) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    obtain ⟨M, hM⟩ := (tendsto_order.mp htend0).2 ε hε |>.exists
    set δ : ℝ := (R₂ - R₁) / (2 * (8 : ℝ) ^ M)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hR) (by positivity)
    refine ⟨δ, hδ_pos, fun r hrI hrδ => ?_⟩
    rw [Set.mem_Iio] at hrI
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrI)] at hrδ
    have h8M_diff : (8 : ℝ) ^ M * δ = (R₂ - R₁) / 2 := by
      dsimp only [δ]; field_simp [show (8 : ℝ) ^ M ≠ 0 by positivity]
    have hinner_ub : μ.real (AnnulusHitInner R₁ R₂ (r : ℂ)) ≤ (1 - c₀) ^ M := by
      refine hdecay M (R₂ : ℂ) δ hδ_pos
        (fun k => ((R₂ + 2 * ((8 : ℝ) ^ k * δ) : ℝ) : ℂ))
        (fun k hk => ?_) (AnnulusHitInner R₁ R₂)
        ((Metric.isOpen_ball.measurableSet.preimage measurable_fst).inter (measurableSet_annulusHitInner hR))
        ?_ ?_ (r : ℂ) ?_
      · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : R₂ + 2 * (8 ^ k * δ) - R₂ = 2 * (8 ^ k * δ) := by ring
        rw [this, abs_of_nonneg (by positivity)]
        linarith [show (0 : ℝ) < (8 : ℝ) ^ k * δ by positivity]
      · intro k hk w hw f hf1 hf2 hfEv
        rcases hfEv with ⟨T, hT0, hTstay, hThit⟩
        set ρ := (8 : ℝ) ^ k * δ
        have h8k1 : 7 * ρ ≤ (8 : ℝ) ^ M * δ := by
          have hpow : (8 : ℝ) ^ (k + 1) ≤ (8 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hk
          have : 8 * ρ = (8 : ℝ) ^ (k + 1) * δ := by dsimp [ρ]; ring
          nlinarith [show (0 : ℝ) < ρ by positivity]
        have hgt_R₁ : ∀ s ∈ Set.Icc (0 : ℝ) (ρ ^ 2), R₁ < ‖w + X f s‖ := fun s hs => by
          have htri : ‖(R₂ : ℂ)‖ ≤ ‖w + X f s‖ + dist (w + X f s) (R₂ : ℂ) := by
            rw [dist_eq_norm]
            calc ‖(R₂ : ℂ)‖ = ‖(w + X f s) - (w + X f s - (R₂ : ℂ))‖ := by ring_nf
              _ ≤ ‖w + X f s‖ + ‖w + X f s - (R₂ : ℂ)‖ := norm_sub_le _ _
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR₁.trans hR)] at htri
          linarith [hf2 s hs]
        have hρ2_lt_T : ρ ^ 2 < T := by
          by_contra hle; push Not at hle
          linarith [hgt_R₁ T ⟨hT0.le, hle⟩]
        have hlt_R₂ : ‖w + X f (ρ ^ 2)‖ < R₂ := (hTstay (ρ ^ 2) ⟨sq_nonneg ρ, hρ2_lt_T⟩).2
        have hnorm_end : R₂ < ‖w + X f (ρ ^ 2)‖ := by
          have htri : ‖((R₂ + 2 * ρ : ℝ) : ℂ)‖ ≤ ‖w + X f (ρ ^ 2)‖ +
              ‖w + X f (ρ ^ 2) - ((R₂ + 2 * ρ : ℝ) : ℂ)‖ := by
            calc ‖((R₂ + 2 * ρ : ℝ) : ℂ)‖ = ‖(w + X f (ρ ^ 2)) - (w + X f (ρ ^ 2) - ((R₂ + 2 * ρ : ℝ) : ℂ))‖ := by ring_nf
              _ ≤ _ := norm_sub_le _ _
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [show (0 : ℝ) < ρ by positivity])] at htri
          linarith [show (0 : ℝ) < ρ by positivity]
        linarith
      · intro w _ t₀ f hstay hfEv
        rcases hfEv with ⟨T, hT0, hTstay, hThit⟩
        have hgt_R₁ : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), R₁ < ‖w + X f s‖ := fun s hs => by
          have htri : ‖(R₂ : ℂ)‖ ≤ ‖w + X f s‖ + dist (w + X f s) (R₂ : ℂ) := by
            rw [dist_eq_norm]
            calc ‖(R₂ : ℂ)‖ = ‖(w + X f s) - (w + X f s - (R₂ : ℂ))‖ := by ring_nf
              _ ≤ ‖w + X f s‖ + ‖w + X f s - (R₂ : ℂ)‖ := norm_sub_le _ _
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR₁.trans hR)] at htri
          linarith [hstay s hs]
        have ht₀_lt : (t₀ : ℝ) < T := by
          by_contra hle; push Not at hle
          linarith [hgt_R₁ T ⟨hT0.le, hle⟩]
        refine ⟨T - (t₀ : ℝ), sub_pos.mpr ht₀_lt, fun u hu => ?_, ?_⟩
        · rw [X_shiftMap2 t₀ f hu.1, show (w + X f (t₀ : ℝ)) + (X f ((t₀ : ℝ) + u) - X f (t₀ : ℝ)) =
            w + X f ((t₀ : ℝ) + u) by ring]
          exact hTstay ((t₀ : ℝ) + u) ⟨by linarith [t₀.coe_nonneg, hu.1], by linarith [hu.2]⟩
        · rw [X_shiftMap2 t₀ f (sub_nonneg.mpr ht₀_lt.le),
            show (w + X f (t₀ : ℝ)) + (X f ((t₀ : ℝ) + (T - (t₀ : ℝ))) - X f (t₀ : ℝ)) = w + X f T by
              rw [add_sub_cancel]; ring]
          exact hThit
      · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hrI)]
        exact hrδ
    have hr_gt_R₁ : R₁ < r := by
      have h1 : δ ≤ (R₂ - R₁) / 2 := by
        have : (1 : ℝ) ≤ (8 : ℝ) ^ M := one_le_pow₀ (by norm_num)
        nlinarith [h8M_diff]
      linarith
    have hr_pos : 0 < r := hR₁.trans hr_gt_R₁
    have hcov : ∀ᵐ f ∂μ, f ∈ AnnulusHitOuter R₁ R₂ (r : ℂ) ∪ AnnulusHitInner R₁ R₂ (r : ℂ) := by
      refine ae_annulusHitOuter_or_inner hB ?_ ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]; exact hr_gt_R₁
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]; exact hrI
    have hsum1 : 1 ≤ φ r + μ.real (AnnulusHitInner R₁ R₂ (r : ℂ)) := by
      have h1 : μ Set.univ ≤ μ (AnnulusHitOuter R₁ R₂ (r : ℂ) ∪ AnnulusHitInner R₁ R₂ (r : ℂ)) :=
        measure_mono_ae (hcov.mono fun f hf _ => hf)
      have h2 : μ.real Set.univ ≤ φ r + μ.real (AnnulusHitInner R₁ R₂ (r : ℂ)) := by
        calc μ.real Set.univ
            ≤ μ.real (AnnulusHitOuter R₁ R₂ (r : ℂ) ∪ AnnulusHitInner R₁ R₂ (r : ℂ)) :=
              ENNReal.toReal_mono (measure_ne_top μ _) h1
          _ ≤ φ r + μ.real (AnnulusHitInner R₁ R₂ (r : ℂ)) := measureReal_union_le _ _
      simpa [Measure.real] using h2
    have hle1 : φ r ≤ 1 := probReal_le_one
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith
  have hformula := radial_harmonic_log hR₁ hR hrad
    (fun r hr => (hc2_harm r hr).1) (fun r hr => (hc2_harm r hr).2) hlim1 hlim2
  rw [hrad_C z]
  exact hformula ‖z‖ ⟨hz1, hz2⟩

/-- Specialized annulus exit probability for `R₁ = 1, R₂ = exp l`. -/
lemma annulusExitProb_one_exp {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l : ℝ} (hl : 0 < l) {z : ℂ} (hz1 : 1 < ‖z‖) (hz2 : ‖z‖ < Real.exp l) :
    (P.prod P).real (AnnulusHitOuter 1 (Real.exp l) z) = Real.log ‖z‖ / l := by
  have h := annulusExitProb_eq_log hB zero_lt_one (Real.one_lt_exp_iff.mpr hl) hz1 hz2
  simpa [div_one, Real.log_exp] using h

/-- For `‖z‖ = e` (`l > 1`), probability of hitting `{‖w‖ = 1}` before `{‖w‖ = e^l}` is `1 - 1 / l`. -/
lemma annulusHitInner_prob_exp_one {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l : ℝ} (hl : 1 < l) {z : ℂ} (hz : ‖z‖ = Real.exp 1) :
    (P.prod P).real (AnnulusHitInner 1 (Real.exp l) z) = 1 - 1 / l := by
  have hz1 : 1 < ‖z‖ := by rw [hz]; exact Real.one_lt_exp_iff.mpr zero_lt_one
  have hz2 : ‖z‖ < Real.exp l := by rw [hz]; exact Real.exp_lt_exp.mpr hl
  have hout : (P.prod P).real (AnnulusHitOuter 1 (Real.exp l) z) = 1 / l := by
    rw [annulusExitProb_one_exp hB (zero_lt_one.trans hl) hz1 hz2, hz, Real.log_exp]
  have hdisj : Disjoint (AnnulusHitOuter 1 (Real.exp l) z) (AnnulusHitInner 1 (Real.exp l) z) := by
    rw [Set.disjoint_left]
    rintro f ⟨T₁, hT₁0, hT₁stay, hT₁hit⟩ ⟨T₂, hT₂0, hT₂stay, hT₂hit⟩
    rcases lt_trichotomy T₁ T₂ with hlt | rfl | hgt
    · linarith [(hT₂stay T₁ ⟨hT₁0.le, hlt⟩).2]
    · linarith [Real.one_lt_exp_iff.mpr (zero_lt_one.trans hl)]
    · linarith [(hT₁stay T₂ ⟨hT₂0.le, hgt⟩).1]
  have hm_in : MeasurableSet (AnnulusHitInner 1 (Real.exp l) z) := by
    have h := (measurableSet_annulusHitInner (Real.one_lt_exp_iff.mpr (zero_lt_one.trans hl))).preimage
      (measurable_const.prodMk measurable_id : Measurable (fun f : Ω => (z, f)))
    have heq : (fun f : Ω => (z, f)) ⁻¹' {p : ℂ × Ω | p.2 ∈ AnnulusHitInner 1 (Real.exp l) p.1} =
        AnnulusHitInner 1 (Real.exp l) z := by ext f; rfl
    rwa [heq] at h
  have hcov : ∀ᵐ f ∂(P.prod P), f ∈ AnnulusHitOuter 1 (Real.exp l) z ∪ AnnulusHitInner 1 (Real.exp l) z :=
    ae_annulusHitOuter_or_inner hB hz1 hz2
  have hunion_enn : (P.prod P) (AnnulusHitOuter 1 (Real.exp l) z ∪ AnnulusHitInner 1 (Real.exp l) z) = 1 := by
    refine le_antisymm prob_le_one ?_
    have hle : (P.prod P) Set.univ ≤ (P.prod P) (AnnulusHitOuter 1 (Real.exp l) z ∪ AnnulusHitInner 1 (Real.exp l) z) :=
      measure_mono_ae (hcov.mono fun f hf _ => hf)
    rwa [measure_univ] at hle
  rw [measure_union hdisj hm_in] at hunion_enn
  have hsum : (P.prod P).real (AnnulusHitOuter 1 (Real.exp l) z) +
      (P.prod P).real (AnnulusHitInner 1 (Real.exp l) z) = 1 := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      hunion_enn, ENNReal.toReal_one]
  linarith

end

end Conjectures.BrownianBuriedPoints.AvoidanceAnnulusExit
