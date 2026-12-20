import Conjectures.BrownianBuriedPoints.Avoidance.StripLift
import Mathlib.Analysis.SpecificLimits.Normed

namespace Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.AvoidanceHarmonicMVP
open Conjectures.BrownianBuriedPoints.AvoidanceRotationalTube
open Conjectures.BrownianBuriedPoints.AvoidanceExitHarmonic
open Conjectures.BrownianBuriedPoints.AvoidanceAnnulusExit
open scoped ENNReal NNReal Real

noncomputable section

/-! ### Dyadic grid-domain exhaustion of an open strip `W ⊆ (0, l) × (-M, M)` -/

private def dyadicH (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

private lemma dyadicH_pos (n : ℕ) : 0 < dyadicH n := by
  unfold dyadicH; positivity

private def dyadicBox (l M : ℝ) (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (-(2 ^ n : ℤ)) ((2 ^ n : ℤ) * ((⌈l⌉₊ : ℤ) + 2)) ×ˢ
  Finset.Ico (-((2 ^ n : ℤ) * ((⌈M⌉₊ : ℤ) + 2))) ((2 ^ n : ℤ) * ((⌈M⌉₊ : ℤ) + 2))

private def dyadicCells (W : Set (ℝ × ℝ)) (l M : ℝ) (n : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (dyadicBox l M n).filter (fun c => gridCell (dyadicH n) c ⊆ W)

private def dyadicU (W : Set (ℝ × ℝ)) (l M : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  gridDomain (dyadicH n) (dyadicCells W l M n) ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)

private lemma dyadicU_subset (W : Set (ℝ × ℝ)) (l M : ℝ) (n : ℕ) :
    dyadicU W l M n ⊆ W := by
  classical
  intro p hp
  have hmem := interior_subset hp.1
  rcases Set.mem_iUnion₂.mp hmem with ⟨c, hc, hpc⟩
  have hsub : gridCell (dyadicH n) c ⊆ W := (Finset.mem_filter.mp hc).2
  exact hsub hpc

private lemma closure_dyadicU_subset (W : Set (ℝ × ℝ)) (l M : ℝ) (n : ℕ) :
    closure (dyadicU W l M n) ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ) ⊆ W := by
  classical
  intro p hp
  set K : Set (ℝ × ℝ) := ⋃ c ∈ dyadicCells W l M n, gridCell (dyadicH n) c
  have hK_closed : IsClosed K :=
    (Finset.finite_toSet _).isClosed_biUnion fun c _ => isClosed_Icc.prod isClosed_Icc
  have hU_sub_K : dyadicU W l M n ⊆ K := fun q hq => interior_subset hq.1
  have hpK : p ∈ K := (closure_minimal hU_sub_K hK_closed) hp.1
  rcases Set.mem_iUnion₂.mp hpK with ⟨c, hc, hpc⟩
  exact (Finset.mem_filter.mp hc).2 hpc

private lemma dyadicU_mono (W : Set (ℝ × ℝ)) (l M : ℝ) :
    Monotone (dyadicU W l M) := by
  classical
  refine monotone_nat_of_le_succ fun n => ?_
  have hU : (⋃ c ∈ dyadicCells W l M n, gridCell (dyadicH n) c) ⊆
      (⋃ c' ∈ dyadicCells W l M (n + 1), gridCell (dyadicH (n + 1)) c') := by
    intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨c, hc, ⟨hpc1, hpc2⟩⟩
    have hc_box := (Finset.mem_filter.mp hc).1
    have hc_sub := (Finset.mem_filter.mp hc).2
    have hh_eq : dyadicH n = 2 * dyadicH (n + 1) := by
      simp only [dyadicH, pow_succ]; ring
    have hh_pos : 0 < dyadicH (n + 1) := dyadicH_pos (n + 1)
    set d1 : ℤ := if p.1 ≤ ((2 * c.1 + 1 : ℤ) : ℝ) * dyadicH (n + 1) then 2 * c.1 else 2 * c.1 + 1
    set d2 : ℤ := if p.2 ≤ ((2 * c.2 + 1 : ℤ) : ℝ) * dyadicH (n + 1) then 2 * c.2 else 2 * c.2 + 1
    have hd1_mem : p.1 ∈ Set.Icc ((d1 : ℝ) * dyadicH (n + 1)) (((d1 : ℝ) + 1) * dyadicH (n + 1)) := by
      dsimp only [d1]
      split_ifs with h1
      · simp only [Int.cast_mul, Int.cast_ofNat]
        refine ⟨?_, ?_⟩
        · rw [hh_eq] at hpc1; linarith [hpc1.1]
        · push_cast at h1; linarith
      · simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
        push Not at h1; push_cast at h1
        rw [hh_eq] at hpc1
        exact ⟨h1.le, by linarith [hpc1.2]⟩
    have hd2_mem : p.2 ∈ Set.Icc ((d2 : ℝ) * dyadicH (n + 1)) (((d2 : ℝ) + 1) * dyadicH (n + 1)) := by
      dsimp only [d2]
      split_ifs with h2
      · simp only [Int.cast_mul, Int.cast_ofNat]
        refine ⟨?_, ?_⟩
        · rw [hh_eq] at hpc2; linarith [hpc2.1]
        · push_cast at h2; linarith
      · simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
        push Not at h2; push_cast at h2
        rw [hh_eq] at hpc2
        exact ⟨h2.le, by linarith [hpc2.2]⟩
    have hd_sub : gridCell (dyadicH (n + 1)) (d1, d2) ⊆ gridCell (dyadicH n) c := by
      rintro q ⟨hq1, hq2⟩
      rw [hh_eq]
      constructor
      · dsimp only [d1] at hq1
        split_ifs at hq1 with h1
        · simp only [Int.cast_mul, Int.cast_ofNat] at hq1
          exact ⟨by linarith [hq1.1], by linarith [hq1.2, hh_pos]⟩
        · simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hq1
          exact ⟨by linarith [hq1.1, hh_pos], by linarith [hq1.2]⟩
      · dsimp only [d2] at hq2
        split_ifs at hq2 with h2
        · simp only [Int.cast_mul, Int.cast_ofNat] at hq2
          exact ⟨by linarith [hq2.1], by linarith [hq2.2, hh_pos]⟩
        · simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hq2
          exact ⟨by linarith [hq2.1, hh_pos], by linarith [hq2.2]⟩
    have hd_box : (d1, d2) ∈ dyadicBox l M (n + 1) := by
      simp only [dyadicBox, Finset.mem_product, Finset.mem_Ico] at hc_box ⊢
      have hpow : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
      have hmul_l : 2 * (2 ^ n * ((⌈l⌉₊ : ℤ) + 2)) = 2 * 2 ^ n * ((⌈l⌉₊ : ℤ) + 2) := by ring
      have hmul_M : 2 * (2 ^ n * ((⌈M⌉₊ : ℤ) + 2)) = 2 * 2 ^ n * ((⌈M⌉₊ : ℤ) + 2) := by ring
      rw [hpow]
      constructor
      · dsimp only [d1]; split_ifs <;> omega
      · dsimp only [d2]; split_ifs <;> omega
    have hd_mem : (d1, d2) ∈ dyadicCells W l M (n + 1) :=
      Finset.mem_filter.mpr ⟨hd_box, hd_sub.trans hc_sub⟩
    exact Set.mem_biUnion hd_mem ⟨hd1_mem, hd2_mem⟩
  exact Set.inter_subset_inter_left _ (interior_mono hU)

private lemma compact_subset_dyadicDomain {l M : ℝ} (_hl : 1 ≤ l) (_hM : 1 ≤ M)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M)
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_sub : K ⊆ W) :
    ∃ n : ℕ, K ⊆ gridDomain (dyadicH n) (dyadicCells W l M n) := by
  classical
  by_cases hKne : K.Nonempty
  · have hWc_ne : Wᶜ.Nonempty := ⟨(0, 0), fun h => by linarith [(hW_sub h).1.1]⟩
    have hcomp_d : IsCompact ((fun p => Metric.infDist p Wᶜ) '' K) :=
      hK_comp.image (Metric.continuous_infDist_pt Wᶜ)
    obtain ⟨_, ⟨pm, hpmK, rfl⟩, hmin⟩ := hcomp_d.exists_isMinOn (hKne.image _) continuousOn_id
    have hδ_pos : 0 < Metric.infDist pm Wᶜ :=
      (hW_open.isClosed_compl.notMem_iff_infDist_pos hWc_ne).mp (fun h => h (hK_sub hpmK))
    set δ : ℝ := min (Metric.infDist pm Wᶜ) 1
    have hδ : 0 < δ := lt_min hδ_pos zero_lt_one
    have htend : Tendsto dyadicH atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n, hn⟩ := (tendsto_order.mp htend).2 (δ / 4) (by positivity) |>.exists
    refine ⟨n, fun p hpK => ?_⟩
    set h : ℝ := dyadicH n
    have hh_pos : 0 < h := dyadicH_pos n
    have hsub : Metric.ball p (h / 2) ⊆ ⋃ c ∈ dyadicCells W l M n, gridCell h c := by
      intro x hx
      set c : ℤ × ℤ := (⌊x.1 / h⌋, ⌊x.2 / h⌋)
      have hx_cell : x ∈ gridCell h c := by
        refine ⟨⟨(le_div_iff₀ hh_pos).mp (Int.floor_le _), ((div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)).le⟩,
          ⟨(le_div_iff₀ hh_pos).mp (Int.floor_le _), ((div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)).le⟩⟩
      have hcell_W : gridCell h c ⊆ W := by
        intro y hy
        have hdyx : dist y x ≤ h := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_le (abs_le.mpr ⟨by linarith [hy.1.1, hx_cell.1.2], by linarith [hy.1.2, hx_cell.1.1]⟩)
            (abs_le.mpr ⟨by linarith [hy.2.1, hx_cell.2.2], by linarith [hy.2.2, hx_cell.2.1]⟩)
        have hdyp : dist y p < Metric.infDist p Wᶜ := by
          have hle_p : Metric.infDist pm Wᶜ ≤ Metric.infDist p Wᶜ := hmin ⟨p, hpK, rfl⟩
          have htri : dist y p ≤ dist y x + dist x p := dist_triangle y x p
          have hxp : dist x p < h / 2 := Metric.mem_ball.mp hx
          have hδ_le : δ ≤ Metric.infDist pm Wᶜ := min_le_left _ _
          linarith
        by_contra hyW
        rw [dist_comm] at hdyp
        exact not_le_of_gt hdyp (Metric.infDist_le_dist_of_mem (show y ∈ Wᶜ from hyW))
      have hc_box : c ∈ dyadicBox l M n := by
        have hpW := hW_sub (hK_sub hpK)
        have hxp : dist x p < h / 2 := Metric.mem_ball.mp hx
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hxp
        have hx1 : |x.1 - p.1| < h / 2 := (le_max_left _ _).trans_lt hxp
        have hx2 : |x.2 - p.2| < h / 2 := (le_max_right _ _).trans_lt hxp
        have hh1 : h < 1 / 4 := hn.trans_le (by linarith [min_le_right (Metric.infDist pm Wᶜ) 1])
        have hx1_bd : -1 < x.1 ∧ x.1 < l + 1 := ⟨by linarith [(abs_lt.mp hx1).1, hpW.1.1],
          by linarith [(abs_lt.mp hx1).2, hpW.1.2]⟩
        have hx2_bd : -(M + 1) < x.2 ∧ x.2 < M + 1 := ⟨by linarith [(abs_lt.mp hx2).1, hpW.2.1],
          by linarith [(abs_lt.mp hx2).2, hpW.2.2]⟩
        have hinv : h⁻¹ = (2 : ℝ) ^ n := by
          simp only [h, dyadicH, inv_pow, inv_inv]
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        simp only [dyadicBox, Finset.mem_product, Finset.mem_Ico]
        constructor
        · constructor
          · have h1 : ((-(2 ^ n : ℤ) : ℤ) : ℝ) < x.1 / h := by
              rw [div_eq_mul_inv, hinv]; push_cast; nlinarith [hx1_bd.1]
            exact Int.le_floor.mpr h1.le
          · have h1 : x.1 / h < (((2 ^ n : ℤ) * ((⌈l⌉₊ : ℤ) + 2) : ℤ) : ℝ) := by
              rw [div_eq_mul_inv, hinv]; push_cast
              have hl_le : l ≤ (⌈l⌉₊ : ℝ) := Nat.le_ceil l
              nlinarith [hx1_bd.2]
            exact Int.floor_lt.mpr h1
        · constructor
          · have h1 : ((-((2 ^ n : ℤ) * ((⌈M⌉₊ : ℤ) + 2)) : ℤ) : ℝ) < x.2 / h := by
              rw [div_eq_mul_inv, hinv]; push_cast
              have hM_le : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
              nlinarith [hx2_bd.1]
            exact Int.le_floor.mpr h1.le
          · have h1 : x.2 / h < (((2 ^ n : ℤ) * ((⌈M⌉₊ : ℤ) + 2) : ℤ) : ℝ) := by
              rw [div_eq_mul_inv, hinv]; push_cast
              have hM_le : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
              nlinarith [hx2_bd.2]
            exact Int.floor_lt.mpr h1
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hc_box, hcell_W⟩) hx_cell
    exact mem_interior.mpr ⟨Metric.ball p (h / 2), hsub, Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
  · refine ⟨0, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    exact Set.empty_subset _

/-! ### Uniform continuity of `stripExitProb` near `{x = 1}` and dyadic chain bound -/

private lemma exists_uniform_stripExitProb_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l M B : ℝ} (_hl : 10 ≤ l) (_hM : 1 ≤ M)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
    (hU_bound : ∀ y₀ : ℝ, (1, y₀) ∈ U → stripExitProb (P.prod P) U l (1, y₀) ≤ B)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ ρ_x : ℝ, 0 < ρ_x ∧ ρ_x < min (ε / 4) (1 / 16) ∧
      ∀ y : ℝ, y ∈ Set.Icc (-M) M → ε / 2 ≤ Metric.infDist (1, y) Uᶜ →
        ∀ x : ℝ, |x - 1| < ρ_x → (x, y) ∈ U ∧ stripExitProb (P.prod P) U l (x, y) ≤ B + δ := by
  have hUc_ne : Uᶜ.Nonempty := ⟨(0, 0), fun h => by linarith [(hU_sub h).1.1]⟩
  set K' : Set (ℝ × ℝ) :=
    (Set.Icc (1 - min (ε / 4) (1 / 16)) (1 + min (ε / 4) (1 / 16)) ×ˢ Set.Icc (-M) M) ∩
    {p : ℝ × ℝ | ε / 4 ≤ Metric.infDist p Uᶜ}
  have hK'_comp : IsCompact K' :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_Ici.preimage (Metric.continuous_infDist_pt Uᶜ))
  have hK'_sub : K' ⊆ U := by
    intro p hp
    have hpos : 0 < Metric.infDist p Uᶜ := lt_of_lt_of_le (by positivity) hp.2
    by_contra hnot
    linarith [Metric.infDist_zero_of_mem (show p ∈ Uᶜ from hnot)]
  have hu_cont : ContinuousOn (stripExitProb (P.prod P) U l) U := fun p hp =>
    ((stripExitProb_contDiff_harmonic_open hB hU_open hU_sub).2 p hp).1.continuousAt.continuousWithinAt
  have huc : UniformContinuousOn (stripExitProb (P.prod P) U l) K' :=
    hK'_comp.uniformContinuousOn_of_continuous (hu_cont.mono hK'_sub)
  obtain ⟨ρ₀, hρ₀, hbρ₀⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  set ρ_x : ℝ := min (ρ₀ / 2) (min (ε / 4) (1 / 16) / 2)
  have hρx_pos : 0 < ρ_x := lt_min (by positivity) (by positivity)
  have hρx_lt : ρ_x < min (ε / 4) (1 / 16) :=
    (min_le_right _ _).trans_lt (by linarith [lt_min (show 0 < ε / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 16)])
  refine ⟨ρ_x, hρx_pos, hρx_lt, fun y hy hinf x hx => ?_⟩
  have hmem1 : (1, y) ∈ K' := by
    refine ⟨⟨⟨?_, ?_⟩, hy⟩, show ε / 4 ≤ Metric.infDist (1, y) Uᶜ by linarith⟩
    · linarith [lt_min (show 0 < ε / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 16)]
    · linarith [lt_min (show 0 < ε / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 16)]
  have hdist_xy : dist (x, y) (1, y) < ρ_x := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact max_lt hx hρx_pos
  have hmemx : (x, y) ∈ K' := by
    refine ⟨⟨⟨?_, ?_⟩, hy⟩, ?_⟩
    · linarith [(abs_lt.mp hx).1, hρx_lt]
    · linarith [(abs_lt.mp hx).2, hρx_lt]
    · show ε / 4 ≤ Metric.infDist (x, y) Uᶜ
      have hlip : Metric.infDist (1, y) Uᶜ - dist (x, y) (1, y) ≤ Metric.infDist (x, y) Uᶜ := by
        have h1 := Metric.infDist_le_infDist_add_dist (x := (1, y)) (y := (x, y)) (s := Uᶜ)
        rw [dist_comm] at h1; linarith
      have hlt_eps : dist (x, y) (1, y) < ε / 4 := hdist_xy.trans (hρx_lt.trans_le (min_le_left _ _))
      linarith
  refine ⟨hK'_sub hmemx, ?_⟩
  have hdist_u : dist (stripExitProb (P.prod P) U l (x, y)) (stripExitProb (P.prod P) U l (1, y)) < δ :=
    hbρ₀ (x, y) hmemx (1, y) hmem1 (hdist_xy.trans_le ((min_le_left _ _).trans (by linarith)))
  rw [Real.dist_eq] at hdist_u
  linarith [(abs_lt.mp hdist_u).2, hU_bound y (hK'_sub hmem1)]

private lemma measurableSet_prod_forall_Icc_norm_add_le {t r : ℝ} (ht : 0 < t) :
    MeasurableSet {pf : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖pf.1 + X pf.2 s‖ ≤ r} := by
  have heq : {pf : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖pf.1 + X pf.2 s‖ ≤ r} =
      ⋂ q : ℚ, ⋂ (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t),
        {pf : ℂ × Ω | ‖pf.1 + X pf.2 (q : ℝ)‖ ≤ r} := by
    ext ⟨z, f⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h q hq; exact h q hq
    · intro h s hs
      exact le_on_Icc_of_rat (continuous_norm.comp (continuous_const.add (continuous_X f)))
        ht (fun q h0 h1 => h q ⟨h0, h1⟩) s hs
  rw [heq]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_fst.add ((measurable_X_eval (q : ℝ)).comp measurable_snd)).norm measurable_const

private lemma measurableSet_prod_exists_Icc_norm_add_ge {t r : ℝ} (ht : 0 < t) :
    MeasurableSet {pf : ℂ × Ω | ∃ s ∈ Set.Icc (0 : ℝ) t, r ≤ ‖pf.1 + X pf.2 s‖} := by
  have heq : {pf : ℂ × Ω | ∃ s ∈ Set.Icc (0 : ℝ) t, r ≤ ‖pf.1 + X pf.2 s‖} =
      ⋂ n : ℕ, ({pf : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖pf.1 + X pf.2 s‖ ≤ r - 1 / ((n : ℝ) + 1)})ᶜ := by
    ext ⟨z, f⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_le]
    constructor
    · rintro ⟨s, hs, hsr⟩ n
      exact ⟨s, hs, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    · intro h
      have hcomp : IsCompact ((fun s => ‖z + X f s‖) '' Set.Icc (0 : ℝ) t) :=
        isCompact_Icc.image (continuous_norm.comp (continuous_const.add (continuous_X f)))
      have hne : ((fun s => ‖z + X f s‖) '' Set.Icc (0 : ℝ) t).Nonempty :=
        ⟨‖z + X f 0‖, 0, ⟨le_rfl, ht.le⟩, rfl⟩
      obtain ⟨_, ⟨s, hs, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
      refine ⟨s, hs, ?_⟩
      by_contra hlt; push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨s', hs', hs'gt⟩ := h n
      have hle : ‖z + X f s'‖ ≤ ‖z + X f s‖ := hmax ⟨s', hs', rfl⟩
      linarith
  rw [heq]
  exact MeasurableSet.iInter fun n => (measurableSet_prod_forall_Icc_norm_add_le ht).compl

private lemma measurableSet_prod_exists_Icc_norm_add_le {t r : ℝ} (ht : 0 < t) :
    MeasurableSet {pf : ℂ × Ω | ∃ s ∈ Set.Icc (0 : ℝ) t, ‖pf.1 + X pf.2 s‖ ≤ r} := by
  have heq : {pf : ℂ × Ω | ∃ s ∈ Set.Icc (0 : ℝ) t, ‖pf.1 + X pf.2 s‖ ≤ r} =
      ⋂ n : ℕ, ⋃ q : ℚ, ⋃ (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t),
        {pf : ℂ × Ω | ‖pf.1 + X pf.2 (q : ℝ)‖ ≤ r + 1 / ((n : ℝ) + 1)} := by
    ext ⟨z, f⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    have hcont : Continuous (fun s => ‖z + X f s‖) :=
      continuous_norm.comp (continuous_const.add (continuous_X f))
    constructor
    · rintro ⟨s, hs, hsr⟩ n
      have hopen : IsOpen ((fun u => ‖z + X f u‖) ⁻¹' Set.Iio (r + 1 / ((n : ℝ) + 1))) :=
        isOpen_Iio.preimage hcont
      obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hopen s (by
        simp only [Set.mem_preimage, Set.mem_Iio]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      by_cases hslt : s < t
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hslt (lt_add_of_pos_right s hδ))
        refine ⟨q, ⟨hs.1.trans hq1.le, (hq2.trans_le (min_le_left _ _)).le⟩, ?_⟩
        have hdist : dist (q : ℝ) s < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith [hq2.trans_le (min_le_right _ _)]
        exact (hbδ hdist).le
      · have hseq : s = t := le_antisymm hs.2 (not_lt.mp hslt)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt ht (sub_lt_self t hδ))
        refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le⟩, ?_⟩
        have hdist : dist (q : ℝ) s < δ := by
          rw [hseq, Real.dist_eq, abs_of_neg (sub_neg.mpr hq2)]; linarith [lt_of_le_of_lt (le_max_right _ _) hq1]
        exact (hbδ hdist).le
    · intro h
      have hcomp : IsCompact ((fun s => ‖z + X f s‖) '' Set.Icc (0 : ℝ) t) :=
        isCompact_Icc.image hcont
      have hne : ((fun s => ‖z + X f s‖) '' Set.Icc (0 : ℝ) t).Nonempty :=
        ⟨‖z + X f 0‖, 0, ⟨le_rfl, ht.le⟩, rfl⟩
      obtain ⟨_, ⟨s, hs, rfl⟩, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
      refine ⟨s, hs, ?_⟩
      by_contra hgt; push Not at hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      obtain ⟨q, hq, hqn⟩ := h n
      have hle : ‖z + X f s‖ ≤ ‖z + X f q‖ := hmin ⟨q, hq, rfl⟩
      linarith
  rw [heq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    measurableSet_le (measurable_fst.add ((measurable_X_eval (q : ℝ)).comp measurable_snd)).norm measurable_const

/-! ### Dyadic chain events `StepBase`, `Ae`, `Ain`, `ChainD` -/

private def Ygrid (M : ℝ) : Finset ℝ :=
  (Finset.range (⌈16 * (M + 2)⌉₊ + 2)).image (fun j : ℕ => -(M + 2) + (j : ℝ) / 8)

private lemma exists_Ygrid_near {M y : ℝ} (_hM : 1 ≤ M) (hy : y ∈ Set.Icc (-M) M) :
    ∃ y_c ∈ Ygrid M, |y - y_c| ≤ 1 / 16 := by
  set j : ℕ := ⌊8 * (y + (M + 2)) + 1 / 2⌋₊
  have harg_nn : 0 ≤ 8 * (y + (M + 2)) + 1 / 2 := by linarith [hy.1]
  have hj_lt : j < ⌈16 * (M + 2)⌉₊ + 2 := by
    have h1 : (j : ℝ) ≤ 8 * (y + (M + 2)) + 1 / 2 := Nat.floor_le harg_nn
    have h2 : 8 * (y + (M + 2)) + 1 / 2 < (⌈16 * (M + 2)⌉₊ : ℝ) + 2 := by
      linarith [hy.2, Nat.le_ceil (16 * (M + 2))]
    exact_mod_cast (h1.trans_lt h2)
  refine ⟨-(M + 2) + (j : ℝ) / 8, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩, ?_⟩
  have hfl1 : (j : ℝ) ≤ 8 * (y + (M + 2)) + 1 / 2 := Nat.floor_le harg_nn
  have hfl2 : 8 * (y + (M + 2)) + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

private def Qgrid (M : ℝ) : Finset ℤ :=
  Finset.Icc (-((⌈M / (2 * Real.pi)⌉₊ : ℤ) + 2)) ((⌈M / (2 * Real.pi)⌉₊ : ℤ) + 2)

private lemma mem_Qgrid_of_Icc {M y : ℝ} {q : ℤ}
    (hy : y ∈ Set.Ioc (-Real.pi) Real.pi) (hmem : y + 2 * Real.pi * (q : ℝ) ∈ Set.Icc (-M) M) :
    q ∈ Qgrid M := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hceil : M / (2 * Real.pi) ≤ (⌈M / (2 * Real.pi)⌉₊ : ℝ) := Nat.le_ceil _
  have hM_le : M ≤ (⌈M / (2 * Real.pi)⌉₊ : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp hceil
  simp only [Qgrid, Finset.mem_Icc]
  constructor
  · have h1 : -(((⌈M / (2 * Real.pi)⌉₊ : ℤ) + 2 : ℤ) : ℝ) < (q : ℝ) := by
      push_cast; nlinarith [hmem.1, hy.2, hM_le]
    exact_mod_cast h1.le
  · have h1 : (q : ℝ) < (((⌈M / (2 * Real.pi)⌉₊ : ℤ) + 2 : ℤ) : ℝ) := by
      push_cast; nlinarith [hmem.2, hy.1, hM_le]
    exact_mod_cast h1.le

private def StepBase (U : Set (ℝ × ℝ)) (l M ε ρ_x : ℝ) (w : ℂ) : Set Ω :=
  {g : Ω | ∃ q ∈ Qgrid M,
    let p' : ℝ × ℝ := (Real.log ‖w‖, Complex.arg w + 2 * Real.pi * (q : ℝ))
    |p'.1 - 1| < ρ_x ∧ p'.2 ∈ Set.Icc (-M) M ∧
    ε / 2 ≤ Metric.infDist (1, p'.2) Uᶜ ∧
    ∃ y_c ∈ Ygrid M, |p'.2 - y_c| ≤ 1 / 16 ∧
      g ∈ StripHitEventFrom U l (1, y_c) (Real.exp 1 / 2) w}

private lemma measurableSet_stepBase {U : Set (ℝ × ℝ)} {l M ε ρ_x : ℝ}
    (hU_open : IsOpen U) (hU_sub : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ) :
    MeasurableSet {wg : ℂ × Ω | wg.2 ∈ StepBase U l M ε ρ_x wg.1} := by
  have heq : {wg : ℂ × Ω | wg.2 ∈ StepBase U l M ε ρ_x wg.1} =
      ⋃ q ∈ Qgrid M,
        ({wg : ℂ × Ω | |Real.log ‖wg.1‖ - 1| < ρ_x} ∩
         {wg : ℂ × Ω | Complex.arg wg.1 + 2 * Real.pi * (q : ℝ) ∈ Set.Icc (-M) M} ∩
         {wg : ℂ × Ω | ε / 2 ≤ Metric.infDist ((1 : ℝ), Complex.arg wg.1 + 2 * Real.pi * (q : ℝ)) Uᶜ} ∩
         ⋃ y_c ∈ Ygrid M,
           {wg : ℂ × Ω | |Complex.arg wg.1 + 2 * Real.pi * (q : ℝ) - y_c| ≤ 1 / 16} ∩
           {wg : ℂ × Ω | wg.2 ∈ StripHitEventFrom U l (1, y_c) (Real.exp 1 / 2) wg.1}) := by
    ext ⟨w, g⟩
    simp only [StepBase, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨q, hq, h1, h2, h3, y_c, hyc, h4, h5⟩
      exact ⟨q, hq, ⟨⟨⟨h1, h2⟩, h3⟩, y_c, hyc, h4, h5⟩⟩
    · rintro ⟨q, hq, ⟨⟨⟨h1, h2⟩, h3⟩, y_c, hyc, h4, h5⟩⟩
      exact ⟨q, hq, h1, h2, h3, y_c, hyc, h4, h5⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  have hm_x : Measurable (fun wg : ℂ × Ω => Real.log ‖wg.1‖) :=
    Real.measurable_log.comp (continuous_norm.measurable.comp measurable_fst)
  have hm_y : Measurable (fun wg : ℂ × Ω => Complex.arg wg.1 + 2 * Real.pi * (q : ℝ)) :=
    (Complex.measurable_arg.comp measurable_fst).add measurable_const
  refine (((measurableSet_lt (continuous_abs.measurable.comp (hm_x.sub measurable_const)) measurable_const).inter
    ((isClosed_Icc.measurableSet).preimage hm_y)).inter
    (measurableSet_le measurable_const ((Metric.continuous_infDist_pt Uᶜ).measurable.comp
      (measurable_const.prodMk hm_y)))).inter ?_
  refine Finset.measurableSet_biUnion _ fun y_c _ => ?_
  exact (measurableSet_le (continuous_abs.measurable.comp (hm_y.sub measurable_const)) measurable_const).inter
    (measurableSet_stripHitEventFrom hU_open hU_sub (1, y_c) le_rfl)

private lemma prob_stepBase_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l M B ε δ ρ_x : ℝ} (hB_nn : 0 ≤ B) (hδ : 0 < δ) (hε : 0 < ε)
    (_hρx_lt : ρ_x < min (ε / 4) (1 / 16))
    {W U : Set (ℝ × ℝ)} (hU_sub_W : U ⊆ W)
    (_hU_sub_strip : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
    (hW_lifts : ∀ y : ℝ, ∃ q₁ q₂ : ℤ, ∀ q : ℤ,
      (1, y + 2 * Real.pi * (q : ℝ)) ∈ W → q = q₁ ∨ q = q₂)
    (hunif : ∀ y : ℝ, y ∈ Set.Icc (-M) M → ε / 2 ≤ Metric.infDist (1, y) Uᶜ →
      ∀ x : ℝ, |x - 1| < ρ_x → (x, y) ∈ U ∧ stripExitProb (P.prod P) U l (x, y) ≤ B + δ)
    (w : ℂ) (hw_ne : w ≠ 0) :
    (P.prod P) (StepBase U l M ε ρ_x w) ≤ ENNReal.ofReal (2 * (B + δ)) := by
  let μ := P.prod P
  obtain ⟨q₁, q₂, hq12⟩ := hW_lifts (Complex.arg w)
  let p_of : ℤ → ℝ × ℝ := fun q => (Real.log ‖w‖, Complex.arg w + 2 * Real.pi * (q : ℝ))
  have hE_pof : ∀ q : ℤ, E (p_of q) = w := fun q => by
    unfold E AvoidanceHarmonicMVP.E p_of
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have h1 : ((Real.log ‖w‖ : ℝ) : ℂ) + ((Complex.arg w + 2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I =
        ((Real.log ‖w‖ : ℝ) : ℂ) + ((Complex.arg w : ℝ) : ℂ) * Complex.I +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log hnorm_pos]
    exact Complex.norm_mul_exp_arg_mul_I w
  -- For any `q`, if `g ∈ StepBase` via `q` and `X g 0 = 0`, then `g ∈ StripHitEvent U l (p_of q)`!
  have hsub_ae : ∀ᵐ g ∂μ, g ∈ StepBase U l M ε ρ_x w →
      (q₁ ∈ Qgrid M ∧ |Real.log ‖w‖ - 1| < ρ_x ∧ (p_of q₁).2 ∈ Set.Icc (-M) M ∧
        ε / 2 ≤ Metric.infDist (1, (p_of q₁).2) Uᶜ ∧ g ∈ StripHitEvent U l (p_of q₁)) ∨
      (q₂ ∈ Qgrid M ∧ |Real.log ‖w‖ - 1| < ρ_x ∧ (p_of q₂).2 ∈ Set.Icc (-M) M ∧
        ε / 2 ≤ Metric.infDist (1, (p_of q₂).2) Uᶜ ∧ g ∈ StripHitEvent U l (p_of q₂)) := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hX0 hg
    rcases hg with ⟨q, hqQ, hx, hy, hinf, y_c, _, hyc, hgFrom⟩
    have h1U : (1, (p_of q).2) ∈ U := by
      by_contra hnot
      linarith [Metric.infDist_zero_of_mem (show (1, (p_of q).2) ∈ Uᶜ from hnot)]
    have hq_eq : q = q₁ ∨ q = q₂ := hq12 q (hU_sub_W h1U)
    have hdy : |(p_of q).2 - y_c| < Real.pi := by linarith [Real.two_le_pi]
    have hinv_eq : invE (1, y_c) (w + X g 0) = p_of q := by
      rw [hX0, add_zero, ← hE_pof q]
      exact invE_E hdy
    have hgStrip : g ∈ StripHitEvent U l (p_of q) := by
      rcases hgFrom with ⟨_, T, hT0, Z, hZc, hZ0, hZE, hZU, hZT⟩
      rw [hinv_eq] at hZ0
      exact ⟨T, hT0, Z, hZc, hZ0, fun t ht => by rw [hZE t ht, hE_pof q], hZU, hZT⟩
    rcases hq_eq with rfl | rfl
    · exact Or.inl ⟨hqQ, hx, hy, hinf, hgStrip⟩
    · exact Or.inr ⟨hqQ, hx, hy, hinf, hgStrip⟩
  let S1 : Set Ω := if |Real.log ‖w‖ - 1| < ρ_x ∧ (p_of q₁).2 ∈ Set.Icc (-M) M ∧
      ε / 2 ≤ Metric.infDist (1, (p_of q₁).2) Uᶜ then StripHitEvent U l (p_of q₁) else ∅
  let S2 : Set Ω := if |Real.log ‖w‖ - 1| < ρ_x ∧ (p_of q₂).2 ∈ Set.Icc (-M) M ∧
      ε / 2 ≤ Metric.infDist (1, (p_of q₂).2) Uᶜ then StripHitEvent U l (p_of q₂) else ∅
  have hle1 : μ S1 ≤ ENNReal.ofReal (B + δ) := by
    dsimp only [S1]
    split_ifs with h
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hunif (p_of q₁).2 h.2.1 h.2.2 (Real.log ‖w‖) h.1).2
    · simp
  have hle2 : μ S2 ≤ ENNReal.ofReal (B + δ) := by
    dsimp only [S2]
    split_ifs with h
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hunif (p_of q₂).2 h.2.1 h.2.2 (Real.log ‖w‖) h.1).2
    · simp
  have hcov : ∀ᵐ g ∂μ, g ∈ StepBase U l M ε ρ_x w → g ∈ S1 ∪ S2 := by
    filter_upwards [hsub_ae] with g hg hmem
    rcases hg hmem with ⟨_, h1, h2, h3, h4⟩ | ⟨_, h1, h2, h3, h4⟩
    · exact Or.inl (by simp [S1, h1, h2, h3, h4])
    · exact Or.inr (by simp [S2, h1, h2, h3, h4])
  calc μ (StepBase U l M ε ρ_x w)
      ≤ μ (S1 ∪ S2) := measure_mono_ae hcov
    _ ≤ μ S1 + μ S2 := measure_union_le S1 S2
    _ ≤ ENNReal.ofReal (B + δ) + ENNReal.ofReal (B + δ) := by exact add_le_add hle1 hle2
    _ = ENNReal.ofReal (2 * (B + δ)) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

private def stepN (N k : ℕ) : ℝ≥0 := (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ N)

private lemma stepN_coe (N k : ℕ) : (stepN N k : ℝ) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N := by
  simp [stepN]

private lemma stepN_pos (N k : ℕ) : (0 : ℝ) < (stepN N k : ℝ) := by
  rw [stepN_coe]; positivity

private def Ae (ρ_w : ℝ) (N : ℕ) (z : ℂ) (k : ℕ) : Set Ω :=
  {f : Ω | (∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), ‖z + X f s‖ < Real.exp 1) ∧
    (∃ s ∈ Set.Icc (0 : ℝ) (stepN N k : ℝ), Real.exp 1 ≤ ‖z + X f s‖) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) (stepN N k : ℝ), ‖z + X f s‖ ≤ Real.exp 1 + ρ_w / 2) ∧
    Real.exp 1 - ρ_w / 2 ≤ ‖z + X f (stepN N k : ℝ)‖}

private def Ain (l : ℝ) (N : ℕ) (w : ℂ) (k : ℕ) : Set Ω :=
  {g : Ω | (∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), 1 < ‖w + X g s‖ ∧ ‖w + X g s‖ < Real.exp l) ∧
    (∃ s ∈ Set.Icc (0 : ℝ) (stepN N k : ℝ), ‖w + X g s‖ ≤ 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) (stepN N k : ℝ), ‖w + X g s‖ < Real.exp l) ∧
    ‖w + X g (stepN N k : ℝ)‖ < 3 / 2}

private lemma measurableSet_prod_Ae (ρ_w : ℝ) (N k : ℕ) :
    MeasurableSet {zf : ℂ × Ω | zf.2 ∈ Ae ρ_w N zf.1 k} := by
  have h1 : MeasurableSet {zf : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), ‖zf.1 + X zf.2 s‖ < Real.exp 1} := by
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.cast_zero]
      have heq : {zf : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((0 : ℝ) / (2 : ℝ) ^ N), ‖zf.1 + X zf.2 s‖ < Real.exp 1} =
          {zf : ℂ × Ω | ‖zf.1 + X zf.2 0‖ < Real.exp 1} := by ext ⟨z, f⟩; simp
      rw [heq]; exact measurableSet_lt (measurable_fst.add ((measurable_X_eval 0).comp measurable_snd)).norm measurable_const
    · have heq : {zf : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), ‖zf.1 + X zf.2 s‖ < Real.exp 1} =
          ({zf : ℂ × Ω | ∃ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), Real.exp 1 ≤ ‖zf.1 + X zf.2 s‖})ᶜ := by
        ext ⟨z, f⟩; simp [not_exists, not_le]
      rw [heq]; exact (measurableSet_prod_exists_Icc_norm_add_ge (by positivity)).compl
  exact h1.inter ((measurableSet_prod_exists_Icc_norm_add_ge (stepN_pos N k)).inter
    ((measurableSet_prod_forall_Icc_norm_add_le (stepN_pos N k)).inter
      (measurableSet_le measurable_const (measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).norm)))

private lemma measurableSet_prod_Ain (l : ℝ) (N k : ℕ) :
    MeasurableSet {wg : ℂ × Ω | wg.2 ∈ Ain l N wg.1 k} := by
  have h1a : MeasurableSet {wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), 1 < ‖wg.1 + X wg.2 s‖} := by
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.cast_zero]
      have heq : {wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((0 : ℝ) / (2 : ℝ) ^ N), 1 < ‖wg.1 + X wg.2 s‖} =
          {wg : ℂ × Ω | 1 < ‖wg.1 + X wg.2 0‖} := by ext ⟨w, g⟩; simp
      rw [heq]; exact measurableSet_lt measurable_const (measurable_fst.add ((measurable_X_eval 0).comp measurable_snd)).norm
    · have heq : {wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), 1 < ‖wg.1 + X wg.2 s‖} =
          ({wg : ℂ × Ω | ∃ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), ‖wg.1 + X wg.2 s‖ ≤ 1})ᶜ := by
        ext ⟨w, g⟩; simp [not_exists, not_le]
      rw [heq]; exact (measurableSet_prod_exists_Icc_norm_add_le (by positivity)).compl
  have h1b : MeasurableSet {wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), ‖wg.1 + X wg.2 s‖ < Real.exp l} := by
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.cast_zero]
      have heq : {wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((0 : ℝ) / (2 : ℝ) ^ N), ‖wg.1 + X wg.2 s‖ < Real.exp l} =
          {wg : ℂ × Ω | ‖wg.1 + X wg.2 0‖ < Real.exp l} := by ext ⟨w, g⟩; simp
      rw [heq]; exact measurableSet_lt (measurable_fst.add ((measurable_X_eval 0).comp measurable_snd)).norm measurable_const
    · have heq : {wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), ‖wg.1 + X wg.2 s‖ < Real.exp l} =
          ({wg : ℂ × Ω | ∃ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), Real.exp l ≤ ‖wg.1 + X wg.2 s‖})ᶜ := by
        ext ⟨w, g⟩; simp [not_exists, not_le]
      rw [heq]; exact (measurableSet_prod_exists_Icc_norm_add_ge (by positivity)).compl
  have h3 : MeasurableSet {wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (stepN N k : ℝ), ‖wg.1 + X wg.2 s‖ < Real.exp l} := by
    have heq : {wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (stepN N k : ℝ), ‖wg.1 + X wg.2 s‖ < Real.exp l} =
        ({wg : ℂ × Ω | ∃ s ∈ Set.Icc (0 : ℝ) (stepN N k : ℝ), Real.exp l ≤ ‖wg.1 + X wg.2 s‖})ᶜ := by
      ext ⟨w, g⟩; simp [not_exists, not_le]
    rw [heq]; exact (measurableSet_prod_exists_Icc_norm_add_ge (stepN_pos N k)).compl
  have heq : {wg : ℂ × Ω | wg.2 ∈ Ain l N wg.1 k} =
      ({wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), 1 < ‖wg.1 + X wg.2 s‖} ∩
       {wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ N), ‖wg.1 + X wg.2 s‖ < Real.exp l}) ∩
      ({wg : ℂ × Ω | ∃ s ∈ Set.Icc (0 : ℝ) (stepN N k : ℝ), ‖wg.1 + X wg.2 s‖ ≤ 1} ∩
       ({wg : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (stepN N k : ℝ), ‖wg.1 + X wg.2 s‖ < Real.exp l} ∩
        {wg : ℂ × Ω | ‖wg.1 + X wg.2 (stepN N k : ℝ)‖ < 3 / 2})) := by
    ext ⟨w, g⟩
    simp only [Ain, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨h1, h2, h3', h4⟩ => ⟨⟨fun s hs => (h1 s hs).1, fun s hs => (h1 s hs).2⟩, h2, h3', h4⟩,
      fun ⟨⟨h1a', h1b'⟩, h2, h3', h4⟩ => ⟨fun s hs => ⟨h1a' s hs, h1b' s hs⟩, h2, h3', h4⟩⟩
  rw [heq]
  exact (h1a.inter h1b).inter ((measurableSet_prod_exists_Icc_norm_add_le (stepN_pos N k)).inter
    (h3.inter (measurableSet_lt (measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).norm measurable_const)))

private lemma stop_Ae (ρ_w : ℝ) (N : ℕ) (z : ℂ) (k : ℕ) :
    stopMap2 (stepN N k) ⁻¹' Ae ρ_w N z k = Ae ρ_w N z k := by
  ext f
  have hle_k : (k : ℝ) / (2 : ℝ) ^ N ≤ (stepN N k : ℝ) := by
    rw [stepN_coe]; gcongr; exact_mod_cast Nat.le_succ k
  simp only [Ae, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [X_stopMap2_of_le (stepN N k) f le_rfl]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · exact forall_congr' fun s => imp_congr_right fun hs => by
      rw [X_stopMap2_of_le (stepN N k) f (hs.2.trans hle_k)]
  · exact exists_congr fun s => and_congr_right fun hs => by
      rw [X_stopMap2_of_le (stepN N k) f hs.2]
  · exact forall_congr' fun s => imp_congr_right fun hs => by
      rw [X_stopMap2_of_le (stepN N k) f hs.2]

private lemma disj_Ae (ρ_w : ℝ) (N : ℕ) (z : ℂ) :
    Pairwise fun i j => Disjoint (Ae ρ_w N z i) (Ae ρ_w N z j) := fun i j hij => by
  dsimp only
  rw [Set.disjoint_left]
  intro f hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rcases hi.2.1 with ⟨s, hs, hsr⟩
    have hs_le : s ≤ (j : ℝ) / (2 : ℝ) ^ N := hs.2.trans (by
      rw [stepN_coe]; gcongr; exact_mod_cast hlt)
    exact not_le_of_gt (hj.1 s ⟨hs.1, hs_le⟩) hsr
  · rcases hj.2.1 with ⟨s, hs, hsr⟩
    have hs_le : s ≤ (i : ℝ) / (2 : ℝ) ^ N := hs.2.trans (by
      rw [stepN_coe]; gcongr; exact_mod_cast hgt)
    exact not_le_of_gt (hi.1 s ⟨hs.1, hs_le⟩) hsr

private lemma stop_Ain (l : ℝ) (N : ℕ) (w : ℂ) (k : ℕ) :
    stopMap2 (stepN N k) ⁻¹' Ain l N w k = Ain l N w k := by
  ext g
  have hle_k : (k : ℝ) / (2 : ℝ) ^ N ≤ (stepN N k : ℝ) := by
    rw [stepN_coe]; gcongr; exact_mod_cast Nat.le_succ k
  simp only [Ain, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [X_stopMap2_of_le (stepN N k) g le_rfl]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · exact forall_congr' fun s => imp_congr_right fun hs => by
      rw [X_stopMap2_of_le (stepN N k) g (hs.2.trans hle_k)]
  · exact exists_congr fun s => and_congr_right fun hs => by
      rw [X_stopMap2_of_le (stepN N k) g hs.2]
  · exact forall_congr' fun s => imp_congr_right fun hs => by
      rw [X_stopMap2_of_le (stepN N k) g hs.2]

private lemma disj_Ain (l : ℝ) (N : ℕ) (w : ℂ) :
    Pairwise fun i j => Disjoint (Ain l N w i) (Ain l N w j) := fun i j hij => by
  dsimp only
  rw [Set.disjoint_left]
  intro g hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rcases hi.2.1 with ⟨s, hs, hsr⟩
    have hs_le : s ≤ (j : ℝ) / (2 : ℝ) ^ N := hs.2.trans (by
      rw [stepN_coe]; gcongr; exact_mod_cast hlt)
    exact not_le_of_gt (hj.1 s ⟨hs.1, hs_le⟩).1 hsr
  · rcases hj.2.1 with ⟨s, hs, hsr⟩
    have hs_le : s ≤ (i : ℝ) / (2 : ℝ) ^ N := hs.2.trans (by
      rw [stepN_coe]; gcongr; exact_mod_cast hgt)
    exact not_le_of_gt (hi.1 s ⟨hs.1, hs_le⟩).1 hsr

private def ChainD (U : Set (ℝ × ℝ)) (l M ε ρ_x ρ_w : ℝ) (N : ℕ) : ℕ → ℂ → Set Ω
  | 0, z => ⋃ k : ℕ, Ae ρ_w N z k ∩
      {f : Ω | shiftMap2 (stepN N k) f ∈ StepBase U l M ε ρ_x (z + X f (stepN N k : ℝ))}
  | m + 1, z => ⋃ k : ℕ, Ae ρ_w N z k ∩
      {f : Ω | shiftMap2 (stepN N k) f ∈
        (⋃ j : ℕ, Ain l N (z + X f (stepN N k : ℝ)) j ∩
          {g : Ω | shiftMap2 (stepN N j) g ∈
            ChainD U l M ε ρ_x ρ_w N m ((z + X f (stepN N k : ℝ)) + X g (stepN N j : ℝ))})}

private lemma measurableSet_chainD {U : Set (ℝ × ℝ)} {l M ε ρ_x ρ_w : ℝ}
    (hU_open : IsOpen U) (hU_sub : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ) (N : ℕ) :
    ∀ m : ℕ, MeasurableSet {zf : ℂ × Ω | zf.2 ∈ ChainD U l M ε ρ_x ρ_w N m zf.1} := by
  intro m
  induction m with
  | zero =>
    have heq : {zf : ℂ × Ω | zf.2 ∈ ChainD U l M ε ρ_x ρ_w N 0 zf.1} =
        ⋃ k : ℕ, {zf : ℂ × Ω | zf.2 ∈ Ae ρ_w N zf.1 k} ∩
          ((fun zf : ℂ × Ω => (zf.1 + X zf.2 (stepN N k : ℝ), shiftMap2 (stepN N k) zf.2)) ⁻¹'
            {wg : ℂ × Ω | wg.2 ∈ StepBase U l M ε ρ_x wg.1}) := by
      ext ⟨z, f⟩; simp [ChainD]
    rw [heq]
    refine MeasurableSet.iUnion fun k => (measurableSet_prod_Ae ρ_w N k).inter ?_
    exact (measurableSet_stepBase hU_open hU_sub).preimage
      ((measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).prodMk
        ((measurable_shiftMap2 (stepN N k)).comp measurable_snd))
  | succ m ih =>
    have hm_E : MeasurableSet {wg : ℂ × Ω | wg.2 ∈ ⋃ j : ℕ, Ain l N wg.1 j ∩
        {g : Ω | shiftMap2 (stepN N j) g ∈
          ChainD U l M ε ρ_x ρ_w N m (wg.1 + X g (stepN N j : ℝ))}} := by
      have heqE : {wg : ℂ × Ω | wg.2 ∈ ⋃ j : ℕ, Ain l N wg.1 j ∩
          {g : Ω | shiftMap2 (stepN N j) g ∈
            ChainD U l M ε ρ_x ρ_w N m (wg.1 + X g (stepN N j : ℝ))}} =
          ⋃ j : ℕ, {wg : ℂ × Ω | wg.2 ∈ Ain l N wg.1 j} ∩
            ((fun wg : ℂ × Ω => (wg.1 + X wg.2 (stepN N j : ℝ), shiftMap2 (stepN N j) wg.2)) ⁻¹'
              {zf : ℂ × Ω | zf.2 ∈ ChainD U l M ε ρ_x ρ_w N m zf.1}) := by
        ext ⟨w, g⟩; simp
      rw [heqE]
      refine MeasurableSet.iUnion fun j => (measurableSet_prod_Ain l N j).inter ?_
      exact ih.preimage ((measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).prodMk
        ((measurable_shiftMap2 (stepN N j)).comp measurable_snd))
    have heq : {zf : ℂ × Ω | zf.2 ∈ ChainD U l M ε ρ_x ρ_w N (m + 1) zf.1} =
        ⋃ k : ℕ, {zf : ℂ × Ω | zf.2 ∈ Ae ρ_w N zf.1 k} ∩
          ((fun zf : ℂ × Ω => (zf.1 + X zf.2 (stepN N k : ℝ), shiftMap2 (stepN N k) zf.2)) ⁻¹'
            {wg : ℂ × Ω | wg.2 ∈ ⋃ j : ℕ, Ain l N wg.1 j ∩
              {g : Ω | shiftMap2 (stepN N j) g ∈
                ChainD U l M ε ρ_x ρ_w N m (wg.1 + X g (stepN N j : ℝ))}}) := by
      ext ⟨z, f⟩; simp [ChainD]
    rw [heq]
    refine MeasurableSet.iUnion fun k => (measurableSet_prod_Ae ρ_w N k).inter ?_
    exact hm_E.preimage ((measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).prodMk
      ((measurable_shiftMap2 (stepN N k)).comp measurable_snd))

set_option maxHeartbeats 600000 in
private lemma prob_chainD_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l M B ε δ ρ_x ρ_w : ℝ} (hl : 10 ≤ l) (hB_nn : 0 ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hρx_lt : ρ_x < min (ε / 4) (1 / 16))
    (_hρw_pos : 0 < ρ_w)
    (hρw_lo : Real.exp (1 - δ) ≤ Real.exp 1 - ρ_w / 2)
    (hρw_hi : Real.exp 1 + ρ_w / 2 < Real.exp l)
    {W U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sub_W : U ⊆ W)
    (hU_sub_strip : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
    (hW_lifts : ∀ y : ℝ, ∃ q₁ q₂ : ℤ, ∀ q : ℤ,
      (1, y + 2 * Real.pi * (q : ℝ)) ∈ W → q = q₁ ∨ q = q₂)
    (hunif : ∀ y : ℝ, y ∈ Set.Icc (-M) M → ε / 2 ≤ Metric.infDist (1, y) Uᶜ →
      ∀ x : ℝ, |x - 1| < ρ_x → (x, y) ∈ U ∧ stripExitProb (P.prod P) U l (x, y) ≤ B + δ)
    (N : ℕ) :
    ∀ m : ℕ, ∀ z : ℂ, ‖z‖ < 3 / 2 →
      (P.prod P) (ChainD U l M ε ρ_x ρ_w N m z) ≤
        ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) := by
  let μ := P.prod P
  have hpre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  have hfac_nn : 0 ≤ 1 - (1 - δ) / l := by
    have : (1 - δ) / l ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  intro m
  induction m with
  | zero =>
    intro z _
    rw [pow_zero, one_mul]
    let H : ℕ → Set (Ω × Ω) := fun k =>
      {p : Ω × Ω | p.2 ∈ StepBase U l M ε ρ_x (z + X p.1 (stepN N k : ℝ))}
    have hHm : ∀ k, MeasurableSet (H k) := fun k => by
      have hf : Measurable (fun p : Ω × Ω => (z + X p.1 (stepN N k : ℝ), p.2)) :=
        (measurable_const.add ((measurable_X_eval (stepN N k : ℝ)).comp measurable_fst)).prodMk measurable_snd
      have h := (measurableSet_stepBase (M := M) (ε := ε) (ρ_x := ρ_x) hU_open hU_sub_strip).preimage hf
      have heq : (fun p : Ω × Ω => (z + X p.1 (stepN N k : ℝ), p.2)) ⁻¹'
          {wg : ℂ × Ω | wg.2 ∈ StepBase U l M ε ρ_x wg.1} = H k := by ext p; rfl
      rwa [heq] at h
    have hAm : ∀ k, MeasurableSet (Ae ρ_w N z k) := fun k => by
      have hf : Measurable (fun f : Ω => (z, f)) := measurable_const.prodMk measurable_id
      have h := (measurableSet_prod_Ae ρ_w N k).preimage hf
      have heq : (fun f : Ω => (z, f)) ⁻¹' {zf : ℂ × Ω | zf.2 ∈ Ae ρ_w N zf.1 k} = Ae ρ_w N z k := by
        ext f; rfl
      rwa [heq] at h
    have hrew : ChainD U l M ε ρ_x ρ_w N 0 z =
        ⋃ k : ℕ, Ae ρ_w N z k ∩ {f : Ω | (stopMap2 (stepN N k) f, shiftMap2 (stepN N k) f) ∈ H k} := by
      ext f
      simp only [ChainD, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, H,
        X_stopMap2_of_le (stepN N _) f le_rfl]
    rw [hrew, strongMarkov_nat_stop hpre (stepN N) (Ae ρ_w N z) hAm (stop_Ae ρ_w N z) (disj_Ae ρ_w N z) H hHm]
    have hterm : ∀ k : ℕ,
        (∫⁻ f in Ae ρ_w N z k, μ {g : Ω | (stopMap2 (stepN N k) f, g) ∈ H k} ∂μ) ≤
        ENNReal.ofReal (2 * (B + δ)) * μ (Ae ρ_w N z k) := fun k => by
      calc (∫⁻ f in Ae ρ_w N z k, μ {g : Ω | (stopMap2 (stepN N k) f, g) ∈ H k} ∂μ)
          ≤ ∫⁻ _ in Ae ρ_w N z k, ENNReal.ofReal (2 * (B + δ)) ∂μ := by
            refine setLIntegral_mono' (hAm k) fun f hfk => ?_
            have hset : {g : Ω | (stopMap2 (stepN N k) f, g) ∈ H k} =
                StepBase U l M ε ρ_x (z + X f (stepN N k : ℝ)) := by
              ext g; simp [H, X_stopMap2_of_le (stepN N k) f le_rfl]
            rw [hset]
            have hw_ne : z + X f (stepN N k : ℝ) ≠ 0 := by
              intro h0
              have h1 := hfk.2.2.2
              rw [h0, norm_zero] at h1
              linarith [Real.exp_pos (1 - δ)]
            exact prob_stepBase_le hB hB_nn hδ hε hρx_lt hU_sub_W hU_sub_strip hW_lifts hunif _ hw_ne
        _ = ENNReal.ofReal (2 * (B + δ)) * μ (Ae ρ_w N z k) := setLIntegral_const _ _
    calc (∑' k : ℕ, ∫⁻ f in Ae ρ_w N z k, μ {g : Ω | (stopMap2 (stepN N k) f, g) ∈ H k} ∂μ)
        ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (B + δ)) * μ (Ae ρ_w N z k) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 * (B + δ)) * ∑' k : ℕ, μ (Ae ρ_w N z k) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (2 * (B + δ)) * μ (⋃ k : ℕ, Ae ρ_w N z k) := by
          rw [measure_iUnion (disj_Ae ρ_w N z) hAm]
      _ ≤ ENNReal.ofReal (2 * (B + δ)) * 1 := mul_le_mul_of_nonneg_left prob_le_one zero_le
      _ = ENNReal.ofReal (2 * (B + δ)) := mul_one _
  | succ m ih =>
    intro z _
    let E_ev : ℂ → Set Ω := fun w => ⋃ j : ℕ, Ain l N w j ∩
      {g : Ω | shiftMap2 (stepN N j) g ∈ ChainD U l M ε ρ_x ρ_w N m (w + X g (stepN N j : ℝ))}
    have hm_E : MeasurableSet {wg : ℂ × Ω | wg.2 ∈ E_ev wg.1} := by
      have heqE : {wg : ℂ × Ω | wg.2 ∈ E_ev wg.1} =
          ⋃ j : ℕ, {wg : ℂ × Ω | wg.2 ∈ Ain l N wg.1 j} ∩
            ((fun wg : ℂ × Ω => (wg.1 + X wg.2 (stepN N j : ℝ), shiftMap2 (stepN N j) wg.2)) ⁻¹'
              {zf : ℂ × Ω | zf.2 ∈ ChainD U l M ε ρ_x ρ_w N m zf.1}) := by
        ext ⟨w, g⟩; simp [E_ev]
      rw [heqE]
      refine MeasurableSet.iUnion fun j => (measurableSet_prod_Ain l N j).inter ?_
      exact (measurableSet_chainD hU_open hU_sub_strip N m).preimage
        ((measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).prodMk
          ((measurable_shiftMap2 (stepN N j)).comp measurable_snd))
    -- First bound `μ (E_ev w)` for any `w` with `exp (1 - δ) ≤ ‖w‖ < exp l`
    have hE_ub : ∀ w : ℂ, Real.exp (1 - δ) ≤ ‖w‖ → ‖w‖ < Real.exp l →
        μ (E_ev w) ≤ ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) := by
      intro w hw1 hw2
      let H2 : ℕ → Set (Ω × Ω) := fun j =>
        {p : Ω × Ω | p.2 ∈ ChainD U l M ε ρ_x ρ_w N m (w + X p.1 (stepN N j : ℝ))}
      have hH2m : ∀ j, MeasurableSet (H2 j) := fun j => by
        have hf : Measurable (fun p : Ω × Ω => (w + X p.1 (stepN N j : ℝ), p.2)) :=
          (measurable_const.add ((measurable_X_eval (stepN N j : ℝ)).comp measurable_fst)).prodMk measurable_snd
        have h := (measurableSet_chainD (M := M) (ε := ε) (ρ_x := ρ_x) (ρ_w := ρ_w) hU_open hU_sub_strip N m).preimage hf
        have heq : (fun p : Ω × Ω => (w + X p.1 (stepN N j : ℝ), p.2)) ⁻¹'
            {zf : ℂ × Ω | zf.2 ∈ ChainD U l M ε ρ_x ρ_w N m zf.1} = H2 j := by ext p; rfl
        rwa [heq] at h
      have hAjm : ∀ j, MeasurableSet (Ain l N w j) := fun j => by
        have hf : Measurable (fun g : Ω => (w, g)) := measurable_const.prodMk measurable_id
        have h := (measurableSet_prod_Ain l N j).preimage hf
        have heq : (fun g : Ω => (w, g)) ⁻¹' {wg : ℂ × Ω | wg.2 ∈ Ain l N wg.1 j} = Ain l N w j := by
          ext g; rfl
        rwa [heq] at h
      have hrewE : E_ev w =
          ⋃ j : ℕ, Ain l N w j ∩ {g : Ω | (stopMap2 (stepN N j) g, shiftMap2 (stepN N j) g) ∈ H2 j} := by
        ext g
        simp only [E_ev, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, H2,
          X_stopMap2_of_le (stepN N _) g le_rfl]
      rw [hrewE, strongMarkov_nat_stop hpre (stepN N) (Ain l N w) hAjm (stop_Ain l N w) (disj_Ain l N w) H2 hH2m]
      have hterm2 : ∀ j : ℕ,
          (∫⁻ g in Ain l N w j, μ {h' : Ω | (stopMap2 (stepN N j) g, h') ∈ H2 j} ∂μ) ≤
          ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) * μ (Ain l N w j) := fun j => by
        calc (∫⁻ g in Ain l N w j, μ {h' : Ω | (stopMap2 (stepN N j) g, h') ∈ H2 j} ∂μ)
            ≤ ∫⁻ _ in Ain l N w j, ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) ∂μ := by
              refine setLIntegral_mono' (hAjm j) fun g hgj => ?_
              have hset : {h' : Ω | (stopMap2 (stepN N j) g, h') ∈ H2 j} =
                  ChainD U l M ε ρ_x ρ_w N m (w + X g (stepN N j : ℝ)) := by
                ext h'; simp [H2, X_stopMap2_of_le (stepN N j) g le_rfl]
              rw [hset]
              exact ih (w + X g (stepN N j : ℝ)) hgj.2.2.2
          _ = ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) * μ (Ain l N w j) := setLIntegral_const _ _
      have hw_gt1 : 1 < ‖w‖ := (Real.one_lt_exp_iff.mpr (by linarith)).trans_le hw1
      have hU_in_inner : ∀ᵐ g ∂μ, g ∈ (⋃ j : ℕ, Ain l N w j) → g ∈ AnnulusHitInner 1 (Real.exp l) w := by
        filter_upwards [ae_X_zero hpre] with g hX0 hgU
        rcases Set.mem_iUnion.mp hgU with ⟨j, hgj⟩
        rcases hgj.2.1 with ⟨t₁, ht₁, ht₁_le⟩
        have hcont : Continuous (fun s => ‖w + X g s‖) :=
          continuous_norm.comp (continuous_const.add (continuous_X g))
        set S : Set ℝ := {s : ℝ | 0 ≤ s ∧ ‖w + X g s‖ ≤ 1}
        set T : ℝ := sInf S
        have hS_ne : S.Nonempty := ⟨t₁, ht₁.1, ht₁_le⟩
        have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
        have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_Iic.preimage hcont)
        have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have hT_le : T ≤ (stepN N j : ℝ) := (csInf_le hS_bdd ⟨ht₁.1, ht₁_le⟩).trans ht₁.2
        have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 => by
          have h1 := hT_mem.2; rw [← h0, hX0, add_zero] at h1; linarith
        have hgt1 : ∀ s ∈ Set.Ico (0 : ℝ) T, 1 < ‖w + X g s‖ := fun s ⟨hs0, hsT⟩ => by
          by_contra hle; push Not at hle
          exact not_le_of_gt hsT (csInf_le hS_bdd ⟨hs0, hle⟩)
        have hT_eq : ‖w + X g T‖ = 1 := by
          apply le_antisymm hT_mem.2
          by_contra hlt; push Not at hlt
          have hopen : IsOpen ((fun s => ‖w + X g s‖) ⁻¹' Set.Iio 1) := isOpen_Iio.preimage hcont
          obtain ⟨δ', hδ', hb⟩ := Metric.isOpen_iff.mp hopen T hlt
          set s' := max 0 (T - δ' / 2)
          have hs'1 : s' < T := max_lt hT_pos (by linarith)
          have hs'2 : s' ∈ Metric.ball T δ' := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [le_max_right (0 : ℝ) (T - δ' / 2)], by linarith⟩
          exact not_lt_of_ge (hgt1 s' ⟨le_max_left _ _, hs'1⟩).le (hb hs'2)
        exact ⟨T, hT_pos, fun s hs => ⟨hgt1 s hs, hgj.2.2.1 s ⟨hs.1, hs.2.le.trans hT_le⟩⟩, hT_eq⟩
      have hinner_prob : μ (AnnulusHitInner 1 (Real.exp l) w) ≤ ENNReal.ofReal (1 - (1 - δ) / l) := by
        have hout := annulusExitProb_one_exp hB (by linarith : 0 < l) hw_gt1 hw2
        have hdisj : Disjoint (AnnulusHitOuter 1 (Real.exp l) w) (AnnulusHitInner 1 (Real.exp l) w) := by
          rw [Set.disjoint_left]
          rintro f ⟨T₁, hT₁0, hT₁s, hT₁h⟩ ⟨T₂, hT₂0, hT₂s, hT₂h⟩
          rcases lt_trichotomy T₁ T₂ with hlt | rfl | hgt
          · linarith [(hT₂s T₁ ⟨hT₁0.le, hlt⟩).2]
          · linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < l)]
          · linarith [(hT₁s T₂ ⟨hT₂0.le, hgt⟩).1]
        have hm_in : MeasurableSet (AnnulusHitInner 1 (Real.exp l) w) := by
          have h := (measurableSet_annulusHitInner (Real.one_lt_exp_iff.mpr (by linarith : 0 < l))).preimage
            (measurable_const.prodMk measurable_id : Measurable (fun g : Ω => (w, g)))
          have heq : (fun g : Ω => (w, g)) ⁻¹' {pf : ℂ × Ω | pf.2 ∈ AnnulusHitInner 1 (Real.exp l) pf.1} =
              AnnulusHitInner 1 (Real.exp l) w := by ext g; rfl
          rwa [heq] at h
        have hsum_le1 : μ.real (AnnulusHitOuter 1 (Real.exp l) w) + μ.real (AnnulusHitInner 1 (Real.exp l) w) ≤ 1 := by
          rw [← measureReal_union hdisj hm_in]; exact probReal_le_one
        have hlog_ge : 1 - δ ≤ Real.log ‖w‖ := by
          have := Real.log_le_log (Real.exp_pos (1 - δ)) hw1
          rwa [Real.log_exp] at this
        have hreal_ub : μ.real (AnnulusHitInner 1 (Real.exp l) w) ≤ 1 - (1 - δ) / l := by
          have hdiv : (1 - δ) / l ≤ Real.log ‖w‖ / l := div_le_div_of_nonneg_right hlog_ge (by linarith)
          linarith
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hreal_ub
      calc (∑' j : ℕ, ∫⁻ g in Ain l N w j, μ {h' : Ω | (stopMap2 (stepN N j) g, h') ∈ H2 j} ∂μ)
          ≤ ∑' j : ℕ, ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) * μ (Ain l N w j) :=
            tsum_le_tsum hterm2
        _ = ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) * ∑' j : ℕ, μ (Ain l N w j) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) * μ (⋃ j : ℕ, Ain l N w j) := by
            rw [measure_iUnion (disj_Ain l N w) hAjm]
        _ ≤ ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) * μ (AnnulusHitInner 1 (Real.exp l) w) :=
            mul_le_mul_of_nonneg_left (measure_mono_ae hU_in_inner) zero_le
        _ ≤ ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) * ENNReal.ofReal (1 - (1 - δ) / l) :=
            mul_le_mul_of_nonneg_left hinner_prob zero_le
        _ = ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hfac_nn m) (by linarith))]
            congr 1; ring
    -- Apply `strongMarkov_nat_stop` at `Ae ρ_w N z k`
    let H1 : ℕ → Set (Ω × Ω) := fun k =>
      {p : Ω × Ω | p.2 ∈ E_ev (z + X p.1 (stepN N k : ℝ))}
    have hH1m : ∀ k, MeasurableSet (H1 k) := fun k => by
      have hf : Measurable (fun p : Ω × Ω => (z + X p.1 (stepN N k : ℝ), p.2)) :=
        (measurable_const.add ((measurable_X_eval (stepN N k : ℝ)).comp measurable_fst)).prodMk measurable_snd
      have h := hm_E.preimage hf
      have heq : (fun p : Ω × Ω => (z + X p.1 (stepN N k : ℝ), p.2)) ⁻¹'
          {wg : ℂ × Ω | wg.2 ∈ E_ev wg.1} = H1 k := by ext p; rfl
      rwa [heq] at h
    have hAm : ∀ k, MeasurableSet (Ae ρ_w N z k) := fun k => by
      have hf : Measurable (fun f : Ω => (z, f)) := measurable_const.prodMk measurable_id
      have h := (measurableSet_prod_Ae ρ_w N k).preimage hf
      have heq : (fun f : Ω => (z, f)) ⁻¹' {zf : ℂ × Ω | zf.2 ∈ Ae ρ_w N zf.1 k} = Ae ρ_w N z k := by
        ext f; rfl
      rwa [heq] at h
    have hrew1 : ChainD U l M ε ρ_x ρ_w N (m + 1) z =
        ⋃ k : ℕ, Ae ρ_w N z k ∩ {f : Ω | (stopMap2 (stepN N k) f, shiftMap2 (stepN N k) f) ∈ H1 k} := by
      ext f
      simp only [ChainD, E_ev, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, H1,
        X_stopMap2_of_le (stepN N _) f le_rfl]
    rw [hrew1, strongMarkov_nat_stop hpre (stepN N) (Ae ρ_w N z) hAm (stop_Ae ρ_w N z) (disj_Ae ρ_w N z) H1 hH1m]
    have hterm1 : ∀ k : ℕ,
        (∫⁻ f in Ae ρ_w N z k, μ {g : Ω | (stopMap2 (stepN N k) f, g) ∈ H1 k} ∂μ) ≤
        ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) * μ (Ae ρ_w N z k) := fun k => by
      calc (∫⁻ f in Ae ρ_w N z k, μ {g : Ω | (stopMap2 (stepN N k) f, g) ∈ H1 k} ∂μ)
          ≤ ∫⁻ _ in Ae ρ_w N z k, ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) ∂μ := by
            refine setLIntegral_mono' (hAm k) fun f hfk => ?_
            have hset : {g : Ω | (stopMap2 (stepN N k) f, g) ∈ H1 k} =
                E_ev (z + X f (stepN N k : ℝ)) := by
              ext g; simp [H1, X_stopMap2_of_le (stepN N k) f le_rfl]
            rw [hset]
            exact hE_ub _ (hρw_lo.trans hfk.2.2.2) ((hfk.2.2.1 _ ⟨(stepN_pos N k).le, le_rfl⟩).trans_lt hρw_hi)
        _ = ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) * μ (Ae ρ_w N z k) := setLIntegral_const _ _
    calc (∑' k : ℕ, ∫⁻ f in Ae ρ_w N z k, μ {g : Ω | (stopMap2 (stepN N k) f, g) ∈ H1 k} ∂μ)
        ≤ ∑' k : ℕ, ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) * μ (Ae ρ_w N z k) :=
          tsum_le_tsum hterm1
      _ = ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) * ∑' k : ℕ, μ (Ae ρ_w N z k) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) * μ (⋃ k : ℕ, Ae ρ_w N z k) := by
          rw [measure_iUnion (disj_Ae ρ_w N z) hAm]
      _ ≤ ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) * 1 :=
          mul_le_mul_of_nonneg_left prob_le_one zero_le
      _ = ENNReal.ofReal ((1 - (1 - δ) / l) ^ (m + 1) * (2 * (B + δ))) := mul_one _

/-! ### Pathwise containment of `SingleCrossInStrip` into the dyadic chain -/

/-- Main's exact single-BM strip-crossing event. -/
def SingleCrossInStrip (a : ℂ) (l : ℝ) (W : Set (ℝ × ℝ)) : Set Ω :=
  {f : Ω | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ ‖a + X f t₁‖ = 1 ∧ ‖a + X f t₂‖ = Real.exp l ∧
    (∀ t ∈ Set.Ico (0 : ℝ) t₂, ‖a + X f t‖ < Real.exp l) ∧
    (∀ t ∈ Set.Ioo t₁ t₂, 1 < ‖a + X f t‖ ∧ ‖a + X f t‖ < Real.exp l) ∧
    ∃ Z : ℝ → ℝ × ℝ, ContinuousOn Z (Set.Icc t₁ t₂) ∧
      (∀ t ∈ Set.Icc t₁ t₂, E (Z t) = a + X f t) ∧
      Set.MapsTo Z (Set.Ioo t₁ t₂) W}

private lemma mem_chainD_of_crossing_times {l M ε ρ_x ρ_w : ℝ}
    (hl : 10 ≤ l) (hM : 1 ≤ M) (hε : 0 < ε) (hρx : 0 < ρ_x) (hρw : 0 < ρ_w)
    (hρx_lt : ρ_x < min (ε / 4) (1 / 16))
    {W U : Set (ℝ × ℝ)} (hU_sub_W : U ⊆ W) (hW_sub : W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M)
    (_hU_sub_strip : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
    {a : ℂ} {f : Ω} (hX0 : X f 0 = 0)
    {m : ℕ} {α β : ℕ → ℝ} {t_end : ℝ} {Z : ℝ → ℝ × ℝ}
    (hα0 : α 0 = 0)
    (hα_lt_β : ∀ i ≤ m, α i < β i)
    (hβ_lt_α : ∀ i < m, β i < α (i + 1))
    (hβm_lt : β m < t_end)
    (hα_norm : ∀ i ≤ m, ‖a + X f (α i)‖ ≤ 1)
    (hβ_norm : ∀ i ≤ m, ‖a + X f (β i)‖ = Real.exp 1)
    (hseg_e : ∀ i ≤ m, ∀ t ∈ Set.Ico (α i) (β i), ‖a + X f t‖ < Real.exp 1)
    (hseg_in : ∀ i < m, ∀ t ∈ Set.Ico (β i) (α (i + 1)), 1 < ‖a + X f t‖ ∧ ‖a + X f t‖ < Real.exp l)
    (hZ_cont : ContinuousOn Z (Set.Icc (β m) t_end))
    (hZ_E : ∀ t ∈ Set.Icc (β m) t_end, E (Z t) = a + X f t)
    (hZ_U : ∀ t ∈ Set.Ico (β m) t_end, Z t ∈ U)
    (hZ_inf : ε ≤ Metric.infDist (Z (β m)) Uᶜ)
    (hZ_end : (Z t_end).1 = l - 1 / 2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, f ∈ ChainD U l M ε ρ_x ρ_w N m a := by
  have hcont_norm : Continuous (fun t => ‖a + X f t‖) :=
    continuous_norm.comp (continuous_const.add (continuous_X f))
  -- For each `i ≤ m`, pick `δβ i > 0` around `β i`; for `i < m`, pick `δα i > 0` around `α (i+1)`
  have hex_δβ : ∀ i ≤ m, ∃ d : ℝ, 0 < d ∧
      ∀ t ∈ Set.Icc (β i) (β i + d),
        Real.exp 1 - ρ_w / 2 ≤ ‖a + X f t‖ ∧ ‖a + X f t‖ ≤ Real.exp 1 + ρ_w / 2 ∧
        (1 < ‖a + X f t‖ ∧ ‖a + X f t‖ < Real.exp l) := fun i hi => by
    have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h2 : Real.exp 1 < Real.exp l := Real.exp_lt_exp.mpr (by linarith)
    set η : ℝ := min (ρ_w / 2) (min (Real.exp 1 - 1) (Real.exp l - Real.exp 1))
    have hη : 0 < η := lt_min (by positivity) (lt_min (by linarith) (by linarith))
    have hopen : IsOpen ((fun t => dist ‖a + X f t‖ (Real.exp 1)) ⁻¹' Set.Iio η) :=
      isOpen_Iio.preimage (hcont_norm.dist continuous_const)
    obtain ⟨d, hd, hbd⟩ := Metric.isOpen_iff.mp hopen (β i) (by simp [hβ_norm i hi, hη])
    refine ⟨d / 2, by positivity, fun t ht => ?_⟩
    have hdt : dist t (β i) < d := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    have hval : |‖a + X f t‖ - Real.exp 1| < η := by simpa [Real.dist_eq] using hbd hdt
    have hη1 : η ≤ ρ_w / 2 := min_le_left _ _
    have hη2 : η ≤ Real.exp 1 - 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hη3 : η ≤ Real.exp l - Real.exp 1 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp hval).1], by linarith [(abs_lt.mp hval).2],
      by linarith [(abs_lt.mp hval).1], by linarith [(abs_lt.mp hval).2]⟩
  have hex_δα : ∀ i < m, ∃ d : ℝ, 0 < d ∧
      ∀ t ∈ Set.Icc (α (i + 1)) (α (i + 1) + d), ‖a + X f t‖ < 3 / 2 := fun i hi => by
    have hopen : IsOpen ((fun t => ‖a + X f t‖) ⁻¹' Set.Iio (3 / 2)) := isOpen_Iio.preimage hcont_norm
    obtain ⟨d, hd, hbd⟩ := Metric.isOpen_iff.mp hopen (α (i + 1)) (by
      simp only [Set.mem_preimage, Set.mem_Iio]; linarith [hα_norm (i + 1) hi])
    refine ⟨d / 2, by positivity, fun t ht => hbd ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
  -- Continuity of `Z` at `β m`
  have hex_δZ : ∃ dZ : ℝ, 0 < dZ ∧ dZ < t_end - β m ∧
      ∀ t ∈ Set.Icc (β m) (β m + dZ), dist (Z t) (Z (β m)) < min ρ_x (ε / 4) := by
    have hnhds : Z ⁻¹' Metric.ball (Z (β m)) (min ρ_x (ε / 4)) ∈ 𝓝[Set.Icc (β m) t_end] (β m) :=
      hZ_cont (β m) ⟨le_rfl, hβm_lt.le⟩
        (Metric.ball_mem_nhds (Z (β m)) (lt_min hρx (by positivity)))
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨d, hd, hbd⟩ := hnhds
    refine ⟨min (d / 2) ((t_end - β m) / 2), lt_min (by positivity) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), fun t ht => ?_⟩
    have ht_ball : t ∈ Metric.ball (β m) d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_left (d / 2) ((t_end - β m) / 2)]
    have ht_Icc : t ∈ Set.Icc (β m) t_end := ⟨ht.1, by linarith [ht.2, min_le_right (d / 2) ((t_end - β m) / 2)]⟩
    exact Metric.mem_ball.mp (hbd ⟨ht_ball, ht_Icc⟩)
  obtain ⟨dZ, hdZ_pos, hdZ_lt, hdZ_prop⟩ := hex_δZ
  -- Collect a single positive `δ₀` smaller than every gap and modulus
  have hex_δ₀ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < dZ ∧
      (∀ i ≤ m, δ₀ < β i - α i) ∧
      (∀ i < m, δ₀ < α (i + 1) - β i) ∧
      (∀ i ≤ m, ∀ t ∈ Set.Icc (β i) (β i + δ₀),
        Real.exp 1 - ρ_w / 2 ≤ ‖a + X f t‖ ∧ ‖a + X f t‖ ≤ Real.exp 1 + ρ_w / 2 ∧
        1 < ‖a + X f t‖ ∧ ‖a + X f t‖ < Real.exp l) ∧
      (∀ i < m, ∀ t ∈ Set.Icc (α (i + 1)) (α (i + 1) + δ₀), ‖a + X f t‖ < 3 / 2) := by
    choose dβ hdβ_pos hdβ_prop using hex_δβ
    choose dα hdα_pos hdα_prop using hex_δα
    let S_vals : Finset ℝ :=
      {dZ / 2} ∪
      ((Finset.range (m + 1)).image fun i => if h : i ≤ m then min ((β i - α i) / 2) (dβ i h) else 1) ∪
      ((Finset.range m).image fun i => if h : i < m then min ((α (i + 1) - β i) / 2) (dα i h) else 1)
    have hS_ne : S_vals.Nonempty := ⟨dZ / 2, by simp [S_vals]⟩
    set δ₀ : ℝ := S_vals.min' hS_ne
    have hδ₀_pos : 0 < δ₀ := by
      rw [Finset.lt_min'_iff]
      intro x hx
      simp only [S_vals, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
      · positivity
      · have hi' : i ≤ m := Nat.lt_succ_iff.mp hi
        simp only [hi', ↓reduceDIte]; exact lt_min (by linarith [hα_lt_β i hi']) (hdβ_pos i hi')
      · simp only [hi, ↓reduceDIte]; exact lt_min (by linarith [hβ_lt_α i hi]) (hdα_pos i hi)
    have hδ₀_le : ∀ x ∈ S_vals, δ₀ ≤ x := fun x hx => Finset.min'_le _ _ hx
    refine ⟨δ₀, hδ₀_pos, (hδ₀_le (dZ / 2) (by simp [S_vals])).trans_lt (by linarith), ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hmem : min ((β i - α i) / 2) (dβ i hi) ∈ S_vals := by
        simp only [S_vals, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inl (Or.inr ⟨i, Nat.lt_succ_of_le hi, by simp [hi]⟩)
      exact ((hδ₀_le _ hmem).trans (min_le_left _ _)).trans_lt (by linarith [hα_lt_β i hi])
    · intro i hi
      have hmem : min ((α (i + 1) - β i) / 2) (dα i hi) ∈ S_vals := by
        simp only [S_vals, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inr ⟨i, hi, by simp [hi]⟩
      exact ((hδ₀_le _ hmem).trans (min_le_left _ _)).trans_lt (by linarith [hβ_lt_α i hi])
    · intro i hi t ht
      have hmem : min ((β i - α i) / 2) (dβ i hi) ∈ S_vals := by
        simp only [S_vals, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inl (Or.inr ⟨i, Nat.lt_succ_of_le hi, by simp [hi]⟩)
      have hle : δ₀ ≤ dβ i hi := (hδ₀_le _ hmem).trans (min_le_right _ _)
      exact hdβ_prop i hi t ⟨ht.1, by linarith [ht.2]⟩
    · intro i hi t ht
      have hmem : min ((α (i + 1) - β i) / 2) (dα i hi) ∈ S_vals := by
        simp only [S_vals, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inr ⟨i, hi, by simp [hi]⟩
      have hle : δ₀ ≤ dα i hi := (hδ₀_le _ hmem).trans (min_le_right _ _)
      exact hdα_prop i hi t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_dZ, hδ₀_gap1, hδ₀_gap2, hδ₀_β, hδ₀_α⟩ := hex_δ₀
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ₀)
  refine ⟨N₀, fun N hN => ?_⟩
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hinv_lt : 1 / (2 : ℝ) ^ N < δ₀ := by
    have h1 : 1 / δ₀ < (2 : ℝ) ^ N := by
      have hlt : (N₀ : ℝ) < (2 : ℝ) ^ N := by
        have : N₀ < 2 ^ N := lt_of_le_of_lt hN Nat.lt_two_pow_self
        exact_mod_cast this
      linarith
    rw [div_lt_iff₀ h2N_pos]; rwa [div_lt_iff₀ hδ₀_pos, mul_comm] at h1
  -- Exact dyadic grid checkpoints `tA i = ⌈2^N α i⌉₊ / 2^N` (with `tA 0 = 0`) and `tB i = ⌈2^N β i⌉₊ / 2^N`
  let nA : ℕ → ℕ := fun i => ⌈(2 : ℝ) ^ N * α i⌉₊
  let nB : ℕ → ℕ := fun i => ⌈(2 : ℝ) ^ N * β i⌉₊
  let tA : ℕ → ℝ≥0 := fun i => ((nA i : ℝ≥0) / (2 : ℝ≥0) ^ N)
  let tB : ℕ → ℝ≥0 := fun i => ((nB i : ℝ≥0) / (2 : ℝ≥0) ^ N)
  have htA0 : tA 0 = 0 := by simp [tA, nA, hα0]
  have htA_coe : ∀ i, (tA i : ℝ) = (nA i : ℝ) / (2 : ℝ) ^ N := fun i => by simp [tA]
  have htB_coe : ∀ i, (tB i : ℝ) = (nB i : ℝ) / (2 : ℝ) ^ N := fun i => by simp [tB]
  have hnA_bounds : ∀ i ≤ m, α i ≤ (tA i : ℝ) ∧ (tA i : ℝ) < α i + 1 / (2 : ℝ) ^ N := fun i hi => by
    have hα_nn : 0 ≤ α i := by
      induction i with
      | zero => rw [hα0]
      | succ j ih =>
        have hj : j < m := hi
        linarith [ih hj.le, hα_lt_β j hj.le, hβ_lt_α j hj]
    constructor
    · rw [htA_coe, le_div_iff₀ h2N_pos, mul_comm]; exact Nat.le_ceil _
    · rw [htA_coe, div_lt_iff₀ h2N_pos]
      have hlt : (nA i : ℝ) < (2 : ℝ) ^ N * α i + 1 := Nat.ceil_lt_add_one (mul_nonneg h2N_pos.le hα_nn)
      have : (α i + 1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ N = (2 : ℝ) ^ N * α i + 1 := by field_simp [h2N_pos.ne']
      linarith
  have hnB_bounds : ∀ i ≤ m, β i ≤ (tB i : ℝ) ∧ (tB i : ℝ) < β i + 1 / (2 : ℝ) ^ N ∧ nA i < nB i := fun i hi => by
    have hβ_pos : 0 < β i := by
      have hα_nn : 0 ≤ α i := by
        induction i with
        | zero => rw [hα0]
        | succ j ih => linarith [ih (Nat.lt_of_succ_le hi).le, hα_lt_β j (Nat.lt_of_succ_le hi).le, hβ_lt_α j hi]
      linarith [hα_lt_β i hi]
    have h1 : β i ≤ (tB i : ℝ) := by rw [htB_coe, le_div_iff₀ h2N_pos, mul_comm]; exact Nat.le_ceil _
    have h2 : (tB i : ℝ) < β i + 1 / (2 : ℝ) ^ N := by
      rw [htB_coe, div_lt_iff₀ h2N_pos]
      have hlt : (nB i : ℝ) < (2 : ℝ) ^ N * β i + 1 := Nat.ceil_lt_add_one (mul_nonneg h2N_pos.le hβ_pos.le)
      have : (β i + 1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ N = (2 : ℝ) ^ N * β i + 1 := by field_simp [h2N_pos.ne']
      linarith
    have h3 : nA i < nB i := by
      have hlt_real : (tA i : ℝ) < (tB i : ℝ) := by linarith [(hnA_bounds i hi).2, hδ₀_gap1 i hi]
      rw [htA_coe, htB_coe, div_lt_div_iff_of_pos_right h2N_pos] at hlt_real
      exact_mod_cast hlt_real
    exact ⟨h1, h2, h3⟩
  have hshift_Ae : ∀ i ≤ m,
      shiftMap2 (tA i) f ∈ Ae ρ_w N (a + X f (tA i : ℝ)) (nB i - nA i - 1) ∧
      tA i + stepN N (nB i - nA i - 1) = tB i := by
    intro i hi
    obtain ⟨hB1, hB2, hltAB⟩ := hnB_bounds i hi
    set k : ℕ := nB i - nA i - 1
    have hk1 : nA i + (k + 1) = nB i := by omega
    have hsum : tA i + stepN N k = tB i := by
      apply NNReal.eq
      rw [NNReal.coe_add, htA_coe, stepN_coe, htB_coe, ← add_div]
      congr 1; exact_mod_cast hk1
    have hsum_r : (tA i : ℝ) + (stepN N k : ℝ) = (tB i : ℝ) := by rw [← NNReal.coe_add, hsum]
    have hprev_lt : (tA i : ℝ) + (k : ℝ) / (2 : ℝ) ^ N < β i := by
      have hprev_n : nA i + k = nB i - 1 := by omega
      have hB_pos : 1 ≤ nB i := by omega
      have hlt_ceil : ((nB i - 1 : ℕ) : ℝ) < (2 : ℝ) ^ N * β i :=
        Nat.lt_ceil.mp (by omega : nB i - 1 < nB i)
      rw [htA_coe, ← add_div, show (nA i : ℝ) + (k : ℝ) = ((nB i - 1 : ℕ) : ℝ) by exact_mod_cast hprev_n,
        div_lt_iff₀ h2N_pos]
      linarith
    have hXsh : ∀ s : ℝ, 0 ≤ s → (a + X f (tA i : ℝ)) + X (shiftMap2 (tA i) f) s = a + X f ((tA i : ℝ) + s) :=
      fun s hs => by rw [X_shiftMap2 (tA i) f hs]; ring
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hsum⟩
    · intro s hs
      rw [hXsh s hs.1]
      exact hseg_e i hi ((tA i : ℝ) + s) ⟨by linarith [(hnA_bounds i hi).1, hs.1], by linarith [hs.2]⟩
    · refine ⟨β i - (tA i : ℝ), ⟨by linarith [(hnA_bounds i hi).2, hδ₀_gap1 i hi], by linarith⟩, ?_⟩
      rw [hXsh _ (by linarith [(hnA_bounds i hi).2, hδ₀_gap1 i hi]), add_sub_cancel, hβ_norm i hi]
    · intro s hs
      rw [hXsh s hs.1]
      by_cases hslt : (tA i : ℝ) + s < β i
      · exact (hseg_e i hi ((tA i : ℝ) + s) ⟨by linarith [(hnA_bounds i hi).1, hs.1], hslt⟩).le.trans (by linarith)
      · push Not at hslt
        exact (hδ₀_β i hi ((tA i : ℝ) + s) ⟨hslt, by linarith [hs.2, hB2]⟩).2.1
    · rw [hXsh _ (stepN_pos N k).le, hsum_r]
      exact (hδ₀_β i hi (tB i : ℝ) ⟨hB1, by linarith [hB2]⟩).1
  -- Backward induction: `∀ d ≤ m, shiftMap2 (tA (m - d)) f ∈ ChainD ... N d (a + X f (tA (m - d)))`
  suffices hback : ∀ d ≤ m,
      shiftMap2 (tA (m - d)) f ∈ ChainD U l M ε ρ_x ρ_w N d (a + X f (tA (m - d) : ℝ)) by
    have h0 := hback m le_rfl
    rw [Nat.sub_self, htA0, NNReal.coe_zero, hX0, add_zero] at h0
    have hsh0 : shiftMap2 0 f = f := by
      apply Prod.ext <;> ext t <;> simp [shiftMap2, shiftMap,
        show f.1 0 = 0 by simpa [X] using congrArg Complex.re hX0,
        show f.2 0 = 0 by simpa [X] using congrArg Complex.im hX0]
    rwa [hsh0] at h0
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    obtain ⟨hAe, hsum⟩ := hshift_Ae m le_rfl
    set k : ℕ := nB m - nA m - 1
    refine Set.mem_iUnion.mpr ⟨k, hAe, ?_⟩
    have hsh_comb : shiftMap2 (stepN N k) (shiftMap2 (tA m) f) = shiftMap2 (tB m) f := by
      rw [← hsum]; apply Prod.ext <;> ext t <;> simp [shiftMap2, shiftMap, add_assoc]
    have hpt_eq : (a + X f (tA m : ℝ)) + X (shiftMap2 (tA m) f) (stepN N k : ℝ) = a + X f (tB m : ℝ) := by
      rw [X_shiftMap2 (tA m) f (stepN_pos N k).le, ← NNReal.coe_add, hsum]; ring
    simp only [Set.mem_ofPred_eq]
    rw [hsh_comb, hpt_eq]
    obtain ⟨hBm1, hBm2, _⟩ := hnB_bounds m le_rfl
    have htBm_Icc : (tB m : ℝ) ∈ Set.Icc (β m) (β m + dZ) := ⟨hBm1, by linarith⟩
    have htBm_lt : (tB m : ℝ) < t_end := by linarith
    have hZ_close : dist (Z (tB m : ℝ)) (Z (β m)) < min ρ_x (ε / 4) := hdZ_prop (tB m : ℝ) htBm_Icc
    set p' : ℝ × ℝ := Z (tB m : ℝ)
    set w : ℂ := a + X f (tB m : ℝ)
    have hEp' : E p' = w := hZ_E (tB m : ℝ) ⟨hBm1, htBm_lt.le⟩
    have hp'U : p' ∈ U := hZ_U (tB m : ℝ) ⟨hBm1, htBm_lt⟩
    have hp'W : p' ∈ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M := hW_sub (hU_sub_W hp'U)
    have hZβ1 : (Z (β m)).1 = 1 := by
      have h1 : Real.exp (Z (β m)).1 = Real.exp 1 := by
        rw [← norm_E]; change ‖E (Z (β m))‖ = Real.exp 1
        rw [hZ_E (β m) ⟨le_rfl, hβm_lt.le⟩, hβ_norm m le_rfl]
      exact Real.exp_injective h1
    have hp'1_eq : p'.1 = Real.log ‖w‖ := by
      rw [← hEp', norm_E, Real.log_exp]
    have hw_ne : w ≠ 0 := by rw [← hEp']; exact E_ne_zero p'
    -- Write `p'.2 = Complex.arg w + 2π q`
    have hex_q : ∃ q : ℤ, p'.2 = Complex.arg w + 2 * Real.pi * (q : ℝ) := by
      have hE_arg : E (Real.log ‖w‖, Complex.arg w) = w := by
        unfold E AvoidanceHarmonicMVP.E
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hw_ne)]
        exact Complex.norm_mul_exp_arg_mul_I w
      have heq := (E_eq_iff p' (Real.log ‖w‖, Complex.arg w)).mp (hEp'.trans hE_arg.symm)
      rcases heq.2 with ⟨q, hq⟩
      exact ⟨q, by linarith⟩
    obtain ⟨q, hq_eq⟩ := hex_q
    have hq_mem : q ∈ Qgrid M := mem_Qgrid_of_Icc ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩
      (hq_eq ▸ ⟨hp'W.2.1.le, hp'W.2.2.le⟩)
    obtain ⟨y_c, hyc_mem, hyc_dist⟩ := exists_Ygrid_near hM ⟨hp'W.2.1.le, hp'W.2.2.le⟩
    refine ⟨q, hq_mem, ?_, ?_, ?_, y_c, hyc_mem, ?_, ?_⟩
    · rw [← hp'1_eq, ← hZβ1]
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hZ_close
      exact ((le_max_left _ _).trans_lt hZ_close).trans_le (min_le_left _ _)
    · rw [← hq_eq]; exact ⟨hp'W.2.1.le, hp'W.2.2.le⟩
    · rw [← hq_eq]
      have hdist1 : dist (1, p'.2) (Z (β m)) < ε / 4 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hZβ1, sub_self, abs_zero]
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hZ_close
        exact max_lt (by positivity) (((le_max_right _ _).trans_lt hZ_close).trans_le (min_le_right _ _))
      have hlip := Metric.infDist_le_infDist_add_dist (x := Z (β m)) (y := (1, p'.2)) (s := Uᶜ)
      rw [dist_comm] at hlip; linarith
    · rw [← hq_eq]; exact hyc_dist
    · -- `shiftMap2 (tB m) f ∈ StripHitEventFrom U l (1, y_c) (Real.exp 1 / 2) w`
      have hdp : dist p' (1, y_c) ≤ 1 / 16 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_le ?_ hyc_dist
        have h1 : |p'.1 - 1| < ρ_x := by
          rw [← hZβ1]
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hZ_close
          exact ((le_max_left _ _).trans_lt hZ_close).trans_le (min_le_left _ _)
        exact (h1.trans hρx_lt).le.trans (min_le_right _ _)
      have hdist_w : dist (w + X (shiftMap2 (tB m) f) 0) (E (1, y_c)) < Real.exp 1 / 2 := by
        rw [X_shiftMap2 (tB m) f le_rfl, add_zero, sub_self, add_zero, ← hEp', dist_eq_norm]
        have h1 := norm_E_sub_le (p₀ := (1, y_c)) (p := p') (hdp.trans (by norm_num))
        change ‖E p' - E (1, y_c)‖ ≤ 3 * Real.exp 1 * dist p' (1, y_c) at h1
        nlinarith [Real.exp_pos 1]
      have hinv_eq : invE (1, y_c) (w + X (shiftMap2 (tB m) f) 0) = p' := by
        rw [X_shiftMap2 (tB m) f le_rfl, add_zero, sub_self, add_zero, ← hEp']
        exact invE_E (by linarith [Real.two_le_pi])
      refine ⟨hdist_w, t_end - (tB m : ℝ), sub_pos.mpr htBm_lt, fun u => Z ((tB m : ℝ) + u),
        hZ_cont.comp (continuous_const.add continuous_id).continuousOn (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩),
        by dsimp only; rw [add_zero, hinv_eq], fun u hu => ?_, fun u hu => hZ_U _ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        by dsimp only; rw [add_sub_cancel]; exact hZ_end⟩
      rw [X_shiftMap2 (tB m) f hu.1, show w + (X f ((tB m : ℝ) + u) - X f (tB m : ℝ)) = a + X f ((tB m : ℝ) + u) by dsimp [w]; ring]
      exact hZ_E _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  | succ d ihd =>
    intro hd1
    set i : ℕ := m - (d + 1)
    have him : i < m := by omega
    have hi1 : i + 1 = m - d := by omega
    have hih := ihd (Nat.le_of_succ_le hd1)
    rw [← hi1] at hih
    obtain ⟨hAe, hsum1⟩ := hshift_Ae i him.le
    set k : ℕ := nB i - nA i - 1
    refine Set.mem_iUnion.mpr ⟨k, hAe, ?_⟩
    have hsh1 : shiftMap2 (stepN N k) (shiftMap2 (tA i) f) = shiftMap2 (tB i) f := by
      rw [← hsum1]; apply Prod.ext <;> ext t <;> simp [shiftMap2, shiftMap, add_assoc]
    have hpt1 : (a + X f (tA i : ℝ)) + X (shiftMap2 (tA i) f) (stepN N k : ℝ) = a + X f (tB i : ℝ) := by
      rw [X_shiftMap2 (tA i) f (stepN_pos N k).le, ← NNReal.coe_add, hsum1]; ring
    simp only [Set.mem_ofPred_eq]
    rw [hsh1, hpt1]
    -- Next step from `tB i` to `tA (i + 1)` via `Ain`!
    obtain ⟨hB1, hB2, _⟩ := hnB_bounds i him.le
    obtain ⟨hA1, hA2⟩ := hnA_bounds (i + 1) him
    have hltBA : nB i < nA (i + 1) := by
      have hlt_real : (tB i : ℝ) < (tA (i + 1) : ℝ) := by linarith [hδ₀_gap2 i him]
      rw [htB_coe, htA_coe, div_lt_div_iff_of_pos_right h2N_pos] at hlt_real
      exact_mod_cast hlt_real
    set j : ℕ := nA (i + 1) - nB i - 1
    have hj1 : nB i + (j + 1) = nA (i + 1) := by omega
    have hsum2 : tB i + stepN N j = tA (i + 1) := by
      apply NNReal.eq
      rw [NNReal.coe_add, htB_coe, stepN_coe, htA_coe, ← add_div]
      congr 1; exact_mod_cast hj1
    have hsum2_r : (tB i : ℝ) + (stepN N j : ℝ) = (tA (i + 1) : ℝ) := by rw [← NNReal.coe_add, hsum2]
    have hprev2_lt : (tB i : ℝ) + (j : ℝ) / (2 : ℝ) ^ N < α (i + 1) := by
      have hprev_n : nB i + j = nA (i + 1) - 1 := by omega
      have hlt_ceil : ((nA (i + 1) - 1 : ℕ) : ℝ) < (2 : ℝ) ^ N * α (i + 1) :=
        Nat.lt_ceil.mp (by omega : nA (i + 1) - 1 < nA (i + 1))
      rw [htB_coe, ← add_div, show (nB i : ℝ) + (j : ℝ) = ((nA (i + 1) - 1 : ℕ) : ℝ) by exact_mod_cast hprev_n,
        div_lt_iff₀ h2N_pos]
      linarith
    have hXsh2 : ∀ s : ℝ, 0 ≤ s → (a + X f (tB i : ℝ)) + X (shiftMap2 (tB i) f) s = a + X f ((tB i : ℝ) + s) :=
      fun s hs => by rw [X_shiftMap2 (tB i) f hs]; ring
    refine Set.mem_iUnion.mpr ⟨j, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s hs
      rw [hXsh2 s hs.1]
      exact hseg_in i him ((tB i : ℝ) + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · refine ⟨α (i + 1) - (tB i : ℝ), ⟨by linarith [hδ₀_gap2 i him], by linarith⟩, ?_⟩
      rw [hXsh2 _ (by linarith [hδ₀_gap2 i him]), add_sub_cancel]
      exact hα_norm (i + 1) him
    · intro s hs
      rw [hXsh2 s hs.1]
      by_cases hslt : (tB i : ℝ) + s < α (i + 1)
      · exact (hseg_in i him ((tB i : ℝ) + s) ⟨by linarith [hs.1], hslt⟩).2
      · push Not at hslt
        have hlt32 : ‖a + X f ((tB i : ℝ) + s)‖ < 3 / 2 :=
          hδ₀_α i him ((tB i : ℝ) + s) ⟨hslt, by linarith [hs.2, hA2]⟩
        have h32_lt : (3 / 2 : ℝ) < Real.exp l := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have : Real.exp 1 < Real.exp l := Real.exp_lt_exp.mpr (by linarith)
          linarith
        exact hlt32.trans h32_lt
    · rw [hXsh2 _ (stepN_pos N j).le, hsum2_r]
      exact hδ₀_α i him (tA (i + 1) : ℝ) ⟨hA1, by linarith [hA2]⟩
    · simp only [Set.mem_ofPred_eq]
      have hsh2 : shiftMap2 (stepN N j) (shiftMap2 (tB i) f) = shiftMap2 (tA (i + 1)) f := by
        rw [← hsum2]; apply Prod.ext <;> ext t <;> simp [shiftMap2, shiftMap, add_assoc]
      have hpt2 : (a + X f (tB i : ℝ)) + X (shiftMap2 (tB i) f) (stepN N j : ℝ) = a + X f (tA (i + 1) : ℝ) := by
        rw [X_shiftMap2 (tB i) f (stepN_pos N j).le, ← NNReal.coe_add, hsum2]; ring
      rw [hsh2, hpt2]
      exact hih

/-- Existence of the finite alternating crossing sequence `0 = α 0 < β 0 < ... < β m = β_*`
for any path `f ∈ SingleCrossInStrip a l W` with `X f 0 = 0` and `‖a‖ < 1`. -/
private lemma exists_crossing_decomposition {l : ℝ} (hl : 10 ≤ l) {a : ℂ} (ha : ‖a‖ < 1)
    {W : Set (ℝ × ℝ)} {f : Ω} (hX0 : X f 0 = 0) (hf : f ∈ SingleCrossInStrip a l W) :
    ∃ (m : ℕ) (α β : ℕ → ℝ) (t_end : ℝ) (Z : ℝ → ℝ × ℝ),
      α 0 = 0 ∧
      (∀ i ≤ m, α i < β i) ∧
      (∀ i < m, β i < α (i + 1)) ∧
      β m < t_end ∧
      (∀ i ≤ m, ‖a + X f (α i)‖ ≤ 1) ∧
      (∀ i ≤ m, ‖a + X f (β i)‖ = Real.exp 1) ∧
      (∀ i ≤ m, ∀ t ∈ Set.Ico (α i) (β i), ‖a + X f t‖ < Real.exp 1) ∧
      (∀ i < m, ∀ t ∈ Set.Ico (β i) (α (i + 1)), 1 < ‖a + X f t‖ ∧ ‖a + X f t‖ < Real.exp l) ∧
      ContinuousOn Z (Set.Icc (β m) t_end) ∧
      (∀ t ∈ Set.Icc (β m) t_end, E (Z t) = a + X f t) ∧
      (∀ t ∈ Set.Icc (β m) t_end, Z t ∈ W) ∧
      (∀ t ∈ Set.Ico (β m) t_end, (Z t).1 < l - 1 / 2) ∧
      (Z t_end).1 = l - 1 / 2 := by
  rcases hf with ⟨t₁, t₂, ht₁0, ht₁2, hnorm1, hnorm2, hlt_all, hmid, Z, hZc, hZE, hZW⟩
  have hcont : Continuous (fun t => ‖a + X f t‖) :=
    continuous_norm.comp (continuous_const.add (continuous_X f))
  have h1_lt_e : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_lt_l12 : Real.exp 1 < Real.exp (l - 1 / 2) := Real.exp_lt_exp.mpr (by linarith)
  have hl12_lt_l : Real.exp (l - 1 / 2) < Real.exp l := Real.exp_lt_exp.mpr (by linarith)
  -- First define the alternating sequence `(α k, β k)` on `[0, t₂]` by recursion on `k`
  let nextβ : ℝ → ℝ := fun u => sInf {t : ℝ | u ≤ t ∧ Real.exp 1 ≤ ‖a + X f t‖}
  let nextα : ℝ → ℝ := fun u => sInf {t : ℝ | u ≤ t ∧ (‖a + X f t‖ ≤ 1 ∨ Real.exp l ≤ ‖a + X f t‖)}
  let α : ℕ → ℝ := Nat.rec 0 (fun _ prev => nextα (nextβ prev))
  let β : ℕ → ℝ := fun i => nextβ (α i)
  have hα0 : α 0 = 0 := rfl
  have hstep_β : ∀ u : ℝ, 0 ≤ u → u ≤ t₁ → ‖a + X f u‖ ≤ 1 →
      u < nextβ u ∧ nextβ u < t₂ ∧ ‖a + X f (nextβ u)‖ = Real.exp 1 ∧
      ∀ t ∈ Set.Ico u (nextβ u), ‖a + X f t‖ < Real.exp 1 := by
    intro u hu0 hut₁ hunorm
    set S : Set ℝ := {t : ℝ | u ≤ t ∧ Real.exp 1 ≤ ‖a + X f t‖}
    have hS_ne : S.Nonempty := ⟨t₂, hut₁.trans ht₁2.le, by rw [hnorm2]; exact (he_lt_l12.trans hl12_lt_l).le⟩
    have hS_bdd : BddBelow S := ⟨u, fun t ht => ht.1⟩
    have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_Ici.preimage hcont)
    have hmem : nextβ u ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hgt : u < nextβ u := lt_of_le_of_ne hmem.1 fun h0 => by
      have h1 := hmem.2; rw [← h0] at h1; linarith
    have hlt_before : ∀ t ∈ Set.Ico u (nextβ u), ‖a + X f t‖ < Real.exp 1 := fun t ⟨ht1, ht2⟩ => by
      by_contra hge; push Not at hge
      exact not_le_of_gt ht2 (csInf_le hS_bdd ⟨ht1, hge⟩)
    have heq : ‖a + X f (nextβ u)‖ = Real.exp 1 := by
      apply le_antisymm _ hmem.2
      by_contra hgt'; push Not at hgt'
      have hopen : IsOpen ((fun s => ‖a + X f s‖) ⁻¹' Set.Ioi (Real.exp 1)) := isOpen_Ioi.preimage hcont
      obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.mp hopen (nextβ u) hgt'
      set s' := max u (nextβ u - d / 2)
      have hs'1 : s' < nextβ u := max_lt hgt (by linarith)
      have hs'2 : s' ∈ Metric.ball (nextβ u) d := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right u (nextβ u - d / 2)], by linarith⟩
      exact not_lt_of_ge (hlt_before s' ⟨le_max_left _ _, hs'1⟩).le (hb hs'2)
    have hlt2 : nextβ u < t₂ := lt_of_le_of_ne (csInf_le hS_bdd ⟨hut₁.trans ht₁2.le,
      by rw [hnorm2]; exact (he_lt_l12.trans hl12_lt_l).le⟩) fun h0 => by
      rw [h0, hnorm2] at heq; linarith
    exact ⟨hgt, hlt2, heq, hlt_before⟩
  have hstep_α : ∀ v : ℝ, 0 ≤ v → v < t₂ → ‖a + X f v‖ = Real.exp 1 →
      v < nextα v ∧ nextα v ≤ t₂ ∧
      (∀ t ∈ Set.Ico v (nextα v), 1 < ‖a + X f t‖ ∧ ‖a + X f t‖ < Real.exp l) ∧
      (nextα v = t₂ ∨ (nextα v ≤ t₁ ∧ ‖a + X f (nextα v)‖ ≤ 1)) := by
    intro v hv0 hvt2 hvnorm
    set S : Set ℝ := {t : ℝ | v ≤ t ∧ (‖a + X f t‖ ≤ 1 ∨ Real.exp l ≤ ‖a + X f t‖)}
    have hS_ne : S.Nonempty := ⟨t₂, hvt2.le, Or.inr hnorm2.ge⟩
    have hS_bdd : BddBelow S := ⟨v, fun t ht => ht.1⟩
    have hS_closed : IsClosed S := isClosed_Ici.inter ((isClosed_Iic.preimage hcont).union (isClosed_Ici.preimage hcont))
    have hmem : nextα v ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hgt : v < nextα v := lt_of_le_of_ne hmem.1 fun h0 => by
      have h1 := hmem.2; rw [← h0, hvnorm] at h1
      rcases h1 with h1a | h1b <;> linarith
    have hle2 : nextα v ≤ t₂ := csInf_le hS_bdd ⟨hvt2.le, Or.inr hnorm2.ge⟩
    have hstay : ∀ t ∈ Set.Ico v (nextα v), 1 < ‖a + X f t‖ ∧ ‖a + X f t‖ < Real.exp l := fun t ⟨ht1, ht2⟩ => by
      constructor <;> (by_contra hbad; push Not at hbad)
      · exact not_le_of_gt ht2 (csInf_le hS_bdd ⟨ht1, Or.inl hbad⟩)
      · exact not_le_of_gt ht2 (csInf_le hS_bdd ⟨ht1, Or.inr hbad⟩)
    refine ⟨hgt, hle2, hstay, ?_⟩
    rcases hmem.2 with hle1 | hge2
    · right
      refine ⟨?_, hle1⟩
      by_contra hgt1; push Not at hgt1
      rcases eq_or_lt_of_le hle2 with heq2 | hlt2'
      · rw [heq2, hnorm2] at hle1; linarith
      · linarith [(hmid (nextα v) ⟨hgt1, hlt2'⟩).1]
    · left
      apply le_antisymm hle2
      by_contra hlt2'; push Not at hlt2'
      exact not_le_of_gt (hlt_all (nextα v) ⟨hv0.trans hmem.1, hlt2'⟩) hge2
  -- Uniform continuity on `[0, t₂]` bounds the number of crossings strictly before `t₂`!
  have huc : UniformContinuousOn (fun t => ‖a + X f t‖) (Set.Icc 0 t₂) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ_uc, hδuc_pos, hbuc⟩ := Metric.uniformContinuousOn_iff.mp huc ((Real.exp 1 - 1) / 2) (by linarith)
  have hstep_gap : ∀ u : ℝ, 0 ≤ u → u ≤ t₁ → ‖a + X f u‖ ≤ 1 → u + δ_uc ≤ nextβ u := by
    intro u hu0 hut₁ hunorm
    obtain ⟨h1, h2, h3, _⟩ := hstep_β u hu0 hut₁ hunorm
    by_contra hlt; push Not at hlt
    have hd : dist (nextβ u) u < δ_uc := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]; linarith
    have hval := hbuc (nextβ u) ⟨hu0.trans h1.le, h2.le⟩ u ⟨hu0, hut₁.trans ht₁2.le⟩ hd
    rw [Real.dist_eq, h3] at hval
    linarith [(abs_lt.mp hval).2]
  -- There must exist `k` where `α (k + 1) = t₂` (otherwise `α k ≥ k * δ_uc > t₂`!)
  have hex_stop : ∃ m : ℕ, (∀ i ≤ m, 0 ≤ α i ∧ α i ≤ t₁ ∧ ‖a + X f (α i)‖ ≤ 1) ∧
      α (m + 1) = t₂ := by
    classical
    by_contra hnever
    -- By induction, `∀ k, (∀ i ≤ k, 0 ≤ α i ∧ α i ≤ t₁ ∧ ‖a + X f (α i)‖ ≤ 1) ∧ (k : ℝ) * δ_uc ≤ α k`
    have hall : ∀ k : ℕ, (∀ i ≤ k, 0 ≤ α i ∧ α i ≤ t₁ ∧ ‖a + X f (α i)‖ ≤ 1) ∧ (k : ℝ) * δ_uc ≤ α k := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun i hi => ?_, by simp [hα0]⟩
        have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0; exact ⟨by rw [hα0], ht₁0, by rw [hα0, hX0, add_zero]; exact ha.le⟩
      | succ k ih =>
        obtain ⟨hi_all, hgap_k⟩ := ih
        have hαk := hi_all k le_rfl
        obtain ⟨hβ1, hβ2, hβ3, _⟩ := hstep_β (α k) hαk.1 hαk.2.1 hαk.2.2
        have hαk1_step := hstep_α (β k) (hαk.1.trans hβ1.le) hβ2 hβ3
        have hnot_t2 : α (k + 1) ≠ t₂ := fun heq => hnever ⟨k, hi_all, heq⟩
        have hnext_ok : α (k + 1) ≤ t₁ ∧ ‖a + X f (α (k + 1))‖ ≤ 1 :=
          hαk1_step.2.2.2.resolve_left hnot_t2
        have hαk1_nn : 0 ≤ α (k + 1) := (hαk.1.trans hβ1.le).trans hαk1_step.1.le
        have hgap_step := hstep_gap (α k) hαk.1 hαk.2.1 hαk.2.2
        refine ⟨fun i hi => ?_, ?_⟩
        · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
          · exact ⟨hαk1_nn, hnext_ok.1, hnext_ok.2⟩
          · exact hi_all i (Nat.lt_succ_iff.mp hlt)
        · push_cast; linarith [hαk1_step.1]
    obtain ⟨K, hK⟩ := exists_nat_gt (t₁ / δ_uc)
    have h1 := (hall K).2
    have h2 := ((hall K).1 K le_rfl).2.1
    have h3 : t₁ < (K : ℝ) * δ_uc := (div_lt_iff₀ hδuc_pos).mp hK
    linarith
  obtain ⟨m, hm_ok, hm_end⟩ := hex_stop
  -- Notice `t₁ < β m < t₂` because `α (m + 1) = t₂`, so `[β m, t₂)` never hits `≤ 1`!
  have hβm_step := hstep_β (α m) (hm_ok m le_rfl).1 (hm_ok m le_rfl).2.1 (hm_ok m le_rfl).2.2
  have hαm1_step := hstep_α (β m) ((hm_ok m le_rfl).1.trans hβm_step.1.le) hβm_step.2.1 hβm_step.2.2.1
  have ht₁_lt_βm : t₁ < β m := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hβm_eq : ‖a + X f (β m)‖ = Real.exp 1 := hβm_step.2.2.1
      rw [heq, hnorm1] at hβm_eq; linarith
    · have hstay := hαm1_step.2.2.1 t₁ ⟨hlt.le, by rw [show nextα (β m) = α (m + 1) from rfl, hm_end]; exact ht₁2⟩
      linarith [hstay.1]
  -- Pick `t_end` = first hit of `exp (l - 1 / 2)` after `β m`!
  set S_end : Set ℝ := {t : ℝ | β m ≤ t ∧ Real.exp (l - 1 / 2) ≤ ‖a + X f t‖}
  set t_end : ℝ := sInf S_end
  have hSe_ne : S_end.Nonempty := ⟨t₂, hβm_step.2.1.le, by rw [hnorm2]; exact hl12_lt_l.le⟩
  have hSe_bdd : BddBelow S_end := ⟨β m, fun t ht => ht.1⟩
  have hSe_closed : IsClosed S_end := isClosed_Ici.inter (isClosed_Ici.preimage hcont)
  have hte_mem : t_end ∈ S_end := hSe_closed.csInf_mem hSe_ne hSe_bdd
  have hβm_lt_te : β m < t_end := lt_of_le_of_ne hte_mem.1 fun h0 => by
    have h1 := hte_mem.2; rw [← h0, hβm_step.2.2.1] at h1; linarith
  have hte_lt_t2 : t_end < t₂ := by
    have hle : t_end ≤ t₂ := csInf_le hSe_bdd ⟨hβm_step.2.1.le, by rw [hnorm2]; exact hl12_lt_l.le⟩
    refine lt_of_le_of_ne hle fun h0 => ?_
    have hopen : IsOpen ((fun s => ‖a + X f s‖) ⁻¹' Set.Ioi (Real.exp (l - 1 / 2))) := isOpen_Ioi.preimage hcont
    obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.mp hopen t₂ (by simp only [Set.mem_preimage, Set.mem_Ioi, hnorm2]; exact hl12_lt_l)
    set s' := max (β m) (t₂ - d / 2)
    have hs'1 : s' < t₂ := max_lt hβm_step.2.1 (by linarith)
    have hs'2 : s' ∈ Metric.ball t₂ d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (β m) (t₂ - d / 2)], by linarith⟩
    have hs'mem : s' ∈ S_end := ⟨le_max_left _ _, (hb hs'2).le⟩
    have : t_end ≤ s' := csInf_le hSe_bdd hs'mem
    linarith
  have hlt_te : ∀ t ∈ Set.Ico (β m) t_end, ‖a + X f t‖ < Real.exp (l - 1 / 2) := fun t ⟨ht1, ht2⟩ => by
    by_contra hge; push Not at hge
    exact not_le_of_gt ht2 (csInf_le hSe_bdd ⟨ht1, hge⟩)
  have hte_eq : ‖a + X f t_end‖ = Real.exp (l - 1 / 2) := by
    apply le_antisymm _ hte_mem.2
    by_contra hgt; push Not at hgt
    have hopen : IsOpen ((fun s => ‖a + X f s‖) ⁻¹' Set.Ioi (Real.exp (l - 1 / 2))) := isOpen_Ioi.preimage hcont
    obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.mp hopen t_end hgt
    set s' := max (β m) (t_end - d / 2)
    have hs'1 : s' < t_end := max_lt hβm_lt_te (by linarith)
    have hs'2 : s' ∈ Metric.ball t_end d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (β m) (t_end - d / 2)], by linarith⟩
    exact not_lt_of_ge (hlt_te s' ⟨le_max_left _ _, hs'1⟩).le (hb hs'2)
  refine ⟨m, α, β, t_end, Z, hα0,
    fun i hi => (hstep_β (α i) (hm_ok i hi).1 (hm_ok i hi).2.1 (hm_ok i hi).2.2).1,
    fun i hi => (hstep_α (β i) ((hm_ok i hi.le).1.trans (hstep_β (α i) (hm_ok i hi.le).1 (hm_ok i hi.le).2.1 (hm_ok i hi.le).2.2).1.le)
      (hstep_β (α i) (hm_ok i hi.le).1 (hm_ok i hi.le).2.1 (hm_ok i hi.le).2.2).2.1
      (hstep_β (α i) (hm_ok i hi.le).1 (hm_ok i hi.le).2.1 (hm_ok i hi.le).2.2).2.2.1).1,
    hβm_lt_te,
    fun i hi => (hm_ok i hi).2.2,
    fun i hi => (hstep_β (α i) (hm_ok i hi).1 (hm_ok i hi).2.1 (hm_ok i hi).2.2).2.2.1,
    fun i hi => (hstep_β (α i) (hm_ok i hi).1 (hm_ok i hi).2.1 (hm_ok i hi).2.2).2.2.2,
    fun i hi => (hstep_α (β i) ((hm_ok i hi.le).1.trans (hstep_β (α i) (hm_ok i hi.le).1 (hm_ok i hi.le).2.1 (hm_ok i hi.le).2.2).1.le)
      (hstep_β (α i) (hm_ok i hi.le).1 (hm_ok i hi.le).2.1 (hm_ok i hi.le).2.2).2.1
      (hstep_β (α i) (hm_ok i hi.le).1 (hm_ok i hi.le).2.1 (hm_ok i hi.le).2.2).2.2.1).2.2.1,
    hZc.mono (Set.Icc_subset_Icc ht₁_lt_βm.le hte_lt_t2.le),
    fun t ht => hZE t ⟨ht₁_lt_βm.le.trans ht.1, ht.2.trans hte_lt_t2.le⟩,
    fun t ht => hZW ⟨ht₁_lt_βm.trans_le ht.1, ht.2.trans_lt hte_lt_t2⟩,
    fun t ht => Real.exp_lt_exp.mp (by
      rw [← norm_E]; change ‖E (Z t)‖ < Real.exp (l - 1 / 2)
      rw [hZE t ⟨ht₁_lt_βm.le.trans ht.1, ht.2.le.trans hte_lt_t2.le⟩]; exact hlt_te t ht),
    Real.exp_injective (by
      rw [← norm_E]; change ‖E (Z t_end)‖ = Real.exp (l - 1 / 2)
      rw [hZE t_end ⟨ht₁_lt_βm.le.trans hβm_lt_te.le, hte_lt_t2.le⟩, hte_eq])⟩

/-! ### Theorem 4: Single-BM strip crossing bound (`SingleCrossInStrip` and `LiftEv`) -/

/-- Direct single-BM strip-crossing bound matching `SingleCrossInStrip a l W`. -/
theorem single_bm_cross_in_strip_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l M B : ℝ} (hl : 10 ≤ l) (hM : 1 ≤ M) (hB_nn : 0 ≤ B)
    {a : ℂ} (ha : ‖a‖ < 1)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M)
    (hW_lifts : ∀ y : ℝ, ∃ q₁ q₂ : ℤ, ∀ q : ℤ,
      (1, y + 2 * Real.pi * (q : ℝ)) ∈ W → q = q₁ ∨ q = q₂)
    (hU_bound : ∀ (h : ℝ), 0 < h → ∀ (S : Finset (ℤ × ℤ)),
      let U : Set (ℝ × ℝ) := gridDomain h S ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
      U ⊆ W → closure U ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ) ⊆ W →
      ∀ y₀ : ℝ, (1, y₀) ∈ U → stripExitProb (P.prod P) U l (1, y₀) ≤ B) :
    (P.prod P).real (SingleCrossInStrip a l W) ≤ 2 * l * B := by
  let μ := P.prod P
  -- Define monotone increasing sets `Ev_n n` (for dyadic exhaustion `U_n`)
  let Ev_n : ℕ → Set Ω := fun n =>
    {f : Ω | ∃ (m : ℕ) (α β : ℕ → ℝ) (t_end : ℝ) (Z : ℝ → ℝ × ℝ),
      X f 0 = 0 ∧ α 0 = 0 ∧
      (∀ i ≤ m, α i < β i) ∧ (∀ i < m, β i < α (i + 1)) ∧ β m < t_end ∧
      (∀ i ≤ m, ‖a + X f (α i)‖ ≤ 1) ∧ (∀ i ≤ m, ‖a + X f (β i)‖ = Real.exp 1) ∧
      (∀ i ≤ m, ∀ t ∈ Set.Ico (α i) (β i), ‖a + X f t‖ < Real.exp 1) ∧
      (∀ i < m, ∀ t ∈ Set.Ico (β i) (α (i + 1)), 1 < ‖a + X f t‖ ∧ ‖a + X f t‖ < Real.exp l) ∧
      ContinuousOn Z (Set.Icc (β m) t_end) ∧
      (∀ t ∈ Set.Icc (β m) t_end, E (Z t) = a + X f t) ∧
      (∀ t ∈ Set.Ico (β m) t_end, Z t ∈ dyadicU W l M n) ∧
      (Z t_end).1 = l - 1 / 2}
  have hEv_n_mono : Monotone Ev_n := fun n₁ n₂ hle f hf => by
    rcases hf with ⟨m, α, β, t_end, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨m, α, β, t_end, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      fun t ht => dyadicU_mono W l M hle (h12 t ht), h13⟩
  have hcov_ae : ∀ᵐ f ∂μ, f ∈ SingleCrossInStrip a l W → f ∈ ⋃ n : ℕ, Ev_n n := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with f hX0 hf
    obtain ⟨m, α, β, t_end, Z, hα0, h1, h2, h3, h4, h5, h6, h7, hZc, hZE, hZW, hZx_lt, hZ_end⟩ :=
      exists_crossing_decomposition hl ha hX0 hf
    have hcomp : IsCompact (Z '' Set.Icc (β m) t_end) := isCompact_Icc.image_of_continuousOn hZc
    have hsubW : Z '' Set.Icc (β m) t_end ⊆ W := by rintro _ ⟨t, ht, rfl⟩; exact hZW t ht
    obtain ⟨n, hn⟩ := compact_subset_dyadicDomain (by linarith) hM hW_open hW_sub hcomp hsubW
    refine Set.mem_iUnion.mpr ⟨n, m, α, β, t_end, Z, hX0, hα0, h1, h2, h3, h4, h5, h6, h7, hZc, hZE, ?_, hZ_end⟩
    intro t ht
    have hmem_G : Z t ∈ gridDomain (dyadicH n) (dyadicCells W l M n) := hn ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    have hmem_W : Z t ∈ W := hZW t ⟨ht.1, ht.2.le⟩
    exact ⟨hmem_G, ⟨(hW_sub hmem_W).1.1, hZx_lt t ht⟩, trivial⟩
  -- For each fixed `n`, prove `μ (Ev_n n) ≤ ENNReal.ofReal (2 * l * B)`
  have hbound_n : ∀ n : ℕ, μ (Ev_n n) ≤ ENNReal.ofReal (2 * l * B) := by
    intro n
    set U := dyadicU W l M n
    have hU_open : IsOpen U := isOpen_interior.inter (isOpen_Ioo.prod isOpen_univ)
    have hU_sub_W : U ⊆ W := dyadicU_subset W l M n
    have hU_sub_strip : U ⊆ Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ := Set.inter_subset_right
    have hUc_ne : Uᶜ.Nonempty := ⟨(0, 0), fun h => by linarith [(hU_sub_strip h).1.1]⟩
    have hUb : ∀ y₀ : ℝ, (1, y₀) ∈ U → stripExitProb μ U l (1, y₀) ≤ B :=
      hU_bound (dyadicH n) (dyadicH_pos n) (dyadicCells W l M n) hU_sub_W (closure_dyadicU_subset W l M n)
    -- Exhaust `Ev_n n` by `ε_r = 1 / (r + 1)`
    let Ev_nr : ℕ → Set Ω := fun r =>
      {f : Ω | ∃ (m : ℕ) (α β : ℕ → ℝ) (t_end : ℝ) (Z : ℝ → ℝ × ℝ),
        X f 0 = 0 ∧ α 0 = 0 ∧
        (∀ i ≤ m, α i < β i) ∧ (∀ i < m, β i < α (i + 1)) ∧ β m < t_end ∧
        (∀ i ≤ m, ‖a + X f (α i)‖ ≤ 1) ∧ (∀ i ≤ m, ‖a + X f (β i)‖ = Real.exp 1) ∧
        (∀ i ≤ m, ∀ t ∈ Set.Ico (α i) (β i), ‖a + X f t‖ < Real.exp 1) ∧
        (∀ i < m, ∀ t ∈ Set.Ico (β i) (α (i + 1)), 1 < ‖a + X f t‖ ∧ ‖a + X f t‖ < Real.exp l) ∧
        ContinuousOn Z (Set.Icc (β m) t_end) ∧
        (∀ t ∈ Set.Icc (β m) t_end, E (Z t) = a + X f t) ∧
        (∀ t ∈ Set.Ico (β m) t_end, Z t ∈ U) ∧
        1 / ((r : ℝ) + 1) ≤ Metric.infDist (Z (β m)) Uᶜ ∧
        (Z t_end).1 = l - 1 / 2}
    have hEv_nr_mono : Monotone Ev_nr := fun r₁ r₂ hle f hf => by
      rcases hf with ⟨m, α, β, t_end, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      have hdiv : 1 / ((r₂ : ℝ) + 1) ≤ 1 / ((r₁ : ℝ) + 1) := by gcongr
      exact ⟨m, α, β, t_end, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hdiv.trans h13, h14⟩
    have hcov_r : Ev_n n ⊆ ⋃ r : ℕ, Ev_nr r := by
      rintro f ⟨m, α, β, t_end, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      have hpos : 0 < Metric.infDist (Z (β m)) Uᶜ :=
        (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (fun h => h (h12 (β m) ⟨le_rfl, h5⟩))
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.mpr ⟨r, m, α, β, t_end, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hr.le, h13⟩
    have hbound_r : ∀ r : ℕ, μ (Ev_nr r) ≤ ENNReal.ofReal (2 * l * B) := by
      intro r
      set ε : ℝ := 1 / ((r : ℝ) + 1)
      have hε : 0 < ε := by positivity
      -- Show `μ (Ev_nr r) ≤ ENNReal.ofReal (2 * l * (B + δ) / (1 - δ))` for every `δ ∈ (0, 1/2)`!
      have hbound_δ : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
          μ (Ev_nr r) ≤ ENNReal.ofReal (2 * l * (B + δ) / (1 - δ)) := by
        intro δ hδ hδ_lt
        obtain ⟨ρ_x, hρx_pos, hρx_lt, hunif⟩ :=
          exists_uniform_stripExitProb_bound hB hl hM hU_open hU_sub_strip hUb hε hδ
        set ρ_w : ℝ := min (Real.exp 1 - Real.exp (1 - δ)) (Real.exp l - Real.exp 1)
        have hρw_pos : 0 < ρ_w := lt_min (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
          (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
        have hρw_lo : Real.exp (1 - δ) ≤ Real.exp 1 - ρ_w / 2 := by
          linarith [min_le_left (Real.exp 1 - Real.exp (1 - δ)) (Real.exp l - Real.exp 1)]
        have hρw_hi : Real.exp 1 + ρ_w / 2 < Real.exp l := by
          linarith [min_le_right (Real.exp 1 - Real.exp (1 - δ)) (Real.exp l - Real.exp 1)]
        have hcov_m : Ev_nr r ⊆ ⋃ m : ℕ, ⋃ N₀ : ℕ, ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N),
            ChainD U l M ε ρ_x ρ_w N m a := by
          rintro f ⟨m, α, β, t_end, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
          obtain ⟨N₀, hN₀⟩ := mem_chainD_of_crossing_times hl hM hε hρx_pos hρw_pos hρx_lt
            hU_sub_W hW_sub hU_sub_strip h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
          exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨N₀,
            Set.mem_iInter.mpr fun N => Set.mem_iInter.mpr fun hN => hN₀ N hN⟩⟩
        have hbound_m : ∀ m : ℕ,
            μ (⋃ N₀ : ℕ, ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N), ChainD U l M ε ρ_x ρ_w N m a) ≤
            ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) := by
          intro m
          let L : ℕ → Set Ω := fun N₀ => ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N), ChainD U l M ε ρ_x ρ_w N m a
          have hL_mono : Monotone L := fun N₁ N₂ hle f hf =>
            Set.mem_iInter.mpr fun N => Set.mem_iInter.mpr fun hN =>
              (Set.mem_iInter.mp (Set.mem_iInter.mp hf N)) (hle.trans hN)
          rw [hL_mono.measure_iUnion]
          refine iSup_le fun N₀ => ?_
          have hsubN : L N₀ ⊆ ChainD U l M ε ρ_x ρ_w N₀ m a := fun f hf =>
            (Set.mem_iInter.mp (Set.mem_iInter.mp hf N₀)) le_rfl
          exact (measure_mono hsubN).trans
            (prob_chainD_le hB hl hB_nn hε hδ hδ_lt hρx_lt hρw_pos hρw_lo hρw_hi
              hU_open hU_sub_W hU_sub_strip hW_lifts hunif N₀ m a (ha.trans (by norm_num)))
        have hgeom_q_nn : 0 ≤ 1 - (1 - δ) / l := by
          have : (1 - δ) / l ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        have hgeom_q_lt1 : 1 - (1 - δ) / l < 1 := by
          have : 0 < (1 - δ) / l := div_pos (by linarith) (by linarith)
          linarith
        have hsum_eq : (∑' m : ℕ, ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ)))) =
            ENNReal.ofReal (2 * l * (B + δ) / (1 - δ)) := by
          have hsumm : Summable (fun m : ℕ => (1 - (1 - δ) / l) ^ m * (2 * (B + δ))) :=
            (summable_geometric_of_lt_one hgeom_q_nn hgeom_q_lt1).mul_right _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (pow_nonneg hgeom_q_nn m) (by linarith)) hsumm]
          congr 1
          rw [tsum_mul_right, tsum_geometric_of_lt_one hgeom_q_nn hgeom_q_lt1]
          field_simp [show 1 - δ ≠ 0 by linarith, show l ≠ 0 by linarith]
          ring
        calc μ (Ev_nr r)
            ≤ μ (⋃ m : ℕ, ⋃ N₀ : ℕ, ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N), ChainD U l M ε ρ_x ρ_w N m a) :=
              measure_mono hcov_m
          _ ≤ ∑' m : ℕ, μ (⋃ N₀ : ℕ, ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N), ChainD U l M ε ρ_x ρ_w N m a) :=
              measure_iUnion_le _
          _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1 - (1 - δ) / l) ^ m * (2 * (B + δ))) := tsum_le_tsum hbound_m
          _ = ENNReal.ofReal (2 * l * (B + δ) / (1 - δ)) := hsum_eq
      -- Let `δ → 0⁺` via `δ_j = 1 / (j + 4)`
      have hreal_ub : μ.real (Ev_nr r) ≤ 2 * l * B := by
        have htend : Tendsto (fun j : ℕ => 2 * l * (B + 1 / ((j : ℝ) + 4)) / (1 - 1 / ((j : ℝ) + 4)))
            atTop (𝓝 (2 * l * B)) := by
          have h0 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 4)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have hfun : (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 4)) =
                (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun j : ℕ => j + 3) := by
              ext j; simp only [Function.comp_apply]; push_cast; ring
            rw [hfun]
            exact h1.comp (tendsto_add_atTop_nat 3)
          have hnum : Tendsto (fun j : ℕ => 2 * l * (B + 1 / ((j : ℝ) + 4))) atTop (𝓝 (2 * l * (B + 0))) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.add h0)
          have hden : Tendsto (fun j : ℕ => 1 - 1 / ((j : ℝ) + 4)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub h0
          simpa [Pi.div_def] using hnum.div hden (by norm_num)
        refine ge_of_tendsto' htend fun j => ?_
        have hδj : 0 < 1 / ((j : ℝ) + 4) := by positivity
        have hδj_lt : 1 / ((j : ℝ) + 4) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (by positivity) (by linarith)) (hbound_δ _ hδj hδj_lt)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hreal_ub
    calc μ (Ev_n n) ≤ μ (⋃ r : ℕ, Ev_nr r) := measure_mono hcov_r
      _ = ⨆ r : ℕ, μ (Ev_nr r) := hEv_nr_mono.measure_iUnion
      _ ≤ ENNReal.ofReal (2 * l * B) := iSup_le hbound_r
  have hmain : μ (SingleCrossInStrip a l W) ≤ ENNReal.ofReal (2 * l * B) := by
    calc μ (SingleCrossInStrip a l W)
        ≤ μ (⋃ n : ℕ, Ev_n n) := measure_mono_ae hcov_ae
      _ = ⨆ n : ℕ, μ (Ev_n n) := hEv_n_mono.measure_iUnion
      _ ≤ ENNReal.ofReal (2 * l * B) := iSup_le hbound_n
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmain

/-- Theorem 4: Single-BM lift bound for `(s f, τ f)` excursions lifting into `W`. -/
theorem single_bm_lift_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l M B : ℝ} (hl : 10 ≤ l) (hM : 1 ≤ M) (hB_nn : 0 ≤ B)
    {a : ℂ} (ha : ‖a‖ < 1)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M)
    (hW_lifts : ∀ y : ℝ, ∃ q₁ q₂ : ℤ, ∀ q : ℤ,
      (1, y + 2 * Real.pi * (q : ℝ)) ∈ W → q = q₁ ∨ q = q₂)
    (hU_bound : ∀ (h : ℝ), 0 < h → ∀ (S : Finset (ℤ × ℤ)),
      let U : Set (ℝ × ℝ) := gridDomain h S ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
      U ⊆ W → closure U ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ) ⊆ W →
      ∀ y₀ : ℝ, (1, y₀) ∈ U → stripExitProb (P.prod P) U l (1, y₀) ≤ B) :
    let τ : Ω → ℝ := fun f => sInf {t : ℝ | 0 ≤ t ∧ ‖a + X f t‖ = Real.exp l}
    let s : Ω → ℝ := fun f => sSup {t : ℝ | t ∈ Set.Icc 0 (τ f) ∧ ‖a + X f t‖ = 1}
    let LiftEv : Set Ω := {f : Ω | ∃ Z : ℝ → ℝ × ℝ,
      ContinuousOn Z (Set.Icc (s f) (τ f)) ∧
      (∀ t ∈ Set.Icc (s f) (τ f), E (Z t) = a + X f t) ∧
      Set.MapsTo Z (Set.Ioo (s f) (τ f)) W}
    (P.prod P).real LiftEv ≤ 2 * l * B := by
  intro τ s LiftEv
  have h1_lt_el : 1 < Real.exp l := Real.one_lt_exp_iff.mpr (by linarith)
  have hsub_ae : ∀ᵐ f ∂(P.prod P), f ∈ LiftEv → f ∈ SingleCrossInStrip a l W := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal, ae_hits_sphere hB a (ha.trans h1_lt_el)] with
      f hX0 ⟨t_hit, ht_hit0, ht_hit_eq⟩ ⟨Z, hZc, hZE, hZW⟩
    have hcont : Continuous (fun t => ‖a + X f t‖) :=
      continuous_norm.comp (continuous_const.add (continuous_X f))
    set Sτ : Set ℝ := {t : ℝ | 0 ≤ t ∧ ‖a + X f t‖ = Real.exp l}
    have hSτ_ne : Sτ.Nonempty := ⟨t_hit, ht_hit0, ht_hit_eq⟩
    have hSτ_bdd : BddBelow Sτ := ⟨0, fun t ht => ht.1⟩
    have hSτ_closed : IsClosed Sτ := isClosed_Ici.inter (isClosed_singleton.preimage hcont)
    have hτ_mem : τ f ∈ Sτ := hSτ_closed.csInf_mem hSτ_ne hSτ_bdd
    have hτ_pos : 0 < τ f := lt_of_le_of_ne hτ_mem.1 fun h0 => by
      have h1 := hτ_mem.2; rw [← h0, hX0, add_zero] at h1; linarith
    have hlt_τ : ∀ t ∈ Set.Ico (0 : ℝ) (τ f), ‖a + X f t‖ < Real.exp l := fun t ⟨ht0, htτ⟩ => by
      by_contra hge; push Not at hge
      have hmem : Real.exp l ∈ Set.Icc ‖a + X f 0‖ ‖a + X f t‖ := by
        rw [hX0, add_zero]; exact ⟨(ha.trans h1_lt_el).le, hge⟩
      obtain ⟨t', ht', ht'eq⟩ := intermediate_value_Icc ht0 hcont.continuousOn hmem
      exact not_le_of_gt (ht'.2.trans_lt htτ) (csInf_le hSτ_bdd ⟨ht'.1, ht'eq⟩)
    -- Analyze `s f = sSup {t ∈ Icc 0 (τ f) | ‖a + X f t‖ = 1}`
    set Ss : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 (τ f) ∧ ‖a + X f t‖ = 1}
    have hSs_ne : Ss.Nonempty := by
      have hmem : (1 : ℝ) ∈ Set.Icc ‖a + X f 0‖ ‖a + X f (τ f)‖ := by
        rw [hX0, add_zero, hτ_mem.2]; exact ⟨ha.le, h1_lt_el.le⟩
      obtain ⟨t', ht', ht'eq⟩ := intermediate_value_Icc hτ_pos.le hcont.continuousOn hmem
      exact ⟨t', ht', ht'eq⟩
    have hSs_bdd : BddAbove Ss := ⟨τ f, fun t ht => ht.1.2⟩
    have hSs_closed : IsClosed Ss := isClosed_Icc.inter (isClosed_singleton.preimage hcont)
    have hs_mem : s f ∈ Ss := hSs_closed.csSup_mem hSs_ne hSs_bdd
    have hs_lt_τ : s f < τ f := lt_of_le_of_ne hs_mem.1.2 fun h0 => by
      have h1 := hs_mem.2; rw [h0, hτ_mem.2] at h1; linarith
    have hgt1_mid : ∀ t ∈ Set.Ioo (s f) (τ f), 1 < ‖a + X f t‖ := fun t ⟨ht1, ht2⟩ => by
      by_contra hle; push Not at hle
      have hmem : (1 : ℝ) ∈ Set.Icc ‖a + X f t‖ ‖a + X f (τ f)‖ := by
        rw [hτ_mem.2]; exact ⟨hle, h1_lt_el.le⟩
      obtain ⟨t', ht', ht'eq⟩ := intermediate_value_Icc ht2.le hcont.continuousOn hmem
      have ht'_mem : t' ∈ Ss := ⟨⟨hs_mem.1.1.trans (ht1.le.trans ht'.1), ht'.2⟩, ht'eq⟩
      exact not_le_of_gt (ht1.trans_le ht'.1) (le_csSup hSs_bdd ht'_mem)
    exact ⟨s f, τ f, hs_mem.1.1, hs_lt_τ, hs_mem.2, hτ_mem.2, hlt_τ,
      fun t ht => ⟨hgt1_mid t ht, hlt_τ t ⟨hs_mem.1.1.trans ht.1.le, ht.2⟩⟩, Z, hZc, hZE, hZW⟩
  calc (P.prod P).real LiftEv
      ≤ (P.prod P).real (SingleCrossInStrip a l W) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    _ ≤ 2 * l * B := single_bm_cross_in_strip_bound hB hl hM hB_nn ha hW_open hW_sub hW_lifts hU_bound

/-- Wrapper of Theorem 4 using the `.ncard ≤ 2` multiplicity hypothesis. -/
theorem single_bm_lift_bound_ncard {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {l M B : ℝ} (hl : 10 ≤ l) (hM : 1 ≤ M) (hB_nn : 0 ≤ B)
    {a : ℂ} (ha : ‖a‖ < 1)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W)
    (hW_sub : W ⊆ Set.Ioo 0 l ×ˢ Set.Ioo (-M) M)
    (hW_lifts : ∀ y : ℝ, {q : ℤ | (1, y + 2 * Real.pi * (q : ℝ)) ∈ W}.ncard ≤ 2)
    (hU_bound : ∀ (h : ℝ), 0 < h → ∀ (S : Finset (ℤ × ℤ)),
      let U : Set (ℝ × ℝ) := gridDomain h S ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ)
      U ⊆ W → closure U ∩ (Set.Ioo 0 (l - 1 / 2) ×ˢ Set.univ) ⊆ W →
      ∀ y₀ : ℝ, (1, y₀) ∈ U → stripExitProb (P.prod P) U l (1, y₀) ≤ B) :
    let τ : Ω → ℝ := fun f => sInf {t : ℝ | 0 ≤ t ∧ ‖a + X f t‖ = Real.exp l}
    let s : Ω → ℝ := fun f => sSup {t : ℝ | t ∈ Set.Icc 0 (τ f) ∧ ‖a + X f t‖ = 1}
    let LiftEv : Set Ω := {f : Ω | ∃ Z : ℝ → ℝ × ℝ,
      ContinuousOn Z (Set.Icc (s f) (τ f)) ∧
      (∀ t ∈ Set.Icc (s f) (τ f), E (Z t) = a + X f t) ∧
      Set.MapsTo Z (Set.Ioo (s f) (τ f)) W}
    (P.prod P).real LiftEv ≤ 2 * l * B := by
  have hW_lifts' : ∀ y : ℝ, ∃ q₁ q₂ : ℤ, ∀ q : ℤ,
      (1, y + 2 * Real.pi * (q : ℝ)) ∈ W → q = q₁ ∨ q = q₂ := by
    intro y
    set S : Set ℤ := {q : ℤ | (1, y + 2 * Real.pi * (q : ℝ)) ∈ W}
    have hS_fin : S.Finite := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      set K : ℤ := ⌈(|y| + M) / (2 * Real.pi)⌉₊ + 1
      refine (Finset.finite_toSet (Finset.Icc (-K) K)).subset fun q hq => ?_
      have hqW := (hW_sub hq).2
      have hK : (|y| + M) / (2 * Real.pi) ≤ (K : ℝ) := by
        have := Nat.le_ceil ((|y| + M) / (2 * Real.pi))
        dsimp only [K]; push_cast; linarith
      have hKmul : |y| + M ≤ (K : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp hK
      simp only [Finset.mem_coe, Finset.mem_Icc]
      constructor
      · have : (-K : ℝ) ≤ (q : ℝ) := by nlinarith [hqW.1, neg_abs_le y, le_abs_self y]
        exact_mod_cast this
      · have : (q : ℝ) ≤ (K : ℝ) := by nlinarith [hqW.2, neg_abs_le y, le_abs_self y]
        exact_mod_cast this
    have hcard : hS_fin.toFinset.card ≤ 2 := by
      rw [← Set.ncard_eq_toFinset_card S hS_fin]; exact hW_lifts y
    rcases Finset.eq_empty_or_nonempty hS_fin.toFinset with hemp | ⟨q₁, hq₁⟩
    · refine ⟨0, 0, fun q hq => ?_⟩
      have : q ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr hq
      rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
    · rcases Finset.eq_empty_or_nonempty (hS_fin.toFinset.erase q₁) with hemp2 | ⟨q₂, hq₂⟩
      · refine ⟨q₁, q₁, fun q hq => Or.inl ?_⟩
        by_contra hne
        have : q ∈ hS_fin.toFinset.erase q₁ := Finset.mem_erase.mpr ⟨hne, hS_fin.mem_toFinset.mpr hq⟩
        rw [hemp2] at this; exact absurd this (Finset.notMem_empty _)
      · refine ⟨q₁, q₂, fun q hq => ?_⟩
        by_contra hboth; push Not at hboth
        have hmem3 : {q₁, q₂, q} ⊆ hS_fin.toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hq₁
          · exact Finset.mem_of_mem_erase hq₂
          · exact hS_fin.mem_toFinset.mpr hq
        have hq2_ne : q₂ ≠ q₁ := (Finset.mem_erase.mp hq₂).1
        have hcard3 : ({q₁, q₂, q} : Finset ℤ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hq2_ne.symm, hboth.1.symm]),
            Finset.card_insert_of_notMem (by simp [hboth.2.symm]), Finset.card_singleton]
        have hle3 : 3 ≤ hS_fin.toFinset.card := hcard3 ▸ Finset.card_le_card hmem3
        omega
  exact single_bm_lift_bound hB hl hM hB_nn ha hW_open hW_sub hW_lifts' hU_bound

end

end Conjectures.BrownianBuriedPoints.AvoidanceBrownianMarkov
