import Conjectures.BrownianBuriedPoints.OrderedVisits.BallVisits
import Conjectures.BrownianBuriedPoints.OrderedVisits.HalfPlaneExit
import Conjectures.BrownianBuriedPoints.OrderedVisits.IntervalDiscretize

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsChain

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.OrderedVisitsRotationalTube
open Conjectures.BrownianBuriedPoints.OrderedVisitsExitHarmonic
open Conjectures.BrownianBuriedPoints.OrderedVisitsBallVisits
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open Conjectures.BrownianBuriedPoints.OrderedVisitsExit
open Conjectures.BrownianBuriedPoints.OrderedVisitsDiscretize
open scoped ENNReal NNReal Real

noncomputable section

/-! ### Part 1: Basic `dyadT`, `shiftMap2`, and `stayIn` helpers -/

lemma dyadT_add (N a b : ℕ) : dyadT N a + dyadT N b = dyadT N (a + b) := by
  ext; simp [dyadT, add_div]

lemma shiftMap2_shiftMap2 (t₁ t₂ : ℝ≥0) (f : Ω) :
    shiftMap2 t₂ (shiftMap2 t₁ f) = shiftMap2 (t₁ + t₂) f := by
  apply Prod.ext <;> ext u <;> simp [shiftMap2, shiftMap, add_assoc]

lemma X_shiftMap2_zero (t₀ : ℝ≥0) (f : Ω) : X (shiftMap2 t₀ f) 0 = 0 := by
  rw [X_shiftMap2 t₀ f le_rfl, add_zero, sub_self]

lemma dyadT_eq_rat (N k : ℕ) : ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) = (dyadT N k : ℝ) := by
  refine ⟨(k : ℚ) / (2 : ℚ) ^ N, by positivity, ?_⟩
  rw [dyadT_coe]; push_cast; rfl

lemma exists_dyad_in_Ioo {h u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hvh : v < h)
    {N : ℕ} (hN : (2 : ℝ)⁻¹ ^ N < v - u) :
    ∃ k : ℕ, k < dyadK h N ∧ u < (dyadT N k : ℝ) ∧ (dyadT N k : ℝ) < v := by
  set k : ℕ := ⌊(2 : ℝ) ^ N * u⌋₊ + 1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hku : u < (dyadT N k : ℝ) := by
    rw [dyadT_coe, lt_div_iff₀ h2pos, mul_comm]
    dsimp only [k]; push_cast
    exact Nat.lt_floor_add_one ((2 : ℝ) ^ N * u)
  have hkv : (dyadT N k : ℝ) < v := by
    rw [dyadT_coe]
    have hfl : (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) ≤ (2 : ℝ) ^ N * u := Nat.floor_le (by positivity)
    have hinv : (1 : ℝ) / (2 : ℝ) ^ N = (2 : ℝ)⁻¹ ^ N := by rw [one_div, inv_pow]
    have hk_eq : (k : ℝ) / (2 : ℝ) ^ N = (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) / (2 : ℝ) ^ N + (2 : ℝ)⁻¹ ^ N := by
      dsimp only [k]; push_cast; rw [add_div, hinv]
    rw [hk_eq]
    have h1 : (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) / (2 : ℝ) ^ N ≤ u := by
      rw [div_le_iff₀ h2pos]; linarith
    linarith
  exact ⟨k, dyadT_lt_iff.mp (hkv.trans hvh), hku, hkv⟩

lemma measurableSet_prod_stayIn_Icc {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, p.1 + X p.2 s ∈ V} := by
  have heval_meas : ∀ s : ℝ, Measurable (fun p : ℂ × Ω => p.1 + X p.2 s) := fun s =>
    measurable_fst.add ((measurable_X_eval s).comp measurable_snd)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have heq : {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) 0, p.1 + X p.2 s ∈ V} =
        {p : ℂ × Ω | p.1 + X p.2 0 ∈ V} := by
      ext ⟨y, f⟩
      simp only [Set.mem_ofPred_eq, Set.Icc_self, Set.mem_singleton_iff, forall_eq]
    rw [heq]
    exact hV.measurableSet.preimage (heval_meas 0)
  · have heq : {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, p.1 + X p.2 s ∈ V} =
        ⋃ n : ℕ, ⋂ r : ℚ, ⋂ (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ t),
          {p : ℂ × Ω | 1 / ((n : ℝ) + 1) ≤ Metric.infDist (p.1 + X p.2 (r : ℝ)) Vᶜ} := by
      ext ⟨y, f⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hV_t
        have hcont : Continuous (fun s : ℝ => Metric.infDist (y + X f s) Vᶜ) :=
          (Metric.continuous_infDist_pt Vᶜ).comp (continuous_const.add (continuous_X f))
        obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
          ⟨0, ⟨le_rfl, ht_pos.le⟩⟩ hcont.continuousOn
        have hpos : 0 < Metric.infDist (y + X f s₀) Vᶜ :=
          (hV.isClosed_compl.notMem_iff_infDist_pos hVne).mp (by simpa using hV_t s₀ hs₀)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, fun r hr => hn.le.trans (hmin hr)⟩
      · rintro ⟨n, hn⟩ s hs
        have hle : 1 / ((n : ℝ) + 1) ≤ Metric.infDist (y + X f s) Vᶜ := by
          by_contra hlt; push Not at hlt
          have hcont : Continuous (fun u : ℝ => Metric.infDist (y + X f u) Vᶜ) :=
            (Metric.continuous_infDist_pt Vᶜ).comp (continuous_const.add (continuous_X f))
          set ε : ℝ := 1 / ((n : ℝ) + 1) - Metric.infDist (y + X f s) Vᶜ
          have hε : 0 < ε := sub_pos.mpr hlt
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
          have hlohi : max (0 : ℝ) (s - δ / 2) < min t (s + δ / 2) := by
            rw [lt_min_iff]
            constructor
            · exact max_lt ht_pos (by linarith [hs.2])
            · exact max_lt (by linarith [hs.1]) (by linarith)
          obtain ⟨r, hlo_r, hr_hi⟩ := exists_rat_btwn hlohi
          have hr_mem : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ t :=
            ⟨(le_max_left 0 _).trans hlo_r.le, hr_hi.le.trans (min_le_left _ _)⟩
          have hr_dist : dist (r : ℝ) s < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : s - δ / 2 < (r : ℝ) := (le_max_right 0 _).trans_lt hlo_r
            have h2 : (r : ℝ) < s + δ / 2 := hr_hi.trans_le (min_le_right _ _)
            exact ⟨by linarith, by linarith⟩
          have hclose := hball hr_dist
          rw [Real.dist_eq] at hclose
          have hr_ge := hn r hr_mem
          have habs := (abs_lt.mp hclose).2
          linarith
        have hpos : 0 < Metric.infDist (y + X f s) Vᶜ := lt_of_lt_of_le (by positivity) hle
        have hnot : y + X f s ∉ Vᶜ := (hV.isClosed_compl.notMem_iff_infDist_pos hVne).mpr hpos
        simpa using hnot
    rw [heq]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le measurable_const
      ((Metric.continuous_infDist_pt Vᶜ).measurable.comp (heval_meas (r : ℝ)))

/-! ### Part 2: `StepDone`, `InitExitN`, `ChainFromN`, `InitChainN`, and Strong Markov Bounds -/

structure StepSpec where
  c : ℂ
  r : ℝ
  T : Set ℂ
  eBound : ℝ≥0∞

def StepDonePred (N : ℕ) (V T : Set ℂ) (c_next : ℂ) (r_next : ℝ) (y : ℂ) (f : Ω) (m' : ℕ) : Prop :=
  (∃ s_idx ≤ m', (∀ s ∈ Set.Icc (0 : ℝ) (dyadT N s_idx : ℝ), y + X f s ∈ V) ∧
    y + X f (dyadT N s_idx : ℝ) ∈ T) ∧
  2 * r_next < ‖y + X f (dyadT N m' : ℝ) - c_next‖

def StepDone (N : ℕ) (h : ℝ) (V T : Set ℂ) (c_next : ℂ) (r_next : ℝ) (y : ℂ) (m_idx : ℕ) : Set Ω :=
  {f : Ω | m_idx < dyadK h N ∧ StepDonePred N V T c_next r_next y f m_idx ∧
    ∀ m' < m_idx, ¬ StepDonePred N V T c_next r_next y f m'}

lemma disj_StepDone (N : ℕ) (h : ℝ) (V T : Set ℂ) (c_next : ℂ) (r_next : ℝ) (y : ℂ) :
    Pairwise fun m₁ m₂ =>
      Disjoint (StepDone N h V T c_next r_next y m₁) (StepDone N h V T c_next r_next y m₂) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro f h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.2.2 m₁ hlt h1.2.1
  · exact h1.2.2 m₂ hgt h2.2.1

lemma stop_StepDone (N : ℕ) (h : ℝ) (V T : Set ℂ) (c_next : ℂ) (r_next : ℝ) (y : ℂ) (m_idx : ℕ) :
    stopMap2 (dyadT N m_idx) ⁻¹' StepDone N h V T c_next r_next y m_idx =
      StepDone N h V T c_next r_next y m_idx := by
  have hpred : ∀ f : Ω, ∀ m' ≤ m_idx,
      StepDonePred N V T c_next r_next y (stopMap2 (dyadT N m_idx) f) m' ↔
      StepDonePred N V T c_next r_next y f m' := by
    intro f m' hm'
    unfold StepDonePred
    have hXm' : X (stopMap2 (dyadT N m_idx) f) (dyadT N m' : ℝ) = X f (dyadT N m' : ℝ) :=
      X_stopMap2_of_le (dyadT N m_idx) f (dyadT_mono N hm')
    rw [hXm']
    refine and_congr_left fun _ => exists_congr fun s_idx => and_congr_right fun hs_le => ?_
    have hle_m : s_idx ≤ m_idx := hs_le.trans hm'
    have hXs : X (stopMap2 (dyadT N m_idx) f) (dyadT N s_idx : ℝ) = X f (dyadT N s_idx : ℝ) :=
      X_stopMap2_of_le (dyadT N m_idx) f (dyadT_mono N hle_m)
    rw [hXs]
    refine and_congr_left fun _ => forall_congr' fun s => imp_congr_right fun hs => ?_
    have hs_le_m : s ≤ (dyadT N m_idx : ℝ) := hs.2.trans (dyadT_mono N hle_m)
    rw [X_stopMap2_of_le (dyadT N m_idx) f hs_le_m]
  ext f
  simp only [Set.mem_preimage, StepDone, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr (hpred f m_idx le_rfl) ?_
  exact forall_congr' fun m' => imp_congr_right fun hm' => not_congr (hpred f m' hm'.le)

lemma measurableSet_prod_StepDonePred {N : ℕ} {V T : Set ℂ}
    (hV : IsOpen V) (hVne : Vᶜ.Nonempty) (hT : IsOpen T) (c_next : ℂ) (r_next : ℝ) (m' : ℕ) :
    MeasurableSet {p : ℂ × Ω | StepDonePred N V T c_next r_next p.1 p.2 m'} := by
  have heval : ∀ k : ℕ, Measurable (fun p : ℂ × Ω => p.1 + X p.2 (dyadT N k : ℝ)) := fun k =>
    measurable_fst.add ((measurable_X_eval _).comp measurable_snd)
  have heq : {p : ℂ × Ω | StepDonePred N V T c_next r_next p.1 p.2 m'} =
      (⋃ s_idx ∈ Finset.range (m' + 1),
        {p : ℂ × Ω | ∀ s ∈ Set.Icc (0 : ℝ) (dyadT N s_idx : ℝ), p.1 + X p.2 s ∈ V} ∩
        {p : ℂ × Ω | p.1 + X p.2 (dyadT N s_idx : ℝ) ∈ T}) ∩
      {p : ℂ × Ω | 2 * r_next < ‖p.1 + X p.2 (dyadT N m' : ℝ) - c_next‖} := by
    ext ⟨y, f⟩
    simp only [StepDonePred, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
      Finset.mem_range, Nat.lt_succ_iff, exists_prop]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biUnion _ fun s_idx _ => ?_
    exact (measurableSet_prod_stayIn_Icc hV hVne (dyadT N s_idx).coe_nonneg).inter
      (hT.measurableSet.preimage (heval s_idx))
  · exact measurableSet_lt measurable_const (((heval m').sub measurable_const).norm)

lemma measurableSet_prod_StepDone {N : ℕ} {h : ℝ} {V T : Set ℂ}
    (hV : IsOpen V) (hVne : Vᶜ.Nonempty) (hT : IsOpen T) (c_next : ℂ) (r_next : ℝ) (m_idx : ℕ) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ StepDone N h V T c_next r_next p.1 m_idx} := by
  have heq : {p : ℂ × Ω | p.2 ∈ StepDone N h V T c_next r_next p.1 m_idx} =
      {p : ℂ × Ω | m_idx < dyadK h N} ∩
      {p : ℂ × Ω | StepDonePred N V T c_next r_next p.1 p.2 m_idx} ∩
      ⋂ m' ∈ Finset.range m_idx, {p : ℂ × Ω | ¬ StepDonePred N V T c_next r_next p.1 p.2 m'} := by
    ext ⟨y, f⟩
    simp only [StepDone, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      and_assoc]
  rw [heq]
  refine ((MeasurableSet.const _).inter
    (measurableSet_prod_StepDonePred hV hVne hT c_next r_next m_idx)).inter ?_
  exact Finset.measurableSet_biInter _ fun m' _ =>
    (measurableSet_prod_StepDonePred hV hVne hT c_next r_next m').compl

lemma measurableSet_StepDone {N : ℕ} {h : ℝ} {V T : Set ℂ}
    (hV : IsOpen V) (hVne : Vᶜ.Nonempty) (hT : IsOpen T)
    (c_next : ℂ) (r_next : ℝ) (y : ℂ) (m_idx : ℕ) :
    MeasurableSet (StepDone N h V T c_next r_next y m_idx) := by
  have hf : Measurable (fun f : Ω => (y, f)) := measurable_const.prodMk measurable_id
  have h1 := (measurableSet_prod_StepDone (N := N) (h := h) hV hVne hT c_next r_next m_idx).preimage hf
  have heq : (fun f : Ω => (y, f)) ⁻¹' {p : ℂ × Ω | p.2 ∈ StepDone N h V T c_next r_next p.1 m_idx} =
      StepDone N h V T c_next r_next y m_idx := by ext f; rfl
  rwa [heq] at h1

lemma iUnion_StepDone_subset_HitTargetIn (N : ℕ) (h : ℝ) (V T : Set ℂ)
    (c_next : ℂ) (r_next : ℝ) (y : ℂ) :
    (⋃ m_idx : ℕ, StepDone N h V T c_next r_next y m_idx) ⊆ HitTargetIn V T y := by
  intro f hf
  obtain ⟨m_idx, hm⟩ := Set.mem_iUnion.mp hf
  obtain ⟨s_idx, _, hstay, hT⟩ := hm.2.1.1
  obtain ⟨q, hq_nn, hq_eq⟩ := dyadT_eq_rat N s_idx
  exact ⟨q, hq_nn, by rwa [hq_eq], by rwa [hq_eq]⟩

lemma exists_StepDone_le {N : ℕ} {h : ℝ} {V T : Set ℂ} {c_next : ℂ} {r_next : ℝ}
    {y : ℂ} {f : Ω} {m_cand : ℕ} (hmK : m_cand < dyadK h N)
    (hpred : StepDonePred N V T c_next r_next y f m_cand) :
    ∃ m_idx ≤ m_cand, f ∈ StepDone N h V T c_next r_next y m_idx := by
  classical
  have hex : ∃ m : ℕ, StepDonePred N V T c_next r_next y f m := ⟨m_cand, hpred⟩
  set m₀ : ℕ := Nat.find hex
  have hm₀_le : m₀ ≤ m_cand := Nat.find_min' hex hpred
  exact ⟨m₀, hm₀_le, hm₀_le.trans_lt hmK, Nat.find_spec hex, fun m' hm' => Nat.find_min hex hm'⟩

def InitExitN (N : ℕ) (h : ℝ) (c : ℂ) (r : ℝ) (z₀ : ℂ) (k_init : ℕ) : Set Ω :=
  {f : Ω | k_init < dyadK h N ∧ 2 * r < ‖z₀ + X f (dyadT N k_init : ℝ) - c‖ ∧
    ∀ k' < k_init, ¬ (2 * r < ‖z₀ + X f (dyadT N k' : ℝ) - c‖)}

lemma disj_InitExitN (N : ℕ) (h : ℝ) (c : ℂ) (r : ℝ) (z₀ : ℂ) :
    Pairwise fun k₁ k₂ => Disjoint (InitExitN N h c r z₀ k₁) (InitExitN N h c r z₀ k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro f h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.2.2 k₁ hlt h1.2.1
  · exact h1.2.2 k₂ hgt h2.2.1

lemma stop_InitExitN (N : ℕ) (h : ℝ) (c : ℂ) (r : ℝ) (z₀ : ℂ) (k_init : ℕ) :
    stopMap2 (dyadT N k_init) ⁻¹' InitExitN N h c r z₀ k_init =
      InitExitN N h c r z₀ k_init := by
  ext f
  simp only [Set.mem_preimage, InitExitN, Set.mem_ofPred_eq]
  rw [X_stopMap2_of_le (dyadT N k_init) f le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun k' => imp_congr_right fun hk' => ?_
  rw [X_stopMap2_of_le (dyadT N k_init) f (dyadT_mono N hk'.le)]

lemma measurableSet_prod_InitExitN (N : ℕ) (h : ℝ) (c : ℂ) (r : ℝ) (k_init : ℕ) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ InitExitN N h c r p.1 k_init} := by
  have hm_norm : ∀ k : ℕ, Measurable (fun p : ℂ × Ω => ‖p.1 + X p.2 (dyadT N k : ℝ) - c‖) := fun k =>
    ((measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).sub measurable_const).norm
  have heq : {p : ℂ × Ω | p.2 ∈ InitExitN N h c r p.1 k_init} =
      {p : ℂ × Ω | k_init < dyadK h N} ∩
      {p : ℂ × Ω | 2 * r < ‖p.1 + X p.2 (dyadT N k_init : ℝ) - c‖} ∩
      ⋂ k' ∈ Finset.range k_init, {p : ℂ × Ω | ¬ (2 * r < ‖p.1 + X p.2 (dyadT N k' : ℝ) - c‖)} := by
    ext ⟨z₀, f⟩
    simp only [InitExitN, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      and_assoc]
  rw [heq]
  refine ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (hm_norm k_init))).inter ?_
  exact Finset.measurableSet_biInter _ fun k' _ => (measurableSet_lt measurable_const (hm_norm k')).compl

lemma measurableSet_InitExitN (N : ℕ) (h : ℝ) (c : ℂ) (r : ℝ) (z₀ : ℂ) (k_init : ℕ) :
    MeasurableSet (InitExitN N h c r z₀ k_init) := by
  have hf : Measurable (fun f : Ω => (z₀, f)) := measurable_const.prodMk measurable_id
  have h1 := (measurableSet_prod_InitExitN N h c r k_init).preimage hf
  have heq : (fun f : Ω => (z₀, f)) ⁻¹' {p : ℂ × Ω | p.2 ∈ InitExitN N h c r p.1 k_init} =
      InitExitN N h c r z₀ k_init := by ext f; rfl
  rwa [heq] at h1

lemma exists_InitExitN_le {N : ℕ} {h : ℝ} {c : ℂ} {r : ℝ} {z₀ : ℂ} {f : Ω} {k_cand : ℕ}
    (hkK : k_cand < dyadK h N) (hout : 2 * r < ‖z₀ + X f (dyadT N k_cand : ℝ) - c‖) :
    ∃ k_init ≤ k_cand, f ∈ InitExitN N h c r z₀ k_init := by
  classical
  have hex : ∃ k : ℕ, 2 * r < ‖z₀ + X f (dyadT N k : ℝ) - c‖ := ⟨k_cand, hout⟩
  set k₀ : ℕ := Nat.find hex
  have hk₀_le : k₀ ≤ k_cand := Nat.find_min' hex hout
  exact ⟨k₀, hk₀_le, hk₀_le.trans_lt hkK, Nat.find_spec hex, fun k' hk' => Nat.find_min hex hk'⟩

/-- Recursive dyadic stopping-time chain starting from a point `w` already outside `B(c₀, 2 r₀)`. -/
def ChainFromN (N : ℕ) (h : ℝ) (V : Set ℂ) : List StepSpec → ℂ → Set Ω
  | [], _ => Set.univ
  | [s], w =>
    ⋃ n : ℕ, ⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
      {f : Ω | shiftMap2 (dyadT N k) f ∈ HitTargetIn V s.T (w + X f (dyadT N k : ℝ))}
  | s :: s_next :: rest, w =>
    ⋃ n : ℕ, ⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
      {f : Ω | ∃ m_idx : ℕ,
        shiftMap2 (dyadT N k) f ∈ StepDone N h V s.T s_next.c s_next.r (w + X f (dyadT N k : ℝ)) m_idx ∧
        shiftMap2 (dyadT N (k + m_idx)) f ∈
          ChainFromN N h V (s_next :: rest) (w + X f (dyadT N (k + m_idx) : ℝ))}

/-- Dyadic stopping-time chain from an arbitrary starting point `z₀ ∈ ℂ`, preceded by `InitExitN`. -/
def InitChainN (N : ℕ) (h : ℝ) (V : Set ℂ) : List StepSpec → ℂ → Set Ω
  | [], _ => Set.univ
  | s :: rest, z₀ =>
    ⋃ k_init : ℕ, InitExitN N h s.c s.r z₀ k_init ∩
      {f : Ω | shiftMap2 (dyadT N k_init) f ∈ ChainFromN N h V (s :: rest) (z₀ + X f (dyadT N k_init : ℝ))}

lemma measurableSet_prod_ChainFromN {N : ℕ} {h : ℝ} {V : Set ℂ}
    (hV : IsOpen V) (hVne : Vᶜ.Nonempty) :
    ∀ (steps : List StepSpec), (∀ s ∈ steps, IsOpen s.T) →
      MeasurableSet {p : ℂ × Ω | p.2 ∈ ChainFromN N h V steps p.1} := by
  intro steps
  induction steps with
  | nil =>
    intro _; exact MeasurableSet.univ
  | cons s rest ih =>
    intro hopen
    have hsT : IsOpen s.T := hopen s (List.mem_cons_self ..)
    cases rest with
    | nil =>
      have heq : {p : ℂ × Ω | p.2 ∈ ChainFromN N h V [s] p.1} =
          ⋃ n : ℕ, ⋃ k : ℕ,
            {p : ℂ × Ω | p.2 ∈ VisitN s.c s.r h N n p.1 k} ∩
            {p : ℂ × Ω | shiftMap2 (dyadT N k) p.2 ∈ HitTargetIn V s.T (p.1 + X p.2 (dyadT N k : ℝ))} := by
        ext ⟨w, f⟩
        simp only [ChainFromN, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      rw [heq]
      refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k =>
        (measurableSet_prod_visitN s.c s.r h N n k).inter ?_
      have hm_map : Measurable (fun p : ℂ × Ω => (p.1 + X p.2 (dyadT N k : ℝ), shiftMap2 (dyadT N k) p.2)) :=
        (measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).prodMk
          ((measurable_shiftMap2 _).comp measurable_snd)
      have hpre := (measurableSet_prod_HitTargetIn hV hVne hsT).preimage hm_map
      have heq_p : (fun p : ℂ × Ω => (p.1 + X p.2 (dyadT N k : ℝ), shiftMap2 (dyadT N k) p.2)) ⁻¹'
          {q : ℂ × Ω | q.2 ∈ HitTargetIn V s.T q.1} =
          {p : ℂ × Ω | shiftMap2 (dyadT N k) p.2 ∈ HitTargetIn V s.T (p.1 + X p.2 (dyadT N k : ℝ))} := by
        ext ⟨w, f⟩; rfl
      rwa [heq_p] at hpre
    | cons s_next tail =>
      have ih' := ih (fun t ht => hopen t (List.mem_cons_of_mem s ht))
      have heq : {p : ℂ × Ω | p.2 ∈ ChainFromN N h V (s :: s_next :: tail) p.1} =
          ⋃ n : ℕ, ⋃ k : ℕ,
            {p : ℂ × Ω | p.2 ∈ VisitN s.c s.r h N n p.1 k} ∩
            ⋃ m_idx : ℕ,
              {p : ℂ × Ω | shiftMap2 (dyadT N k) p.2 ∈
                  StepDone N h V s.T s_next.c s_next.r (p.1 + X p.2 (dyadT N k : ℝ)) m_idx} ∩
              {p : ℂ × Ω | shiftMap2 (dyadT N (k + m_idx)) p.2 ∈
                  ChainFromN N h V (s_next :: tail) (p.1 + X p.2 (dyadT N (k + m_idx) : ℝ))} := by
        ext ⟨w, f⟩
        simp only [ChainFromN, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      rw [heq]
      refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k =>
        (measurableSet_prod_visitN s.c s.r h N n k).inter (MeasurableSet.iUnion fun m_idx => ?_)
      have hm_k : Measurable (fun p : ℂ × Ω => (p.1 + X p.2 (dyadT N k : ℝ), shiftMap2 (dyadT N k) p.2)) :=
        (measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).prodMk
          ((measurable_shiftMap2 _).comp measurable_snd)
      have hm_km : Measurable (fun p : ℂ × Ω =>
          (p.1 + X p.2 (dyadT N (k + m_idx) : ℝ), shiftMap2 (dyadT N (k + m_idx)) p.2)) :=
        (measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).prodMk
          ((measurable_shiftMap2 _).comp measurable_snd)
      have hpre1 := (measurableSet_prod_StepDone (N := N) (h := h) hV hVne hsT s_next.c s_next.r m_idx).preimage hm_k
      have heq1 : (fun p : ℂ × Ω => (p.1 + X p.2 (dyadT N k : ℝ), shiftMap2 (dyadT N k) p.2)) ⁻¹'
          {q : ℂ × Ω | q.2 ∈ StepDone N h V s.T s_next.c s_next.r q.1 m_idx} =
          {p : ℂ × Ω | shiftMap2 (dyadT N k) p.2 ∈
            StepDone N h V s.T s_next.c s_next.r (p.1 + X p.2 (dyadT N k : ℝ)) m_idx} := by
        ext ⟨w, f⟩; rfl
      rw [heq1] at hpre1
      have hpre2 := ih'.preimage hm_km
      have heq2 : (fun p : ℂ × Ω => (p.1 + X p.2 (dyadT N (k + m_idx) : ℝ), shiftMap2 (dyadT N (k + m_idx)) p.2)) ⁻¹'
          {q : ℂ × Ω | q.2 ∈ ChainFromN N h V (s_next :: tail) q.1} =
          {p : ℂ × Ω | shiftMap2 (dyadT N (k + m_idx)) p.2 ∈
            ChainFromN N h V (s_next :: tail) (p.1 + X p.2 (dyadT N (k + m_idx) : ℝ))} := by
        ext ⟨w, f⟩; rfl
      rw [heq2] at hpre2
      exact hpre1.inter hpre2

lemma measurableSet_prod_InitChainN {N : ℕ} {h : ℝ} {V : Set ℂ}
    (hV : IsOpen V) (hVne : Vᶜ.Nonempty) (steps : List StepSpec)
    (hopen : ∀ s ∈ steps, IsOpen s.T) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ InitChainN N h V steps p.1} := by
  cases steps with
  | nil => exact MeasurableSet.univ
  | cons s rest =>
    have hm_ch := measurableSet_prod_ChainFromN (N := N) (h := h) hV hVne (s :: rest) hopen
    have heq : {p : ℂ × Ω | p.2 ∈ InitChainN N h V (s :: rest) p.1} =
        ⋃ k_init : ℕ,
          {p : ℂ × Ω | p.2 ∈ InitExitN N h s.c s.r p.1 k_init} ∩
          {p : ℂ × Ω | shiftMap2 (dyadT N k_init) p.2 ∈
            ChainFromN N h V (s :: rest) (p.1 + X p.2 (dyadT N k_init : ℝ))} := by
      ext ⟨z₀, f⟩
      simp only [InitChainN, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    rw [heq]
    refine MeasurableSet.iUnion fun k_init =>
      (measurableSet_prod_InitExitN N h s.c s.r k_init).inter ?_
    have hm_map : Measurable (fun p : ℂ × Ω =>
        (p.1 + X p.2 (dyadT N k_init : ℝ), shiftMap2 (dyadT N k_init) p.2)) :=
      (measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).prodMk
        ((measurable_shiftMap2 _).comp measurable_snd)
    have hpre := hm_ch.preimage hm_map
    have heq_p : (fun p : ℂ × Ω => (p.1 + X p.2 (dyadT N k_init : ℝ), shiftMap2 (dyadT N k_init) p.2)) ⁻¹'
        {q : ℂ × Ω | q.2 ∈ ChainFromN N h V (s :: rest) q.1} =
        {p : ℂ × Ω | shiftMap2 (dyadT N k_init) p.2 ∈
          ChainFromN N h V (s :: rest) (p.1 + X p.2 (dyadT N k_init : ℝ))} := by
      ext ⟨z₀, f⟩; rfl
    rwa [heq_p] at hpre

/-- Per-step upper bound factor: visit harmonic factor times exit probability bound. -/
def stepFactor (P : Measure F) (h : ℝ) (s : StepSpec) : ℝ≥0∞ :=
  ENNReal.ofReal (visitConst P * (1 + max 0 (Real.log (Real.sqrt h / s.r)))) * s.eBound

set_option maxHeartbeats 400000 in
/-- Inductive Strong Markov product bound for `ChainFromN`. -/
lemma prob_ChainFromN_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {N : ℕ} {h : ℝ} (hh : 0 < h)
    {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty) :
    ∀ (steps : List StepSpec) (hne : steps ≠ []),
      (∀ s ∈ steps, 0 < s.r ∧ IsOpen s.T ∧
        ∀ y ∈ Metric.ball s.c (s.r / 2), (P.prod P) (HitTargetIn V s.T y) ≤ s.eBound) →
      ∀ w : ℂ, 2 * (steps.head hne).r ≤ dist w (steps.head hne).c →
      (P.prod P) (ChainFromN N h V steps w) ≤ (steps.map (stepFactor P h)).prod := by
  let μ := P.prod P
  have hpre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  intro steps
  induction steps with
  | nil => intro hne; exact absurd rfl hne
  | cons s rest ih =>
    intro _ hspec w hwc
    have hs_spec := hspec s (List.mem_cons_self ..)
    obtain ⟨hsr, hsT, hseB⟩ := hs_spec
    have hwc_s : 2 * s.r ≤ dist w s.c := hwc
    cases rest with
    | nil =>
      -- Base case: single step `[s]`.
      have hsub : ChainFromN N h V [s] w =
          ⋃ n : ℕ, ⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
            {f : Ω | (stopMap2 (dyadT N k) f, shiftMap2 (dyadT N k) f) ∈
              {q : Ω × Ω | q.2 ∈ HitTargetIn V s.T (w + X q.1 (dyadT N k : ℝ))}} := by
        ext f
        simp only [ChainFromN, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine exists_congr fun n => exists_congr fun k => and_congr_right fun _ => ?_
        rw [X_stopMap2_of_le (dyadT N k) f le_rfl]
      rw [hsub]
      have hHm : ∀ k : ℕ, MeasurableSet
          {q : Ω × Ω | q.2 ∈ HitTargetIn V s.T (w + X q.1 (dyadT N k : ℝ))} := fun k => by
        have hm : Measurable (fun q : Ω × Ω => (w + X q.1 (dyadT N k : ℝ), q.2)) :=
          (measurable_const.add ((measurable_X_eval _).comp measurable_fst)).prodMk measurable_snd
        have h1 := (measurableSet_prod_HitTargetIn hV hVne hsT).preimage hm
        have heq_p : (fun q : Ω × Ω => (w + X q.1 (dyadT N k : ℝ), q.2)) ⁻¹'
            {p : ℂ × Ω | p.2 ∈ HitTargetIn V s.T p.1} =
            {q : Ω × Ω | q.2 ∈ HitTargetIn V s.T (w + X q.1 (dyadT N k : ℝ))} := by ext ⟨f1, f2⟩; rfl
        rwa [heq_p] at h1
      have hstep_n : ∀ n : ℕ,
          μ (⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
            {f : Ω | (stopMap2 (dyadT N k) f, shiftMap2 (dyadT N k) f) ∈
              {q : Ω × Ω | q.2 ∈ HitTargetIn V s.T (w + X q.1 (dyadT N k : ℝ))}}) ≤
          μ (⋃ k : ℕ, VisitN s.c s.r h N n w k) * s.eBound := by
        intro n
        rw [strongMarkov_nat_stop hpre (dyadT N) (VisitN s.c s.r h N n w)
          (measurableSet_visitN s.c s.r h N n w) (stop_visitN s.c s.r h N n w)
          (disj_visitN s.c s.r h N n w) _ hHm]
        have hle_k : ∀ k : ℕ,
            (∫⁻ f in VisitN s.c s.r h N n w k,
              μ {g : Ω | (stopMap2 (dyadT N k) f, g) ∈
                {q : Ω × Ω | q.2 ∈ HitTargetIn V s.T (w + X q.1 (dyadT N k : ℝ))}} ∂μ) ≤
            μ (VisitN s.c s.r h N n w k) * s.eBound := fun k => by
          calc (∫⁻ f in VisitN s.c s.r h N n w k,
                μ {g : Ω | g ∈ HitTargetIn V s.T (w + X (stopMap2 (dyadT N k) f) (dyadT N k : ℝ))} ∂μ)
              ≤ ∫⁻ _ in VisitN s.c s.r h N n w k, s.eBound ∂μ := by
                refine setLIntegral_mono' (measurableSet_visitN s.c s.r h N n w k) fun f hf => ?_
                rw [X_stopMap2_of_le (dyadT N k) f le_rfl]
                have hy_ball : w + X f (dyadT N k : ℝ) ∈ Metric.ball s.c (s.r / 2) := by
                  rw [Metric.mem_ball, dist_eq_norm]; exact hitIdx_mem_ball hf
                exact hseB _ hy_ball
            _ = s.eBound * μ (VisitN s.c s.r h N n w k) := setLIntegral_const _ _
            _ = μ (VisitN s.c s.r h N n w k) * s.eBound := mul_comm _ _
        calc ∑' k : ℕ, ∫⁻ f in VisitN s.c s.r h N n w k,
              μ {g : Ω | (stopMap2 (dyadT N k) f, g) ∈
                {q : Ω × Ω | q.2 ∈ HitTargetIn V s.T (w + X q.1 (dyadT N k : ℝ))}} ∂μ
            ≤ ∑' k : ℕ, μ (VisitN s.c s.r h N n w k) * s.eBound := ENNReal.tsum_le_tsum hle_k
          _ = (∑' k : ℕ, μ (VisitN s.c s.r h N n w k)) * s.eBound := ENNReal.tsum_mul_right
          _ = μ (⋃ k : ℕ, VisitN s.c s.r h N n w k) * s.eBound := by
              rw [measure_iUnion (disj_visitN s.c s.r h N n w) (measurableSet_visitN s.c s.r h N n w)]
      calc μ (⋃ n : ℕ, ⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
            {f : Ω | (stopMap2 (dyadT N k) f, shiftMap2 (dyadT N k) f) ∈
              {q : Ω × Ω | q.2 ∈ HitTargetIn V s.T (w + X q.1 (dyadT N k : ℝ))}})
          ≤ ∑' n : ℕ, μ (⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
            {f : Ω | (stopMap2 (dyadT N k) f, shiftMap2 (dyadT N k) f) ∈
              {q : Ω × Ω | q.2 ∈ HitTargetIn V s.T (w + X q.1 (dyadT N k : ℝ))}}) := measure_iUnion_le _
        _ ≤ ∑' n : ℕ, μ (⋃ k : ℕ, VisitN s.c s.r h N n w k) * s.eBound := ENNReal.tsum_le_tsum hstep_n
        _ = (∑' n : ℕ, μ (⋃ k : ℕ, VisitN s.c s.r h N n w k)) * s.eBound := ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal (visitConst P * (1 + max 0 (Real.log (Real.sqrt h / s.r)))) * s.eBound :=
            mul_le_mul_of_nonneg_right (sum_prob_visitN_le hB hsr hh hwc_s N) zero_le
        _ = ([s].map (stepFactor P h)).prod := by simp [stepFactor]
    | cons s_next tail =>
      -- Inductive step: `s :: s_next :: tail`.
      have hrest_spec : ∀ t ∈ s_next :: tail, 0 < t.r ∧ IsOpen t.T ∧
          ∀ y ∈ Metric.ball t.c (t.r / 2), μ (HitTargetIn V t.T y) ≤ t.eBound :=
        fun t ht => hspec t (List.mem_cons_of_mem s ht)
      have hrest_open : ∀ t ∈ s_next :: tail, IsOpen t.T := fun t ht => (hrest_spec t ht).2.1
      set B_tail : ℝ≥0∞ := ((s_next :: tail).map (stepFactor P h)).prod
      have hih : ∀ w' : ℂ, 2 * s_next.r ≤ dist w' s_next.c →
          μ (ChainFromN N h V (s_next :: tail) w') ≤ B_tail :=
        fun w' hw' => ih (List.cons_ne_nil _ _) hrest_spec w' hw'
      -- Step 2 (inner Strong Markov on `StepDone`): for every `y ∈ ball s.c (s.r / 2)`, bound the post-visit event!
      let AfterVisit : ℂ → Set Ω := fun y =>
        ⋃ m_idx : ℕ, StepDone N h V s.T s_next.c s_next.r y m_idx ∩
          {f' : Ω | shiftMap2 (dyadT N m_idx) f' ∈
            ChainFromN N h V (s_next :: tail) (y + X f' (dyadT N m_idx : ℝ))}
      have hAfter_bound : ∀ y ∈ Metric.ball s.c (s.r / 2), μ (AfterVisit y) ≤ s.eBound * B_tail := by
        intro y hy
        have heq_A : AfterVisit y =
            ⋃ m_idx : ℕ, StepDone N h V s.T s_next.c s_next.r y m_idx ∩
              {f' : Ω | (stopMap2 (dyadT N m_idx) f', shiftMap2 (dyadT N m_idx) f') ∈
                {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s_next :: tail) (y + X q.1 (dyadT N m_idx : ℝ))}} := by
          ext f'
          simp only [AfterVisit, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
          refine exists_congr fun m_idx => and_congr_right fun _ => ?_
          rw [X_stopMap2_of_le (dyadT N m_idx) f' le_rfl]
        have hHm2 : ∀ m_idx : ℕ, MeasurableSet
            {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s_next :: tail) (y + X q.1 (dyadT N m_idx : ℝ))} := fun m_idx => by
          have hm : Measurable (fun q : Ω × Ω => (y + X q.1 (dyadT N m_idx : ℝ), q.2)) :=
            (measurable_const.add ((measurable_X_eval _).comp measurable_fst)).prodMk measurable_snd
          have h1 := (measurableSet_prod_ChainFromN (N := N) (h := h) hV hVne (s_next :: tail) hrest_open).preimage hm
          have heq_p : (fun q : Ω × Ω => (y + X q.1 (dyadT N m_idx : ℝ), q.2)) ⁻¹'
              {p : ℂ × Ω | p.2 ∈ ChainFromN N h V (s_next :: tail) p.1} =
              {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s_next :: tail) (y + X q.1 (dyadT N m_idx : ℝ))} := by
            ext ⟨f1, f2⟩; rfl
          rwa [heq_p] at h1
        rw [heq_A, strongMarkov_nat_stop hpre (dyadT N) (StepDone N h V s.T s_next.c s_next.r y)
          (measurableSet_StepDone hV hVne hsT s_next.c s_next.r y)
          (stop_StepDone N h V s.T s_next.c s_next.r y)
          (disj_StepDone N h V s.T s_next.c s_next.r y) _ hHm2]
        have hle_m : ∀ m_idx : ℕ,
            (∫⁻ f' in StepDone N h V s.T s_next.c s_next.r y m_idx,
              μ {g : Ω | (stopMap2 (dyadT N m_idx) f', g) ∈
                {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s_next :: tail) (y + X q.1 (dyadT N m_idx : ℝ))}} ∂μ) ≤
            μ (StepDone N h V s.T s_next.c s_next.r y m_idx) * B_tail := fun m_idx => by
          calc (∫⁻ f' in StepDone N h V s.T s_next.c s_next.r y m_idx,
                μ {g : Ω | g ∈ ChainFromN N h V (s_next :: tail)
                  (y + X (stopMap2 (dyadT N m_idx) f') (dyadT N m_idx : ℝ))} ∂μ)
              ≤ ∫⁻ _ in StepDone N h V s.T s_next.c s_next.r y m_idx, B_tail ∂μ := by
                refine setLIntegral_mono' (measurableSet_StepDone hV hVne hsT s_next.c s_next.r y m_idx) fun f' hf' => ?_
                rw [X_stopMap2_of_le (dyadT N m_idx) f' le_rfl]
                have hw' : 2 * s_next.r ≤ dist (y + X f' (dyadT N m_idx : ℝ)) s_next.c := by
                  rw [dist_eq_norm]; exact hf'.2.1.2.le
                exact hih _ hw'
            _ = B_tail * μ (StepDone N h V s.T s_next.c s_next.r y m_idx) := setLIntegral_const _ _
            _ = μ (StepDone N h V s.T s_next.c s_next.r y m_idx) * B_tail := mul_comm _ _
        calc ∑' m_idx : ℕ, ∫⁻ f' in StepDone N h V s.T s_next.c s_next.r y m_idx,
              μ {g : Ω | (stopMap2 (dyadT N m_idx) f', g) ∈
                {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s_next :: tail) (y + X q.1 (dyadT N m_idx : ℝ))}} ∂μ
            ≤ ∑' m_idx : ℕ, μ (StepDone N h V s.T s_next.c s_next.r y m_idx) * B_tail :=
              ENNReal.tsum_le_tsum hle_m
          _ = (∑' m_idx : ℕ, μ (StepDone N h V s.T s_next.c s_next.r y m_idx)) * B_tail :=
              ENNReal.tsum_mul_right
          _ = μ (⋃ m_idx : ℕ, StepDone N h V s.T s_next.c s_next.r y m_idx) * B_tail := by
              rw [measure_iUnion (disj_StepDone N h V s.T s_next.c s_next.r y)
                (measurableSet_StepDone hV hVne hsT s_next.c s_next.r y)]
          _ ≤ μ (HitTargetIn V s.T y) * B_tail :=
              mul_le_mul_of_nonneg_right (measure_mono (iUnion_StepDone_subset_HitTargetIn ..)) zero_le
          _ ≤ s.eBound * B_tail := mul_le_mul_of_nonneg_right (hseB y hy) zero_le
      -- Step 1 (outer Strong Markov on `VisitN`):
      have hm_After : MeasurableSet {p : ℂ × Ω | p.2 ∈ AfterVisit p.1} := by
        have heq : {p : ℂ × Ω | p.2 ∈ AfterVisit p.1} =
            ⋃ m_idx : ℕ,
              {p : ℂ × Ω | p.2 ∈ StepDone N h V s.T s_next.c s_next.r p.1 m_idx} ∩
              {p : ℂ × Ω | shiftMap2 (dyadT N m_idx) p.2 ∈
                ChainFromN N h V (s_next :: tail) (p.1 + X p.2 (dyadT N m_idx : ℝ))} := by
          ext ⟨y, f'⟩
          simp only [AfterVisit, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        rw [heq]
        refine MeasurableSet.iUnion fun m_idx =>
          (measurableSet_prod_StepDone hV hVne hsT s_next.c s_next.r m_idx).inter ?_
        have hm : Measurable (fun p : ℂ × Ω =>
            (p.1 + X p.2 (dyadT N m_idx : ℝ), shiftMap2 (dyadT N m_idx) p.2)) :=
          (measurable_fst.add ((measurable_X_eval _).comp measurable_snd)).prodMk
            ((measurable_shiftMap2 _).comp measurable_snd)
        have h1 := (measurableSet_prod_ChainFromN (N := N) (h := h) hV hVne (s_next :: tail) hrest_open).preimage hm
        have heq_p : (fun p : ℂ × Ω => (p.1 + X p.2 (dyadT N m_idx : ℝ), shiftMap2 (dyadT N m_idx) p.2)) ⁻¹'
            {q : ℂ × Ω | q.2 ∈ ChainFromN N h V (s_next :: tail) q.1} =
            {p : ℂ × Ω | shiftMap2 (dyadT N m_idx) p.2 ∈
              ChainFromN N h V (s_next :: tail) (p.1 + X p.2 (dyadT N m_idx : ℝ))} := by
          ext ⟨y, f'⟩; rfl
        rwa [heq_p] at h1
      have hsub : ChainFromN N h V (s :: s_next :: tail) w =
          ⋃ n : ℕ, ⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
            {f : Ω | (stopMap2 (dyadT N k) f, shiftMap2 (dyadT N k) f) ∈
              {q : Ω × Ω | q.2 ∈ AfterVisit (w + X q.1 (dyadT N k : ℝ))}} := by
        ext f
        simp only [ChainFromN, AfterVisit, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine exists_congr fun n => exists_congr fun k => and_congr_right fun _ => ?_
        rw [X_stopMap2_of_le (dyadT N k) f le_rfl]
        refine exists_congr fun m_idx => and_congr_right fun _ => ?_
        have hsh : shiftMap2 (dyadT N m_idx) (shiftMap2 (dyadT N k) f) =
            shiftMap2 (dyadT N (k + m_idx)) f := by
          rw [shiftMap2_shiftMap2, dyadT_add]
        have hpos_eq : w + X f (dyadT N k : ℝ) + X (shiftMap2 (dyadT N k) f) (dyadT N m_idx : ℝ) =
            w + X f (dyadT N (k + m_idx) : ℝ) := by
          rw [X_shiftMap2 (dyadT N k) f (dyadT N m_idx).coe_nonneg]
          have hadd : (dyadT N k : ℝ) + (dyadT N m_idx : ℝ) = (dyadT N (k + m_idx) : ℝ) := by
            rw [← NNReal.coe_add, dyadT_add]
          rw [hadd]; ring
        rw [hsh, hpos_eq]
      rw [hsub]
      have hHm1 : ∀ k : ℕ, MeasurableSet
          {q : Ω × Ω | q.2 ∈ AfterVisit (w + X q.1 (dyadT N k : ℝ))} := fun k => by
        have hm : Measurable (fun q : Ω × Ω => (w + X q.1 (dyadT N k : ℝ), q.2)) :=
          (measurable_const.add ((measurable_X_eval _).comp measurable_fst)).prodMk measurable_snd
        have h1 := hm_After.preimage hm
        have heq_p : (fun q : Ω × Ω => (w + X q.1 (dyadT N k : ℝ), q.2)) ⁻¹'
            {p : ℂ × Ω | p.2 ∈ AfterVisit p.1} =
            {q : Ω × Ω | q.2 ∈ AfterVisit (w + X q.1 (dyadT N k : ℝ))} := by
          ext ⟨f1, f2⟩; rfl
        rwa [heq_p] at h1
      have hstep_n : ∀ n : ℕ,
          μ (⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
            {f : Ω | (stopMap2 (dyadT N k) f, shiftMap2 (dyadT N k) f) ∈
              {q : Ω × Ω | q.2 ∈ AfterVisit (w + X q.1 (dyadT N k : ℝ))}}) ≤
          μ (⋃ k : ℕ, VisitN s.c s.r h N n w k) * (s.eBound * B_tail) := by
        intro n
        rw [strongMarkov_nat_stop hpre (dyadT N) (VisitN s.c s.r h N n w)
          (measurableSet_visitN s.c s.r h N n w) (stop_visitN s.c s.r h N n w)
          (disj_visitN s.c s.r h N n w) _ hHm1]
        have hle_k : ∀ k : ℕ,
            (∫⁻ f in VisitN s.c s.r h N n w k,
              μ {g : Ω | (stopMap2 (dyadT N k) f, g) ∈
                {q : Ω × Ω | q.2 ∈ AfterVisit (w + X q.1 (dyadT N k : ℝ))}} ∂μ) ≤
            μ (VisitN s.c s.r h N n w k) * (s.eBound * B_tail) := fun k => by
          calc (∫⁻ f in VisitN s.c s.r h N n w k,
                μ {g : Ω | g ∈ AfterVisit (w + X (stopMap2 (dyadT N k) f) (dyadT N k : ℝ))} ∂μ)
              ≤ ∫⁻ _ in VisitN s.c s.r h N n w k, (s.eBound * B_tail) ∂μ := by
                refine setLIntegral_mono' (measurableSet_visitN s.c s.r h N n w k) fun f hf => ?_
                rw [X_stopMap2_of_le (dyadT N k) f le_rfl]
                have hy_ball : w + X f (dyadT N k : ℝ) ∈ Metric.ball s.c (s.r / 2) := by
                  rw [Metric.mem_ball, dist_eq_norm]; exact hitIdx_mem_ball hf
                exact hAfter_bound _ hy_ball
            _ = (s.eBound * B_tail) * μ (VisitN s.c s.r h N n w k) := setLIntegral_const _ _
            _ = μ (VisitN s.c s.r h N n w k) * (s.eBound * B_tail) := mul_comm _ _
        calc ∑' k : ℕ, ∫⁻ f in VisitN s.c s.r h N n w k,
              μ {g : Ω | (stopMap2 (dyadT N k) f, g) ∈
                {q : Ω × Ω | q.2 ∈ AfterVisit (w + X q.1 (dyadT N k : ℝ))}} ∂μ
            ≤ ∑' k : ℕ, μ (VisitN s.c s.r h N n w k) * (s.eBound * B_tail) :=
              ENNReal.tsum_le_tsum hle_k
          _ = (∑' k : ℕ, μ (VisitN s.c s.r h N n w k)) * (s.eBound * B_tail) :=
              ENNReal.tsum_mul_right
          _ = μ (⋃ k : ℕ, VisitN s.c s.r h N n w k) * (s.eBound * B_tail) := by
              rw [measure_iUnion (disj_visitN s.c s.r h N n w) (measurableSet_visitN s.c s.r h N n w)]
      calc μ (⋃ n : ℕ, ⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
            {f : Ω | (stopMap2 (dyadT N k) f, shiftMap2 (dyadT N k) f) ∈
              {q : Ω × Ω | q.2 ∈ AfterVisit (w + X q.1 (dyadT N k : ℝ))}})
          ≤ ∑' n : ℕ, μ (⋃ k : ℕ, VisitN s.c s.r h N n w k ∩
            {f : Ω | (stopMap2 (dyadT N k) f, shiftMap2 (dyadT N k) f) ∈
              {q : Ω × Ω | q.2 ∈ AfterVisit (w + X q.1 (dyadT N k : ℝ))}}) := measure_iUnion_le _
        _ ≤ ∑' n : ℕ, μ (⋃ k : ℕ, VisitN s.c s.r h N n w k) * (s.eBound * B_tail) :=
            ENNReal.tsum_le_tsum hstep_n
        _ = (∑' n : ℕ, μ (⋃ k : ℕ, VisitN s.c s.r h N n w k)) * (s.eBound * B_tail) :=
            ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal (visitConst P * (1 + max 0 (Real.log (Real.sqrt h / s.r)))) *
              (s.eBound * B_tail) :=
            mul_le_mul_of_nonneg_right (sum_prob_visitN_le hB hsr hh hwc_s N) zero_le
        _ = ((s :: s_next :: tail).map (stepFactor P h)).prod := by
            simp only [List.map_cons, List.prod_cons, stepFactor, B_tail, mul_assoc]

/-- Uniform Strong Markov product bound for `InitChainN`, valid for EVERY `z₀ ∈ ℂ`! -/
lemma prob_InitChainN_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {N : ℕ} {h : ℝ} (hh : 0 < h)
    {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {steps : List StepSpec} (hne : steps ≠ [])
    (hspec : ∀ s ∈ steps, 0 < s.r ∧ IsOpen s.T ∧
      ∀ y ∈ Metric.ball s.c (s.r / 2), (P.prod P) (HitTargetIn V s.T y) ≤ s.eBound)
    (z₀ : ℂ) :
    (P.prod P) (InitChainN N h V steps z₀) ≤ (steps.map (stepFactor P h)).prod := by
  let μ := P.prod P
  have hpre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  cases steps with
  | nil => exact absurd rfl hne
  | cons s rest =>
    set B_all : ℝ≥0∞ := ((s :: rest).map (stepFactor P h)).prod
    have hopen : ∀ t ∈ s :: rest, IsOpen t.T := fun t ht => (hspec t ht).2.1
    have heq : InitChainN N h V (s :: rest) z₀ =
        ⋃ k_init : ℕ, InitExitN N h s.c s.r z₀ k_init ∩
          {f : Ω | (stopMap2 (dyadT N k_init) f, shiftMap2 (dyadT N k_init) f) ∈
            {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s :: rest) (z₀ + X q.1 (dyadT N k_init : ℝ))}} := by
      ext f
      simp only [InitChainN, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine exists_congr fun k_init => and_congr_right fun _ => ?_
      rw [X_stopMap2_of_le (dyadT N k_init) f le_rfl]
    have hHm : ∀ k_init : ℕ, MeasurableSet
        {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s :: rest) (z₀ + X q.1 (dyadT N k_init : ℝ))} := fun k_init => by
      have hm : Measurable (fun q : Ω × Ω => (z₀ + X q.1 (dyadT N k_init : ℝ), q.2)) :=
        (measurable_const.add ((measurable_X_eval _).comp measurable_fst)).prodMk measurable_snd
      have h1 := (measurableSet_prod_ChainFromN (N := N) (h := h) hV hVne (s :: rest) hopen).preimage hm
      have heq_p : (fun q : Ω × Ω => (z₀ + X q.1 (dyadT N k_init : ℝ), q.2)) ⁻¹'
          {p : ℂ × Ω | p.2 ∈ ChainFromN N h V (s :: rest) p.1} =
          {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s :: rest) (z₀ + X q.1 (dyadT N k_init : ℝ))} := by
        ext ⟨f1, f2⟩; rfl
      rwa [heq_p] at h1
    rw [heq, strongMarkov_nat_stop hpre (dyadT N) (InitExitN N h s.c s.r z₀)
      (measurableSet_InitExitN N h s.c s.r z₀) (stop_InitExitN N h s.c s.r z₀)
      (disj_InitExitN N h s.c s.r z₀) _ hHm]
    have hle_k : ∀ k_init : ℕ,
        (∫⁻ f in InitExitN N h s.c s.r z₀ k_init,
          μ {g : Ω | (stopMap2 (dyadT N k_init) f, g) ∈
            {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s :: rest) (z₀ + X q.1 (dyadT N k_init : ℝ))}} ∂μ) ≤
        μ (InitExitN N h s.c s.r z₀ k_init) * B_all := fun k_init => by
      calc (∫⁻ f in InitExitN N h s.c s.r z₀ k_init,
            μ {g : Ω | g ∈ ChainFromN N h V (s :: rest)
              (z₀ + X (stopMap2 (dyadT N k_init) f) (dyadT N k_init : ℝ))} ∂μ)
          ≤ ∫⁻ _ in InitExitN N h s.c s.r z₀ k_init, B_all ∂μ := by
            refine setLIntegral_mono' (measurableSet_InitExitN N h s.c s.r z₀ k_init) fun f hf => ?_
            rw [X_stopMap2_of_le (dyadT N k_init) f le_rfl]
            have hw : 2 * s.r ≤ dist (z₀ + X f (dyadT N k_init : ℝ)) s.c := by
              rw [dist_eq_norm]; exact hf.2.1.le
            exact prob_ChainFromN_le hB hh hV hVne (s :: rest) (List.cons_ne_nil _ _) hspec _ hw
        _ = B_all * μ (InitExitN N h s.c s.r z₀ k_init) := setLIntegral_const _ _
        _ = μ (InitExitN N h s.c s.r z₀ k_init) * B_all := mul_comm _ _
    calc ∑' k_init : ℕ, ∫⁻ f in InitExitN N h s.c s.r z₀ k_init,
          μ {g : Ω | (stopMap2 (dyadT N k_init) f, g) ∈
            {q : Ω × Ω | q.2 ∈ ChainFromN N h V (s :: rest) (z₀ + X q.1 (dyadT N k_init : ℝ))}} ∂μ
        ≤ ∑' k_init : ℕ, μ (InitExitN N h s.c s.r z₀ k_init) * B_all := ENNReal.tsum_le_tsum hle_k
      _ = (∑' k_init : ℕ, μ (InitExitN N h s.c s.r z₀ k_init)) * B_all := ENNReal.tsum_mul_right
      _ = μ (⋃ k_init : ℕ, InitExitN N h s.c s.r z₀ k_init) * B_all := by
          rw [measure_iUnion (disj_InitExitN N h s.c s.r z₀) (measurableSet_InitExitN N h s.c s.r z₀)]
      _ ≤ 1 * B_all := mul_le_mul_of_nonneg_right prob_le_one zero_le
      _ = B_all := one_mul _

/-! ### Part 3: Pathwise Inclusion into Eventually-All Dyadic Scales -/

/-- Helper: given discrete dyadic triples `(k_out, k_1, k_2)` for a list of steps and `k_prev ≤ k_out 0`,
the shifted path lies in `ChainFromN`. -/
lemma path_mem_ChainFromN {N : ℕ} {h : ℝ} (hh : 0 < h) {V : Set ℂ} {z₀ : ℂ} {f : Ω} :
    ∀ (steps : List StepSpec) (k_out k_1 k_2 : Fin steps.length → ℕ),
      (hne : steps ≠ []) →
      (∀ i : Fin steps.length, k_out i < k_1 i ∧ k_1 i < k_2 i ∧ k_2 i < dyadK h N) →
      (∀ i j : Fin steps.length, i < j → k_2 i < k_out j) →
      (∀ i : Fin steps.length,
        2 * (steps.get i).r < ‖z₀ + X f (dyadT N (k_out i) : ℝ) - (steps.get i).c‖ ∧
        ‖z₀ + X f (dyadT N (k_1 i) : ℝ) - (steps.get i).c‖ < (steps.get i).r / 2 ∧
        (∀ t ∈ Set.Icc (dyadT N (k_out i) : ℝ) (dyadT N (k_2 i) : ℝ), z₀ + X f t ∈ V) ∧
        z₀ + X f (dyadT N (k_2 i) : ℝ) ∈ (steps.get i).T) →
      ∀ k_prev : ℕ, k_prev ≤ k_out ⟨0, List.length_pos_of_ne_nil hne⟩ →
      shiftMap2 (dyadT N k_prev) f ∈ ChainFromN N h V steps (z₀ + X f (dyadT N k_prev : ℝ)) := by
  intro steps
  induction steps with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons s rest ih =>
    intro k_out k_1 k_2 _ hk_ord hsep hpath k_prev hk_prev
    set i0 : Fin (s :: rest).length := ⟨0, Nat.zero_lt_succ _⟩
    have h0_ord := hk_ord i0
    have h0_path := hpath i0
    set f' : Ω := shiftMap2 (dyadT N k_prev) f
    set w' : ℂ := z₀ + X f (dyadT N k_prev : ℝ)
    have hshift_eval : ∀ d : ℕ, w' + X f' (dyadT N d : ℝ) = z₀ + X f (dyadT N (k_prev + d) : ℝ) := fun d => by
      dsimp only [w', f']
      rw [X_shiftMap2 (dyadT N k_prev) f (dyadT N d).coe_nonneg]
      have hadd : (dyadT N k_prev : ℝ) + (dyadT N d : ℝ) = (dyadT N (k_prev + d) : ℝ) := by
        rw [← NNReal.coe_add, dyadT_add]
      rw [hadd]; ring
    set ka : ℕ := k_out i0 - k_prev
    set k1' : ℕ := k_1 i0 - k_prev
    have hka_add : k_prev + ka = k_out i0 := Nat.add_sub_of_le hk_prev
    have hk1_add : k_prev + k1' = k_1 i0 := Nat.add_sub_of_le (hk_prev.trans h0_ord.1.le)
    have hka_lt_k1' : ka < k1' := by omega
    have hk1'_K : k1' < dyadK h N := by omega
    have hka_out : 2 * s.r < ‖w' + X f' (dyadT N ka : ℝ) - s.c‖ := by
      rw [hshift_eval ka, hka_add]; exact h0_path.1
    have hk1'_in : ‖w' + X f' (dyadT N k1' : ℝ) - s.c‖ < s.r / 2 := by
      rw [hshift_eval k1', hk1_add]; exact h0_path.2.1
    obtain ⟨n, k, hka_lt_k, hk_le_k1', hf'_vis⟩ :=
      exists_visitN_between hh hka_lt_k1' hk1'_K hka_out hk1'_in
    set k_hit : ℕ := k_prev + k
    have hkout_lt_hit : k_out i0 < k_hit := by omega
    have hhit_le_k1 : k_hit ≤ k_1 i0 := by omega
    have hhit_lt_k2 : k_hit < k_2 i0 := hhit_le_k1.trans_lt h0_ord.2.1
    cases rest with
    | nil =>
      simp only [ChainFromN, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨n, k, hf'_vis, ?_⟩
      set d2 : ℕ := k_2 i0 - k_hit
      have hd2_add : k_hit + d2 = k_2 i0 := Nat.add_sub_of_le hhit_lt_k2.le
      obtain ⟨q, hq_nn, hq_eq⟩ := dyadT_eq_rat N d2
      refine ⟨q, hq_nn, ?_, ?_⟩
      · intro u hu
        rw [hshift_eval k, shiftMap2_shiftMap2, dyadT_add, X_shiftMap2 (dyadT N k_hit) f hu.1]
        have hadd : z₀ + X f (dyadT N k_hit : ℝ) + (X f ((dyadT N k_hit : ℝ) + u) - X f (dyadT N k_hit : ℝ)) =
            z₀ + X f ((dyadT N k_hit : ℝ) + u) := by ring
        rw [hadd]
        refine h0_path.2.2.1 ((dyadT N k_hit : ℝ) + u) ⟨?_, ?_⟩
        · linarith [dyadT_mono N hkout_lt_hit.le, hu.1]
        · have hle_d2 : (dyadT N k_hit : ℝ) + u ≤ (dyadT N k_hit : ℝ) + (dyadT N d2 : ℝ) := by
            linarith [hu.2, hq_eq]
          have hsum_d2 : (dyadT N k_hit : ℝ) + (dyadT N d2 : ℝ) = (dyadT N (k_2 i0) : ℝ) := by
            rw [← NNReal.coe_add, dyadT_add, hd2_add]
          linarith
      · rw [hshift_eval k, shiftMap2_shiftMap2, dyadT_add, X_shiftMap2 (dyadT N k_hit) f hq_nn]
        have hsum_d2 : (dyadT N k_hit : ℝ) + (q : ℝ) = (dyadT N (k_2 i0) : ℝ) := by
          rw [hq_eq, ← NNReal.coe_add, dyadT_add, hd2_add]
        have hadd : z₀ + X f (dyadT N k_hit : ℝ) + (X f ((dyadT N k_hit : ℝ) + (q : ℝ)) - X f (dyadT N k_hit : ℝ)) =
            z₀ + X f (dyadT N (k_2 i0) : ℝ) := by rw [hsum_d2]; ring
        rw [hadd]; exact h0_path.2.2.2
    | cons s_next tail =>
      simp only [ChainFromN, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨n, k, hf'_vis, ?_⟩
      set i1 : Fin (s :: s_next :: tail).length := ⟨1, by simp⟩
      have hk2_lt_out1 : k_2 i0 < k_out i1 := hsep i0 i1 (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      set m_cand : ℕ := k_out i1 - k_hit
      set s_cand : ℕ := k_2 i0 - k_hit
      have hsc_le_mc : s_cand ≤ m_cand := by omega
      have hmc_K : m_cand < dyadK h N := by
        have h1 := (hk_ord i1).1.trans ((hk_ord i1).2.1.trans (hk_ord i1).2.2)
        omega
      have hhit_add_sc : k_hit + s_cand = k_2 i0 := Nat.add_sub_of_le hhit_lt_k2.le
      have hhit_add_mc : k_hit + m_cand = k_out i1 := Nat.add_sub_of_le (hhit_lt_k2.trans hk2_lt_out1).le
      have hpred : StepDonePred N V s.T s_next.c s_next.r
          (w' + X f' (dyadT N k : ℝ)) (shiftMap2 (dyadT N k) f') m_cand := by
        have hsh_eq : ∀ u : ℝ, 0 ≤ u →
            (w' + X f' (dyadT N k : ℝ)) + X (shiftMap2 (dyadT N k) f') u =
              z₀ + X f ((dyadT N k_hit : ℝ) + u) := fun u hu => by
          rw [hshift_eval k, shiftMap2_shiftMap2, dyadT_add, X_shiftMap2 (dyadT N k_hit) f hu]
          ring
        refine ⟨⟨s_cand, hsc_le_mc, ?_, ?_⟩, ?_⟩
        · intro u hu
          rw [hsh_eq u hu.1]
          refine h0_path.2.2.1 ((dyadT N k_hit : ℝ) + u) ⟨?_, ?_⟩
          · linarith [dyadT_mono N hkout_lt_hit.le, hu.1]
          · have hsum_sc : (dyadT N k_hit : ℝ) + (dyadT N s_cand : ℝ) = (dyadT N (k_2 i0) : ℝ) := by
              rw [← NNReal.coe_add, dyadT_add, hhit_add_sc]
            linarith [hu.2]
        · rw [hsh_eq _ (dyadT N s_cand).coe_nonneg]
          have hsum_sc : (dyadT N k_hit : ℝ) + (dyadT N s_cand : ℝ) = (dyadT N (k_2 i0) : ℝ) := by
            rw [← NNReal.coe_add, dyadT_add, hhit_add_sc]
          rw [hsum_sc]; exact h0_path.2.2.2
        · rw [hsh_eq _ (dyadT N m_cand).coe_nonneg]
          have hsum_mc : (dyadT N k_hit : ℝ) + (dyadT N m_cand : ℝ) = (dyadT N (k_out i1) : ℝ) := by
            rw [← NNReal.coe_add, dyadT_add, hhit_add_mc]
          rw [hsum_mc]
          exact (hpath i1).1
      obtain ⟨m_idx, hm_le_mc, hSD⟩ := exists_StepDone_le hmc_K hpred
      refine ⟨m_idx, hSD, ?_⟩
      have hsh_km : shiftMap2 (dyadT N (k + m_idx)) f' =
          shiftMap2 (dyadT N (k_hit + m_idx)) f := by
        dsimp only [f', k_hit]
        rw [shiftMap2_shiftMap2, dyadT_add, Nat.add_assoc]
      have hpos_km : w' + X f' (dyadT N (k + m_idx) : ℝ) =
          z₀ + X f (dyadT N (k_hit + m_idx) : ℝ) := by
        rw [hshift_eval (k + m_idx)]
        have hadd : k_prev + (k + m_idx) = k_hit + m_idx := by dsimp only [k_hit]; omega
        rw [hadd]
      rw [hsh_km, hpos_km]
      refine ih (fun i => k_out i.succ) (fun i => k_1 i.succ) (fun i => k_2 i.succ)
        (List.cons_ne_nil _ _)
        (fun i => hk_ord i.succ)
        (fun i j hij => hsep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
        (fun i => hpath i.succ)
        (k_hit + m_idx) ?_
      change k_hit + m_idx ≤ k_out i1
      omega

/-- Continuous-time excursion chain implies eventual membership in `InitChainN N` for all `N ≥ N₀`. -/
lemma path_mem_eventually_InitChainN {h : ℝ} (hh : 0 < h) {V : Set ℂ} {z₀ : ℂ} {f : Ω}
    {m : ℕ} (hm1 : 1 ≤ m)
    {steps : List StepSpec} (hlen : steps.length = m)
    {a t₁ t₂ b : Fin m → ℝ}
    (htimes : ∀ i, 0 < a i ∧ a i < t₁ i ∧ t₁ i < t₂ i ∧ t₂ i < b i ∧ b i < h)
    (hVspec : ∀ i, z₀ + X f (a i) ∉ V ∧ z₀ + X f (b i) ∉ V ∧
      Set.MapsTo (fun t => z₀ + X f t) (Set.Ioo (a i) (b i)) V)
    (hord : ∀ i j, i < j → b i ≤ a j)
    (hsteps : ∀ i : Fin m,
      let s := steps.get (i.cast hlen.symm)
      s.r = Metric.infDist s.c Vᶜ / 10 ∧ 0 < s.r ∧ IsOpen s.T ∧
      z₀ + X f (t₁ i) ∈ Metric.ball s.c (s.r / 4) ∧
      z₀ + X f (t₂ i) ∈ s.T) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, f ∈ InitChainN N h V steps z₀ := by
  classical
  have hcont : Continuous (fun t : ℝ => z₀ + X f t) := continuous_const.add (continuous_X f)
  -- For each step `i`, pick three disjoint open sub-intervals inside `(a i, b i)`.
  have hintv : ∀ i : Fin m, ∃ (ε_a ε_1 ε_2 : ℝ),
      0 < ε_a ∧ 0 < ε_1 ∧ 0 < ε_2 ∧
      a i + ε_a < t₁ i - ε_1 ∧ t₁ i + ε_1 < t₂ i - ε_2 ∧ t₂ i + ε_2 < b i ∧
      (∀ t ∈ Set.Ioo (a i) (a i + ε_a),
        2 * (steps.get (i.cast hlen.symm)).r < ‖z₀ + X f t - (steps.get (i.cast hlen.symm)).c‖) ∧
      (∀ t ∈ Set.Ioo (t₁ i - ε_1) (t₁ i + ε_1),
        ‖z₀ + X f t - (steps.get (i.cast hlen.symm)).c‖ < (steps.get (i.cast hlen.symm)).r / 2) ∧
      (∀ t ∈ Set.Ioo (t₂ i - ε_2) (t₂ i + ε_2),
        z₀ + X f t ∈ (steps.get (i.cast hlen.symm)).T) := by
    intro i
    set s := steps.get (i.cast hlen.symm)
    obtain ⟨hsr_eq, hsr_pos, hsT_open, ht1_ball, ht2_T⟩ := hsteps i
    have ha_out : 2 * s.r < ‖z₀ + X f (a i) - s.c‖ := by
      have hle : Metric.infDist s.c Vᶜ ≤ dist s.c (z₀ + X f (a i)) :=
        Metric.infDist_le_dist_of_mem (hVspec i).1
      rw [dist_comm, dist_eq_norm] at hle
      linarith
    have hcont_dist : Continuous (fun t : ℝ => ‖z₀ + X f t - s.c‖) :=
      (hcont.sub continuous_const).norm
    obtain ⟨δ_a, hδ_a, hba⟩ := Metric.eventually_nhds_iff.mp
      (hcont_dist.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds ha_out))
    have ht1_lt : ‖z₀ + X f (t₁ i) - s.c‖ < s.r / 2 := by
      rw [Metric.mem_ball, dist_eq_norm] at ht1_ball; linarith
    obtain ⟨δ_1, hδ_1, hb1⟩ := Metric.eventually_nhds_iff.mp
      (hcont_dist.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds ht1_lt))
    obtain ⟨δ_2, hδ_2, hb2⟩ := Metric.eventually_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (hsT_open.mem_nhds ht2_T))
    have hti := htimes i
    set gap : ℝ := min ((t₁ i - a i) / 4) (min ((t₂ i - t₁ i) / 4) ((b i - t₂ i) / 4))
    have hgap_pos : 0 < gap := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    set ε_a : ℝ := min δ_a gap
    set ε_1 : ℝ := min δ_1 gap
    set ε_2 : ℝ := min δ_2 gap
    have hε_a : 0 < ε_a := lt_min hδ_a hgap_pos
    have hε_1 : 0 < ε_1 := lt_min hδ_1 hgap_pos
    have hε_2 : 0 < ε_2 := lt_min hδ_2 hgap_pos
    have hgap1 : gap ≤ (t₁ i - a i) / 4 := min_le_left _ _
    have hgap2 : gap ≤ (t₂ i - t₁ i) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hgap3 : gap ≤ (b i - t₂ i) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ε_a, ε_1, ε_2, hε_a, hε_1, hε_2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_right δ_a gap, min_le_right δ_1 gap]
    · linarith [min_le_right δ_1 gap, min_le_right δ_2 gap]
    · linarith [min_le_right δ_2 gap]
    · intro t ht
      refine hba ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, hδ_a], by linarith [ht.2, min_le_left δ_a gap]⟩
    · intro t ht
      refine hb1 ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_left δ_1 gap], by linarith [ht.2, min_le_left δ_1 gap]⟩
    · intro t ht
      refine hb2 ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_left δ_2 gap], by linarith [ht.2, min_le_left δ_2 gap]⟩
  choose ε_a ε_1 ε_2 hε_a hε_1 hε_2 hgap_a1 hgap_12 hgap_2b hI_a hI_1 hI_2 using hintv
  -- Pick `N₀` so `2^{-N₀} < min_i min(ε_a i, 2 ε_1 i, 2 ε_2 i)`.
  have hfin_pos : ∃ η : ℝ, 0 < η ∧ ∀ i : Fin m, η ≤ ε_a i ∧ η ≤ 2 * ε_1 i ∧ η ≤ 2 * ε_2 i := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm1⟩, Finset.mem_univ _⟩
    let w : Fin m → ℝ := fun i => min (ε_a i) (min (2 * ε_1 i) (2 * ε_2 i))
    have hw_pos : ∀ i : Fin m, 0 < w i := fun i => lt_min (hε_a i) (lt_min (by linarith [hε_1 i]) (by linarith [hε_2 i]))
    set η : ℝ := (Finset.univ.image w).min' (hne.image w)
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image w))
    have hη_eq : w i₀ = η := hi₀
    refine ⟨η, by rw [← hη_eq]; exact hw_pos i₀, fun i => ?_⟩
    have hle : η ≤ w i := Finset.min'_le _ _ (Finset.mem_image_of_mem w (Finset.mem_univ i))
    exact ⟨hle.trans (min_le_left _ _),
      hle.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hle.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨η, hη_pos, hη_le⟩ := hfin_pos
  have htend : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend η hη_pos
  refine ⟨N₀, fun N hN => ?_⟩
  have h2N_lt : (2 : ℝ)⁻¹ ^ N < η := by
    have h1 := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  have hk_ex : ∀ i : Fin m, ∃ (ko k1 k2 : ℕ),
      ko < k1 ∧ k1 < k2 ∧ k2 < dyadK h N ∧
      (dyadT N ko : ℝ) ∈ Set.Ioo (a i) (a i + ε_a i) ∧
      (dyadT N k1 : ℝ) ∈ Set.Ioo (t₁ i - ε_1 i) (t₁ i + ε_1 i) ∧
      (dyadT N k2 : ℝ) ∈ Set.Ioo (t₂ i - ε_2 i) (t₂ i + ε_2 i) := by
    intro i
    have hti := htimes i
    have hηi := hη_le i
    have hba_lt_h : a i + ε_a i < h := by linarith [hgap_a1 i, hgap_12 i, hgap_2b i, hti.2.2.2.2]
    have ht1_lt_h : t₁ i + ε_1 i < h := by linarith [hgap_12 i, hgap_2b i, hti.2.2.2.2]
    have ht2_lt_h : t₂ i + ε_2 i < h := by linarith [hgap_2b i, hti.2.2.2.2]
    obtain ⟨ko, _, hko1, hko2⟩ := exists_dyad_in_Ioo (h := h) (u := a i) (v := a i + ε_a i) (N := N)
      hti.1.le (by linarith [hε_a i]) hba_lt_h (by linarith [h2N_lt, hηi.1])
    obtain ⟨k1, _, hk11, hk12⟩ := exists_dyad_in_Ioo (h := h) (u := t₁ i - ε_1 i) (v := t₁ i + ε_1 i) (N := N)
      (by linarith [hti.1, hε_a i, hgap_a1 i]) (by linarith [hε_1 i]) ht1_lt_h (by linarith [h2N_lt, hηi.2.1])
    obtain ⟨k2, hk2K, hk21, hk22⟩ := exists_dyad_in_Ioo (h := h) (u := t₂ i - ε_2 i) (v := t₂ i + ε_2 i) (N := N)
      (by linarith [hti.1, hε_a i, hgap_a1 i, hε_1 i, hgap_12 i])
      (by linarith [hε_2 i]) ht2_lt_h (by linarith [h2N_lt, hηi.2.2])
    have hko_lt_k1 : ko < k1 := by
      have : (dyadT N ko : ℝ) < (dyadT N k1 : ℝ) := by linarith [hgap_a1 i]
      exact (dyadT_strictMono N).lt_iff_lt.mp this
    have hk1_lt_k2 : k1 < k2 := by
      have : (dyadT N k1 : ℝ) < (dyadT N k2 : ℝ) := by linarith [hgap_12 i]
      exact (dyadT_strictMono N).lt_iff_lt.mp this
    exact ⟨ko, k1, k2, hko_lt_k1, hk1_lt_k2, hk2K, ⟨hko1, hko2⟩, ⟨hk11, hk12⟩, ⟨hk21, hk22⟩⟩
  choose ko k1 k2 hko_k1 hk1_k2 hk2_K hko_I hk1_I hk2_I using hk_ex
  have hne : steps ≠ [] := fun hnil => by rw [hnil] at hlen; simp at hlen; omega
  cases hst_eq : steps with
  | nil => exact absurd hst_eq hne
  | cons s₀ rest₀ =>
    have hlen' : (s₀ :: rest₀).length = m := hst_eq ▸ hlen
    set i0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm1⟩
    have hko0_K : ko i0 < dyadK h N := (hko_k1 i0).trans ((hk1_k2 i0).trans (hk2_K i0))
    have hko0_out : 2 * s₀.r < ‖z₀ + X f (dyadT N (ko i0) : ℝ) - s₀.c‖ := by
      have h1 := hI_a i0 (dyadT N (ko i0) : ℝ) (hko_I i0)
      have hget : steps.get (i0.cast hlen.symm) = s₀ := by subst hst_eq; rfl
      rwa [hget] at h1
    obtain ⟨k_init, hk_init_le, hIE⟩ := exists_InitExitN_le hko0_K hko0_out
    simp only [InitChainN, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨k_init, hIE, ?_⟩
    have hmem := path_mem_ChainFromN (N := N) hh (V := V) (z₀ := z₀) (f := f) (s₀ :: rest₀)
      (fun j => ko (j.cast hlen')) (fun j => k1 (j.cast hlen')) (fun j => k2 (j.cast hlen'))
      (List.cons_ne_nil _ _)
      (fun j => ⟨hko_k1 _, hk1_k2 _, hk2_K _⟩)
      (fun j₁ j₂ hlt => by
        have h1 : (dyadT N (k2 (j₁.cast hlen')) : ℝ) < (dyadT N (ko (j₂.cast hlen')) : ℝ) := by
          have hb1 : (dyadT N (k2 (j₁.cast hlen')) : ℝ) < b (j₁.cast hlen') :=
            (hk2_I _).2.trans (hgap_2b _)
          have ha2 : a (j₂.cast hlen') < (dyadT N (ko (j₂.cast hlen')) : ℝ) := (hko_I _).1
          have hle : b (j₁.cast hlen') ≤ a (j₂.cast hlen') := hord _ _ hlt
          linarith
        exact (dyadT_strictMono N).lt_iff_lt.mp h1)
      (fun j => by
        set i : Fin m := j.cast hlen'
        have hget : (s₀ :: rest₀).get j = steps.get (i.cast hlen.symm) := by
          subst hst_eq; rfl
        rw [hget]
        refine ⟨hI_a i _ (hko_I i), hI_1 i _ (hk1_I i), ?_, hI_2 i _ (hk2_I i)⟩
        intro t ht
        refine (hVspec i).2.2 ⟨?_, ?_⟩
        · linarith [(hko_I i).1, ht.1]
        · linarith [(hk2_I i).2, hgap_2b i, ht.2])
      k_init hk_init_le
    exact hmem

/-! ### Part 4: Elementary Summation Helpers & Final Master Bound -/

/-- Exact telescoping finite sum `∑_{j < N} (j + 1) * 2^{-j} ≤ 4`. -/
lemma sum_range_mul_inv_two_pow_le_four (N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j) ≤ 4 := by
  have hident : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j) +
        ((n : ℝ) + 2) * (2 : ℝ)⁻¹ ^ n * 2 = 4 := by
    intro n
    induction n with
    | zero => simp; norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n +
          (((n + 1 : ℕ) : ℝ) + 2) * (2 : ℝ)⁻¹ ^ (n + 1) * 2 =
          ((n : ℝ) + 2) * (2 : ℝ)⁻¹ ^ n * 2 := by
        rw [pow_succ]; push_cast; ring
      linarith
  have hnn : 0 ≤ ((N : ℝ) + 2) * (2 : ℝ)⁻¹ ^ N * 2 := by positivity
  linarith [hident N]

lemma tsum_ofReal_mul_inv_two_pow_le_four :
    (∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j)) ≤ ENNReal.ofReal 4 := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal (sum_range_mul_inv_two_pow_le_four N)

/-- Product of `tsum`s over `Fin m → ℕ` in `ℝ≥0∞`. -/
lemma tsum_fin_prod_eq {m : ℕ} (g : Fin m → ℕ → ℝ≥0∞) :
    (∑' j : Fin m → ℕ, ∏ i : Fin m, g i (j i)) = ∏ i : Fin m, ∑' n : ℕ, g i n := by
  induction m with
  | zero =>
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]; simp
  | succ m ih =>
    let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun j => (j 0, fun i => j i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun j => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, b⟩ => by simp }
    have hstep : (∑' j : Fin (m + 1) → ℕ, ∏ i : Fin (m + 1), g i (j i)) =
        ∑' p : ℕ × (Fin m → ℕ), g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i) := by
      rw [← e.tsum_eq (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i))]
      congr 1; ext j; simp [e, Fin.prod_univ_succ]
    rw [hstep, ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih (fun i => g i.succ)]
    rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ]

lemma real_log_10240_le_14 : Real.log 10240 ≤ 14 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ (14 : ℕ) ≤ (Real.exp 1) ^ (14 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 14
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

lemma real_log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Main universal constant depending ONLY on `P`. -/
def orderedVisitsConst (P : Measure F) : ℝ :=
  2 * Real.exp 4 * max 1 (8 * 2048 * 4 * 360 * visitConst P)

lemma orderedVisitsConst_pos (P : Measure F) : 0 < orderedVisitsConst P := by
  dsimp only [orderedVisitsConst]
  have h1 : (1 : ℝ) ≤ max 1 (8 * 2048 * 4 * 360 * visitConst P) := le_max_left _ _
  have h2 : 0 < Real.exp 4 := Real.exp_pos 4
  positivity

lemma orderedVisitsConst_ge_exp4 (P : Measure F) : Real.exp 4 ≤ orderedVisitsConst P := by
  dsimp only [orderedVisitsConst]
  have h1 : (1 : ℝ) ≤ max 1 (8 * 2048 * 4 * 360 * visitConst P) := le_max_left _ _
  have h2 : 0 < Real.exp 4 := Real.exp_pos 4
  nlinarith

/-- Master ordered-visits bound in the non-trivial regime `4 * k < l`! -/
theorem ordered_visits_main_bound
    {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    (Q : Measure ℂ) [IsProbabilityMeasure Q]
    {δ h l : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ Metric.infDist (g Complex.I) Vᶜ)
    (hh : 0 < h) (hl : 4 ≤ l) {k : ℕ} (hk : 1 ≤ k) (hlk : 4 * (k : ℝ) < l) :
    let μ := P.prod P
    let d := max 0 (Real.log (Real.sqrt h / δ))
    let cover (z : ℂ × Ω) := ∃ n : ℕ, 1 ≤ n ∧ n ≤ k ∧ ∃ a b : Fin n → ℝ,
      (∀ i, 0 < a i ∧ a i < b i ∧ b i < h ∧ z.1 + X z.2 (a i) ∉ V ∧ z.1 + X z.2 (b i) ∉ V ∧
        Set.MapsTo (fun t => z.1 + X z.2 t) (Set.Ioo (a i) (b i)) V) ∧
      (∀ i j, i < j → b i ≤ a j) ∧
      (∀ u ∈ Set.Icc (-l) 0, ∃ i, u ∈ closure {v : ℝ | ∃ t ∈ Set.Ioo (a i) (b i),
        ∃ p ∈ UHP, g p = z.1 + X z.2 t ∧ v = Real.log ‖p‖})
    (Q.prod μ).real {z | cover z} ≤
      Real.exp (-l) * (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k := by
  classical
  intro μ d cover
  have hpre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  have hd_nn : 0 ≤ d := le_max_left _ _
  have hC1_def : 0 < max 1 (8 * 2048 * 4 * 360 * visitConst P) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C₁ : ℝ := max 1 (8 * 2048 * 4 * 360 * visitConst P)
  have hC1_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hC1_ge : 8 * 2048 * 4 * 360 * visitConst P ≤ C₁ := le_max_right _ _
  -- Build the step list for any discrete configuration `(cfg, j, α)`.
  let buildStep : (ℤ × ℤ × Bool) → ℕ → Fin 2048 → StepSpec := fun c3 ji αi =>
    let p := c3.1
    let q := c3.2.1
    let dir := c3.2.2
    let c := dyadicArcCenter g (stepStartLevel dir p q) ji αi
    let r := Metric.infDist c Vᶜ / 10
    { c := c
      r := r
      T := stepTarget g dir p q
      eBound := ENNReal.ofReal (24 * (2 : ℝ)⁻¹ ^ ji * Real.exp (-((q - p : ℤ) : ℝ))) }
  let buildSteps : ∀ {m : ℕ}, (Fin m → ℤ × ℤ × Bool) → (Fin m → ℕ) → (Fin m → Fin 2048) →
      List StepSpec := fun {m} cfg j α =>
    List.ofFn fun i : Fin m => buildStep (cfg i) (j i) (α i)
  let cfgValid : ∀ {m : ℕ}, (Fin m → ℤ × ℤ × Bool) → Prop := fun {m} cfg =>
    (∀ i : Fin m, -l ≤ ((cfg i).1 : ℝ) ∧ (cfg i).1 + 3 ≤ (cfg i).2.1 ∧ ((cfg i).2.1 : ℝ) ≤ 0) ∧
    (l - 4 * (k : ℝ) ≤ ∑ i : Fin m, (((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))
  -- Measurable countable-union superset of `{z | cover z}` in `ℂ × Ω`!
  let TupleSet : ∀ {m : ℕ}, (Fin m → ℤ × ℤ × Bool) → (Fin m → ℕ) → (Fin m → Fin 2048) →
      Set (ℂ × Ω) := fun cfg j α =>
    ⋃ N₀ : ℕ, ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N),
      {p : ℂ × Ω | p.2 ∈ InitChainN N h V (buildSteps cfg j α) p.1}
  let CoverSuperset : Set (ℂ × Ω) :=
    ⋃ m ∈ Finset.Icc 1 k,
      ⋃ (cfg : Fin m → ℤ × ℤ × Bool), ⋃ (_ : cfgValid cfg),
        ⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048),
          TupleSet cfg j α
  -- Step 1: `{z | cover z} ⊆ CoverSuperset`!
  have hcover_sub : {z : ℂ × Ω | cover z} ⊆ CoverSuperset := by
    rintro ⟨z₀, f⟩ ⟨n, hn1, hnk, a, b, hab, hord, hcov⟩
    obtain ⟨m, hm1, hmk, p, q, dir, j, α, a', t₁, t₂, b', hpq, hsum, htimes, hVspec, hord', harc⟩ :=
      discretize_cover_with_arcs hV hVne hg hbij hδ hδ_le hl hk hlk hn1 hnk hab hord hcov
    let cfg : Fin m → ℤ × ℤ × Bool := fun i => (p i, q i, dir i)
    have hcfg_val : cfgValid cfg := ⟨hpq, hsum⟩
    have hlen : (buildSteps cfg j α).length = m := List.length_ofFn
    have hsteps_ok : ∀ i : Fin m,
        let s := (buildSteps cfg j α).get (i.cast hlen.symm)
        s.r = Metric.infDist s.c Vᶜ / 10 ∧ 0 < s.r ∧ IsOpen s.T ∧
        z₀ + X f (t₁ i) ∈ Metric.ball s.c (s.r / 4) ∧
        z₀ + X f (t₂ i) ∈ s.T := by
      intro i
      have hget : (buildSteps cfg j α).get (i.cast hlen.symm) = buildStep (cfg i) (j i) (α i) := by
        simp [buildSteps]
      rw [hget]
      have hlev := stepStartLevel_bounds (dir := dir i) (hpq i).1 (hpq i).2.1 (hpq i).2.2
      have hspec_arc := (dyadicArcCover_spec hV hVne hg hbij hδ hδ_le
        hlev.1 hlev.2 (j i)).1 (α i)
      have hr_pos : 0 < Metric.infDist (dyadicArcCenter g (stepStartLevel (dir i) (p i) (q i)) (j i) (α i)) Vᶜ / 10 :=
        lt_of_lt_of_le (by positivity) hspec_arc.2.1
      exact ⟨rfl, hr_pos, isOpen_stepTarget hg hbij (dir i) (p i) (q i), (harc i).1, (harc i).2⟩
    obtain ⟨N₀, hN₀⟩ := path_mem_eventually_InitChainN hh hm1 hlen htimes hVspec hord' hsteps_ok
    simp only [CoverSuperset, Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨m, ⟨hm1, hmk⟩, cfg, hcfg_val, j, α, ?_⟩
    simp only [TupleSet, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨N₀, fun N hN => hN₀ N hN⟩
  -- Step 2: `CoverSuperset` is measurable in `ℂ × Ω`!
  have hSup_meas : MeasurableSet CoverSuperset := by
    refine Finset.measurableSet_biUnion _ fun m _ =>
      MeasurableSet.iUnion fun cfg => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun α =>
          MeasurableSet.iUnion fun N₀ => MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ => ?_
    refine measurableSet_prod_InitChainN hV hVne (buildSteps cfg j α) ?_
    intro s hs
    simp only [buildSteps, List.mem_ofFn] at hs
    rcases hs with ⟨i, rfl⟩
    exact isOpen_stepTarget hg hbij (cfg i).2.2 (cfg i).1 (cfg i).2.1
  -- Step 3: Uniform fiber bound on `μ (Prod.mk z₀ ⁻¹' CoverSuperset)` for EVERY `z₀ : ℂ`!
  set RHS : ℝ := Real.exp (-l) * (orderedVisitsConst P * (1 + l) ^ 2 * (1 + l + d)) ^ k
  have hRHS_nn : 0 ≤ RHS := by
    have := orderedVisitsConst_pos P
    dsimp only [RHS]; positivity
  have hfiber_le : ∀ z₀ : ℂ, μ (Prod.mk z₀ ⁻¹' CoverSuperset) ≤ ENNReal.ofReal RHS := by
    intro z₀
    -- Bound for a single valid `(m, cfg, j, α)`!
    have htuple_le : ∀ (m : ℕ), 1 ≤ m → m ≤ k →
        ∀ (cfg : Fin m → ℤ × ℤ × Bool), cfgValid cfg →
        ∀ (j : Fin m → ℕ) (α : Fin m → Fin 2048),
        μ (Prod.mk z₀ ⁻¹' TupleSet cfg j α) ≤
          ∏ i : Fin m,
            ENNReal.ofReal ((360 * visitConst P) * (1 + l + d) *
              (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (j i)) *
              Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) := by
      intro m hm1 _ cfg hcfg j α
      let A : ℕ → Set Ω := fun N₀ =>
        ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N), InitChainN N h V (buildSteps cfg j α) z₀
      have hA_eq : Prod.mk z₀ ⁻¹' TupleSet cfg j α = ⋃ N₀ : ℕ, A N₀ := by
        ext f; simp [TupleSet, A]
      have hA_mono : Monotone A := fun a b hab f hf => by
        simp only [A, Set.mem_iInter] at hf ⊢
        exact fun N hN => hf N (hab.trans hN)
      rw [hA_eq, hA_mono.measure_iUnion]
      refine iSup_le fun N₀ => ?_
      have hsub_N0 : A N₀ ⊆ InitChainN N₀ h V (buildSteps cfg j α) z₀ :=
        fun f hf => (Set.mem_iInter.mp (Set.mem_iInter.mp hf N₀)) le_rfl
      have hne : buildSteps cfg j α ≠ [] := by
        intro hnil
        have : (buildSteps cfg j α).length = 0 := by rw [hnil]; rfl
        rw [List.length_ofFn] at this; omega
      have hspec : ∀ s ∈ buildSteps cfg j α, 0 < s.r ∧ IsOpen s.T ∧
          ∀ y ∈ Metric.ball s.c (s.r / 2), μ (HitTargetIn V s.T y) ≤ s.eBound := by
        intro s hs
        simp only [buildSteps, List.mem_ofFn] at hs
        rcases hs with ⟨i, rfl⟩
        have hci := hcfg.1 i
        have hlev := stepStartLevel_bounds (dir := (cfg i).2.2) hci.1 hci.2.1 hci.2.2
        have hspec_arc := (dyadicArcCover_spec hV hVne hg hbij hδ hδ_le
          hlev.1 hlev.2 (j i)).1 (α i)
        have hr_pos : 0 < (buildStep (cfg i) (j i) (α i)).r :=
          lt_of_lt_of_le (by positivity) hspec_arc.2.1
        refine ⟨hr_pos, isOpen_stepTarget hg hbij (cfg i).2.2 (cfg i).1 (cfg i).2.1, fun y hy => ?_⟩
        obtain ⟨hyV, hlog, hsin⟩ := hspec_arc.2.2 y hy
        dsimp only [buildStep, stepTarget, stepStartLevel] at hlog hsin ⊢
        cases hdir : (cfg i).2.2 with
        | true =>
          simp only [hdir, ↓reduceIte] at hlog hsin ⊢
          exact prob_hit_outer_exp_bound hB hV hVne hg hbij hci.2.1 hyV hlog hsin
        | false =>
          simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hlog hsin ⊢
          exact prob_hit_inner_exp_bound hB hV hVne hg hbij hci.2.1 hyV hlog hsin
      have hbd := (measure_mono hsub_N0).trans
        (prob_InitChainN_le hB hh hV hVne hne hspec z₀)
      refine hbd.trans ?_
      rw [show (buildSteps cfg j α).map (stepFactor P h) =
          List.ofFn (fun i : Fin m => stepFactor P h (buildStep (cfg i) (j i) (α i))) by
        simp [buildSteps, List.map_ofFn, Function.comp_def], List.prod_ofFn]
      refine Finset.prod_le_prod' fun i _ => ?_
      have hci := hcfg.1 i
      have hlev := stepStartLevel_bounds (dir := (cfg i).2.2) hci.1 hci.2.1 hci.2.2
      have hspec_arc := (dyadicArcCover_spec hV hVne hg hbij hδ hδ_le
        hlev.1 hlev.2 (j i)).1 (α i)
      set r_i : ℝ := (buildStep (cfg i) (j i) (α i)).r
      have hr_lb : (δ / 10240) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j i) ≤ r_i := hspec_arc.2.1
      have hr_pos : 0 < r_i := lt_of_lt_of_le (by positivity) hr_lb
      have hlog_le : Real.log (Real.sqrt h / r_i) ≤ d + 14 + 2 * l + 2 * (j i : ℝ) := by
        have hfrac_le : Real.sqrt h / r_i ≤
            (Real.sqrt h / δ) * (10240 * Real.exp (2 * l) * (2 : ℝ) ^ (2 * j i)) := by
          rw [div_le_iff₀ hr_pos]
          have h1 : (Real.sqrt h / δ) * (10240 * Real.exp (2 * l) * (2 : ℝ) ^ (2 * j i)) *
              ((δ / 10240) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j i)) = Real.sqrt h := by
            have hexp_mul : Real.exp (2 * l) * Real.exp (-2 * l) = 1 := by
              rw [← Real.exp_add]; simp
            have hpow_mul : (2 : ℝ) ^ (2 * j i) * (2 : ℝ)⁻¹ ^ (2 * j i) = 1 := by
              rw [← mul_pow]; norm_num
            calc (Real.sqrt h / δ) * (10240 * Real.exp (2 * l) * (2 : ℝ) ^ (2 * j i)) *
                  ((δ / 10240) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j i))
                = Real.sqrt h * (δ / δ) * (Real.exp (2 * l) * Real.exp (-2 * l)) *
                  ((2 : ℝ) ^ (2 * j i) * (2 : ℝ)⁻¹ ^ (2 * j i)) := by ring
              _ = Real.sqrt h := by rw [div_self hδ.ne', hexp_mul, hpow_mul]; ring
          calc Real.sqrt h
              = (Real.sqrt h / δ) * (10240 * Real.exp (2 * l) * (2 : ℝ) ^ (2 * j i)) *
                  ((δ / 10240) * Real.exp (-2 * l) * (2 : ℝ)⁻¹ ^ (2 * j i)) := h1.symm
            _ ≤ (Real.sqrt h / δ) * (10240 * Real.exp (2 * l) * (2 : ℝ) ^ (2 * j i)) * r_i :=
                mul_le_mul_of_nonneg_left hr_lb (by positivity)
        have hlog1 : Real.log (Real.sqrt h / r_i) ≤
            Real.log ((Real.sqrt h / δ) * (10240 * Real.exp (2 * l) * (2 : ℝ) ^ (2 * j i))) :=
          Real.log_le_log (by positivity) hfrac_le
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_exp, Real.log_pow] at hlog1
        have hld : Real.log (Real.sqrt h / δ) ≤ d := le_max_right _ _
        have hl10240 : Real.log 10240 ≤ 14 := real_log_10240_le_14
        have hl2 : Real.log 2 ≤ 1 := real_log_two_le_one
        have hj_nn : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
        have h2j : ((2 * j i : ℕ) : ℝ) * Real.log 2 ≤ 2 * (j i : ℝ) := by
          push_cast; nlinarith
        linarith
      have hvis_le : 1 + max 0 (Real.log (Real.sqrt h / r_i)) ≤
          15 * (1 + l + d) * ((j i : ℝ) + 1) := by
        have hmax_le : max 0 (Real.log (Real.sqrt h / r_i)) ≤ d + 14 + 2 * l + 2 * (j i : ℝ) :=
          max_le (by positivity) hlog_le
        have hj_nn : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hvis_nn : 0 ≤ visitConst P * (1 + max 0 (Real.log (Real.sqrt h / r_i))) :=
        mul_nonneg (visitConst_pos P).le (by linarith [le_max_left 0 (Real.log (Real.sqrt h / r_i))])
      change ENNReal.ofReal (visitConst P * (1 + max 0 (Real.log (Real.sqrt h / r_i)))) *
          ENNReal.ofReal (24 * (2 : ℝ)⁻¹ ^ (j i) * Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) ≤ _
      rw [← ENNReal.ofReal_mul hvis_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hvc_pos : 0 < visitConst P := visitConst_pos P
      have h2_pos : 0 ≤ (2 : ℝ)⁻¹ ^ (j i) * Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ)) := by
        positivity
      calc visitConst P * (1 + max 0 (Real.log (Real.sqrt h / r_i))) *
            (24 * (2 : ℝ)⁻¹ ^ (j i) * Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ)))
          ≤ visitConst P * (15 * (1 + l + d) * ((j i : ℝ) + 1)) *
            (24 * (2 : ℝ)⁻¹ ^ (j i) * Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) := by
            have h1 := mul_le_mul_of_nonneg_left hvis_le hvc_pos.le
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (360 * visitConst P) * (1 + l + d) * (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (j i)) *
            Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ)) := by ring
    -- Sum over `(j, α)` for fixed valid `(m, cfg)`!
    have hcfg_sum : ∀ (m : ℕ), 1 ≤ m → m ≤ k →
        ∀ (cfg : Fin m → ℤ × ℤ × Bool), cfgValid cfg →
        μ (⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048), Prod.mk z₀ ⁻¹' TupleSet cfg j α) ≤
          ENNReal.ofReal (Real.exp (-l) * (Real.exp 4) ^ k *
            ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) ^ m) := by
      intro m hm1 hmk cfg hcfg
      have h1 : μ (⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048), Prod.mk z₀ ⁻¹' TupleSet cfg j α) ≤
          ∑' (j : Fin m → ℕ), ∑' (α : Fin m → Fin 2048),
            ∏ i : Fin m, ENNReal.ofReal ((360 * visitConst P) * (1 + l + d) *
              (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (j i)) *
              Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) := by
        refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
        refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun α => ?_)
        exact htuple_le m hm1 hmk cfg hcfg j α
      -- Factor out the `α`-independent term (`Fintype.card (Fin m → Fin 2048) = 2048 ^ m`)!
      have hα_card : (Fintype.card (Fin m → Fin 2048) : ℝ≥0∞) = ENNReal.ofReal ((2048 : ℝ) ^ m) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        rw [ENNReal.ofReal_pow (by norm_num)]
        simp
      have h2 : (∑' (j : Fin m → ℕ), ∑' (_α : Fin m → Fin 2048),
            ∏ i : Fin m, ENNReal.ofReal ((360 * visitConst P) * (1 + l + d) *
              (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (j i)) *
              Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ)))) ≤
          ENNReal.ofReal ((2048 : ℝ) ^ m) *
            ∏ i : Fin m, (ENNReal.ofReal ((360 * visitConst P) * (1 + l + d) *
              Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) * ENNReal.ofReal 4) := by
        have hinner : ∀ j : Fin m → ℕ,
            (∑' (_α : Fin m → Fin 2048),
              ∏ i : Fin m, ENNReal.ofReal ((360 * visitConst P) * (1 + l + d) *
                (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (j i)) *
                Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ)))) =
            ENNReal.ofReal ((2048 : ℝ) ^ m) *
              ∏ i : Fin m, (ENNReal.ofReal ((360 * visitConst P) * (1 + l + d) *
                Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) *
                ENNReal.ofReal (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (j i))) := fun j => by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hα_card]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have hvc_pos : 0 < visitConst P := visitConst_pos P
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        simp_rw [hinner]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [tsum_fin_prod_eq (fun i n =>
          ENNReal.ofReal ((360 * visitConst P) * (1 + l + d) *
            Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) *
          ENNReal.ofReal (((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n))]
        refine Finset.prod_le_prod' fun i _ => ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_of_nonneg_left tsum_ofReal_mul_inv_two_pow_le_four zero_le
      refine h1.trans (h2.trans ?_)
      have hvc_pos : 0 < visitConst P := visitConst_pos P
      have hprod_eq :
          (∏ i : Fin m, (ENNReal.ofReal ((360 * visitConst P) * (1 + l + d) *
              Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) * ENNReal.ofReal 4)) =
          ENNReal.ofReal (((4 * 360 * visitConst P) * (1 + l + d)) ^ m *
            Real.exp (-∑ i : Fin m, (((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) := by
        have hterm : ∀ i : Fin m,
            ENNReal.ofReal ((360 * visitConst P) * (1 + l + d) *
              Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) * ENNReal.ofReal 4 =
            ENNReal.ofReal (((4 * 360 * visitConst P) * (1 + l + d)) *
              Real.exp (-(((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) := fun i => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        simp_rw [hterm]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
        congr 1
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_neg_distrib]
      rw [hprod_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_le : Real.exp (-∑ i : Fin m, (((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ)) ≤
          Real.exp (-l) * (Real.exp 4) ^ k := by
        have h1 : -∑ i : Fin m, (((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ) ≤ -l + (k : ℝ) * 4 := by
          linarith [hcfg.2]
        calc Real.exp (-∑ i : Fin m, (((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))
            ≤ Real.exp (-l + (k : ℝ) * 4) := Real.exp_le_exp.mpr h1
          _ = Real.exp (-l) * Real.exp ((k : ℝ) * 4) := Real.exp_add _ _
          _ = Real.exp (-l) * (Real.exp 4) ^ k := by rw [Real.exp_nat_mul]
      have hcomb : (2048 : ℝ) ^ m * (((4 * 360 * visitConst P) * (1 + l + d)) ^ m *
            Real.exp (-∑ i : Fin m, (((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ))) =
          Real.exp (-∑ i : Fin m, (((cfg i).2.1 - (cfg i).1 : ℤ) : ℝ)) *
            ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) ^ m := by
        rw [← mul_assoc, ← mul_pow]; ring
      rw [hcomb]
      exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
    -- Count valid `cfg : Fin m → ℤ × ℤ × Bool` inside the finite box `StepGrid`!
    let intRange : Finset ℤ := Finset.Icc (-(⌈l⌉₊ : ℤ)) 0
    let stepGrid : Finset (ℤ × ℤ × Bool) := intRange ×ˢ (intRange ×ˢ Finset.univ)
    have hgrid_card : (stepGrid.card : ℝ) ≤ 8 * (1 + l) ^ 2 := by
      have hint_card : intRange.card = ⌈l⌉₊ + 1 := by
        dsimp only [intRange]
        rw [Int.card_Icc]
        omega
      have hceil_lt : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith)
      have hint_r : (intRange.card : ℝ) ≤ 2 * (1 + l) := by
        rw [hint_card]; push_cast; linarith
      have hsg : stepGrid.card = intRange.card * (intRange.card * 2) := by
        dsimp only [stepGrid]
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      rw [hsg]; push_cast
      have hnn : 0 ≤ (intRange.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hvalid_in_grid : ∀ (m : ℕ) (cfg : Fin m → ℤ × ℤ × Bool), cfgValid cfg →
        cfg ∈ Fintype.piFinset (fun _ : Fin m => stepGrid) := by
      intro m cfg hcfg
      rw [Fintype.mem_piFinset]
      intro i
      have hci := hcfg.1 i
      have hp_lo : -(⌈l⌉₊ : ℤ) ≤ (cfg i).1 := by
        have hle : (-(⌈l⌉₊ : ℤ) : ℝ) ≤ ((cfg i).1 : ℝ) := by
          push_cast; linarith [Nat.le_ceil l]
        exact_mod_cast hle
      have hp_hi : (cfg i).1 ≤ 0 := by
        have hle : ((cfg i).1 : ℝ) ≤ 0 := by
          have : ((cfg i).1 : ℝ) ≤ ((cfg i).2.1 : ℝ) := by exact_mod_cast (by omega : (cfg i).1 ≤ (cfg i).2.1)
          linarith [hci.2.2]
        exact_mod_cast hle
      have hq_lo : -(⌈l⌉₊ : ℤ) ≤ (cfg i).2.1 := by omega
      have hq_hi : (cfg i).2.1 ≤ 0 := by exact_mod_cast hci.2.2
      simp only [stepGrid, intRange, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      exact ⟨⟨hp_lo, hp_hi⟩, ⟨hq_lo, hq_hi⟩⟩
    -- Sum over `m ∈ Finset.Icc 1 k` and `cfg ∈ piFinset stepGrid`!
    have hslice_sub : Prod.mk z₀ ⁻¹' CoverSuperset ⊆
        ⋃ m ∈ Finset.Icc 1 k,
          ⋃ cfg ∈ Fintype.piFinset (fun _ : Fin m => stepGrid),
            ⋃ (_ : cfgValid cfg),
              ⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048),
                Prod.mk z₀ ⁻¹' TupleSet cfg j α := by
      intro f hf
      simp only [CoverSuperset, Set.mem_preimage, Set.mem_iUnion, Finset.mem_Icc] at hf
      rcases hf with ⟨m, hm, cfg, hcfg, j, α, hT⟩
      simp only [Set.mem_iUnion, Finset.mem_Icc]
      exact ⟨m, hm, cfg, hvalid_in_grid m cfg hcfg, hcfg, j, α, hT⟩
    have hm_bound : ∀ m ∈ Finset.Icc 1 k,
        μ (⋃ cfg ∈ Fintype.piFinset (fun _ : Fin m => stepGrid),
          ⋃ (_ : cfgValid cfg),
            ⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048),
              Prod.mk z₀ ⁻¹' TupleSet cfg j α) ≤
        ENNReal.ofReal (Real.exp (-l) * (Real.exp 4) ^ k *
          (C₁ * (1 + l) ^ 2 * (1 + l + d)) ^ k) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have h1 := measure_biUnion_finset_le (μ := μ) (Fintype.piFinset (fun _ : Fin m => stepGrid))
        (fun cfg => ⋃ (_ : cfgValid cfg), ⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048),
          Prod.mk z₀ ⁻¹' TupleSet cfg j α)
      have hterm : ∀ cfg ∈ Fintype.piFinset (fun _ : Fin m => stepGrid),
          μ (⋃ (_ : cfgValid cfg), ⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048),
            Prod.mk z₀ ⁻¹' TupleSet cfg j α) ≤
          ENNReal.ofReal (Real.exp (-l) * (Real.exp 4) ^ k *
            ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) ^ m) := by
        intro cfg _
        by_cases hval : cfgValid cfg
        · simp only [Set.iUnion_true, hval]
          exact hcfg_sum m hm.1 hm.2 cfg hval
        · simp [hval]
      have hsum_le : (∑ cfg ∈ Fintype.piFinset (fun _ : Fin m => stepGrid),
            μ (⋃ (_ : cfgValid cfg), ⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048),
              Prod.mk z₀ ⁻¹' TupleSet cfg j α)) ≤
          ((Fintype.piFinset (fun _ : Fin m => stepGrid)).card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-l) * (Real.exp 4) ^ k *
              ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) ^ m) := by
        calc _ ≤ ∑ _cfg ∈ Fintype.piFinset (fun _ : Fin m => stepGrid),
              ENNReal.ofReal (Real.exp (-l) * (Real.exp 4) ^ k *
                ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) ^ m) := Finset.sum_le_sum hterm
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      refine h1.trans (hsum_le.trans ?_)
      have hcard_pi : ((Fintype.piFinset (fun _ : Fin m => stepGrid)).card : ℝ≥0∞) =
          ENNReal.ofReal ((stepGrid.card : ℝ) ^ m) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Nat.cast_pow, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hcard_pi, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hvc_pos : 0 < visitConst P := visitConst_pos P
      have hbase_le : (stepGrid.card : ℝ) * ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) ≤
          C₁ * (1 + l) ^ 2 * (1 + l + d) := by
        have h1 : (stepGrid.card : ℝ) * ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) ≤
            (8 * (1 + l) ^ 2) * ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) :=
          mul_le_mul_of_nonneg_right hgrid_card (by positivity)
        have h2 : (8 * (1 + l) ^ 2) * ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) =
            (8 * 2048 * 4 * 360 * visitConst P) * ((1 + l) ^ 2 * (1 + l + d)) := by ring
        have h3 : (8 * 2048 * 4 * 360 * visitConst P) * ((1 + l) ^ 2 * (1 + l + d)) ≤
            C₁ * ((1 + l) ^ 2 * (1 + l + d)) :=
          mul_le_mul_of_nonneg_right hC1_ge (by positivity)
        linarith
      have hbase_ge1 : 1 ≤ C₁ * (1 + l) ^ 2 * (1 + l + d) := by
        have h1l : 1 ≤ (1 + l) ^ 2 := by nlinarith
        have h1ld : 1 ≤ 1 + l + d := by linarith
        have h1 : 1 ≤ C₁ * (1 + l) ^ 2 := by nlinarith
        nlinarith
      have hpow_le : ((stepGrid.card : ℝ) * ((2048 * 4 * 360 * visitConst P) * (1 + l + d))) ^ m ≤
          (C₁ * (1 + l) ^ 2 * (1 + l + d)) ^ k :=
        (pow_le_pow_left₀ (by positivity) hbase_le m).trans (pow_le_pow_right₀ hbase_ge1 hm.2)
      calc (stepGrid.card : ℝ) ^ m * (Real.exp (-l) * (Real.exp 4) ^ k *
              ((2048 * 4 * 360 * visitConst P) * (1 + l + d)) ^ m)
          = Real.exp (-l) * (Real.exp 4) ^ k *
              ((stepGrid.card : ℝ) * ((2048 * 4 * 360 * visitConst P) * (1 + l + d))) ^ m := by
            rw [mul_pow (stepGrid.card : ℝ) _ m]; ring
        _ ≤ Real.exp (-l) * (Real.exp 4) ^ k * (C₁ * (1 + l) ^ 2 * (1 + l + d)) ^ k :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc μ (Prod.mk z₀ ⁻¹' CoverSuperset)
        ≤ μ (⋃ m ∈ Finset.Icc 1 k,
            ⋃ cfg ∈ Fintype.piFinset (fun _ : Fin m => stepGrid),
              ⋃ (_ : cfgValid cfg),
                ⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048),
                  Prod.mk z₀ ⁻¹' TupleSet cfg j α) := measure_mono hslice_sub
      _ ≤ ∑ m ∈ Finset.Icc 1 k,
            μ (⋃ cfg ∈ Fintype.piFinset (fun _ : Fin m => stepGrid),
              ⋃ (_ : cfgValid cfg),
                ⋃ (j : Fin m → ℕ), ⋃ (α : Fin m → Fin 2048),
                  Prod.mk z₀ ⁻¹' TupleSet cfg j α) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 k,
            ENNReal.ofReal (Real.exp (-l) * (Real.exp 4) ^ k *
              (C₁ * (1 + l) ^ 2 * (1 + l + d)) ^ k) := Finset.sum_le_sum hm_bound
      _ = ENNReal.ofReal ((k : ℝ) * (Real.exp (-l) * (Real.exp 4) ^ k *
            (C₁ * (1 + l) ^ 2 * (1 + l + d)) ^ k)) := by
          rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal RHS := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
            have : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
            exact_mod_cast this
          have hRHS_eq : RHS = (2 : ℝ) ^ k * (Real.exp (-l) * (Real.exp 4) ^ k *
              (C₁ * (1 + l) ^ 2 * (1 + l + d)) ^ k) := by
            dsimp only [RHS, orderedVisitsConst]
            have h1 : (2 * Real.exp 4 * C₁ * (1 + l) ^ 2 * (1 + l + d)) ^ k =
                (2 : ℝ) ^ k * (Real.exp 4) ^ k * (C₁ * (1 + l) ^ 2 * (1 + l + d)) ^ k := by
              rw [show 2 * Real.exp 4 * C₁ * (1 + l) ^ 2 * (1 + l + d) =
                  (2 * Real.exp 4) * (C₁ * (1 + l) ^ 2 * (1 + l + d)) by ring,
                mul_pow, mul_pow]
            rw [h1]; ring
          rw [hRHS_eq]
          exact mul_le_mul_of_nonneg_right hk_le_2k (by positivity)
  -- Step 4: Integrate over `Q` via `Measure.prod_apply`!
  have hprod_le : (Q.prod μ) {z : ℂ × Ω | cover z} ≤ ENNReal.ofReal RHS := by
    calc (Q.prod μ) {z : ℂ × Ω | cover z}
        ≤ (Q.prod μ) CoverSuperset := measure_mono hcover_sub
      _ = ∫⁻ z₀ : ℂ, μ (Prod.mk z₀ ⁻¹' CoverSuperset) ∂Q := Measure.prod_apply hSup_meas
      _ ≤ ∫⁻ _z₀ : ℂ, ENNReal.ofReal RHS ∂Q := lintegral_mono hfiber_le
      _ = ENNReal.ofReal RHS * Q Set.univ := lintegral_const _
      _ = ENNReal.ofReal RHS := by rw [measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal hRHS_nn hprod_le

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsChain
