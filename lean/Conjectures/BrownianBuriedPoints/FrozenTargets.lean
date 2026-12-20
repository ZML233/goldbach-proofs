import Conjectures.BrownianBuriedPoints.FrozenTargets.PeanoMenger
import Conjectures.BrownianBuriedPoints.FrozenTargets.BorelMeas
import Conjectures.BrownianBuriedPoints.FrozenTargets.BuriedNoSep
import Conjectures.BrownianBuriedPoints.FrozenTargets.WienerSausage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Conjectures.BrownianBuriedPoints.FrozenTargetsAssembly

open MeasureTheory ProbabilityTheory Set Topology Filter
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.FrozenTargets
open scoped ENNReal NNReal

noncomputable section

private lemma T_stopMap2_eq (f : Ω) {w : ℝ} (hw : 0 ≤ w) :
    T (stopMap2 w.toNNReal f) w = T f w := by
  ext z
  simp only [T, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, htw⟩, rfl⟩
    refine ⟨t, ⟨ht0, htw⟩, ?_⟩
    exact (X_stopMap2_of_le w.toNNReal f (by simpa [Real.coe_toNNReal w hw] using htw)).symm
  · rintro ⟨t, ⟨ht0, htw⟩, rfl⟩
    refine ⟨t, ⟨ht0, htw⟩, ?_⟩
    exact X_stopMap2_of_le w.toNNReal f (by simpa [Real.coe_toNNReal w hw] using htw)

private lemma traceRadius_stopMap2_eq (f : Ω) {w : ℝ} (hw : 0 ≤ w) :
    traceRadius w (stopMap2 w.toNNReal f) = traceRadius w f := by
  unfold traceRadius
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, htw⟩, rfl⟩
    refine ⟨t, ⟨ht0, htw⟩, ?_⟩
    rw [X_stopMap2_of_le w.toNNReal f (by simpa [Real.coe_toNNReal w hw] using htw)]
  · rintro ⟨t, ⟨ht0, htw⟩, rfl⟩
    refine ⟨t, ⟨ht0, htw⟩, ?_⟩
    rw [X_stopMap2_of_le w.toNNReal f (by simpa [Real.coe_toNNReal w hw] using htw)]

private lemma X_stop_add_shift (f : Ω) {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    X (stopMap2 w.toNNReal f) w + X (shiftMap2 w.toNNReal f) t = X f (w + t) := by
  have h1 : X (stopMap2 w.toNNReal f) w = X f w :=
    X_stopMap2_of_le w.toNNReal f (by simp [Real.coe_toNNReal w hw])
  have h2 : X (shiftMap2 w.toNNReal f) t = X f (w + t) - X f w := by
    have h := X_shiftMap2 w.toNNReal f ht
    simpa [Real.coe_toNNReal w hw] using h
  rw [h1, h2]
  ring

private lemma suffix_image_eq (f : Ω) {w : ℝ} (hw0 : 0 ≤ w) (_hw1 : w ≤ 1) :
    (fun t => X (stopMap2 w.toNNReal f) w + X (shiftMap2 w.toNNReal f) t) '' Set.Icc (0 : ℝ) (1 - w) =
      X f '' Set.Icc w 1 := by
  ext z
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, htle⟩, rfl⟩
    refine ⟨w + t, ⟨by linarith, by linarith⟩, ?_⟩
    exact (X_stop_add_shift f hw0 ht0).symm
  · rintro ⟨s, ⟨hws, hs1⟩, rfl⟩
    refine ⟨s - w, ⟨by linarith, by linarith⟩, ?_⟩
    rw [X_stop_add_shift f hw0 (by linarith)]
    ring_nf

private lemma X_stop_add_shift_end (f : Ω) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    X (stopMap2 w.toNNReal f) w + X (shiftMap2 w.toNNReal f) (1 - w) = X f 1 := by
  rw [X_stop_add_shift f hw0 (by linarith)]
  ring_nf

private lemma HSep_stopMap2_eq (f : Ω) {w u : ℝ} (hw : 0 ≤ w) (huw : u ≤ w) :
    HSep (stopMap2 w.toNNReal f) w u = HSep f w u := by
  unfold HSep
  rw [T_stopMap2_eq f hw,
    X_stopMap2_of_le w.toNNReal f (by simpa [Real.coe_toNNReal w hw] using huw)]

private lemma RClass_mono_T (f : Ω) {v w : ℝ} (hvw : v ≤ w) (x : ℂ) :
    RClass (T f v) x ⊆ RClass (T f w) x := by
  have hT : T f v ⊆ T f w := Set.image_mono (Set.Icc_subset_Icc_right hvw)
  rintro y ⟨hx, hy, hxy⟩
  refine ⟨hT hx, hT hy, hxy.imp id fun h r hr n => ?_⟩
  rcases h r hr n with ⟨γ, hγ, hdisj⟩
  exact ⟨γ, fun i => ⟨(hγ i).1, (hγ i).2.1, (hγ i).2.2.1.mono_right hT, (hγ i).2.2.2.1, (hγ i).2.2.2.2⟩, hdisj⟩

private lemma traceRadius_nonneg (f : Ω) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ traceRadius w f :=
  le_trans (norm_nonneg (X f 0)) (norm_le_traceRadius f ⟨le_rfl, hw⟩)

private lemma HSep_eq_HClass_of_nonneg (f : Ω) {w : ℝ} (hw : 0 ≤ w) (u : ℝ) :
    HSep f w u = HClass f w u :=
  (RClass_eq_RSep (continuous_X f) hw (X f u)).symm

private lemma mem_envSingle_of_cold_mem_DComp
    (f : Ω) {v w d r a u : ℝ} (hv : 0 < v) (hvw : v < w) (hw1 : w < 1)
    (ha_mem : a ∈ Set.Icc (0 : ℝ) v)
    (haK : X f a ∈ KSet (T f v))
    (haDiam : d ≤ Metric.diam (DComp f v (X f a)))
    (haHit : (HClass f 1 a ∩ Metric.closedBall (X f 1) r).Nonempty)
    (haCold : Disjoint (HClass f w a) (X f '' Set.Icc w 1))
    (hu_mem : u ∈ Set.Icc (0 : ℝ) v)
    (huD : X f u ∈ DComp f v (X f a)) :
    envSingle v w d r (stopMap2 w.toNNReal f) u (shiftMap2 w.toNNReal f) := by
  have hw0 : 0 ≤ w := le_trans hv.le hvw.le
  have hfreeze : HClass f 1 a = HClass f w a := by
    apply frozen_class_eq f hw0 hw1.le
    · exact ⟨a, ⟨ha_mem.1, ha_mem.2.trans hvw.le⟩, rfl⟩
    · exact haCold
  have hHeq : HSep f w u = HSep f w a :=
    (HSep_eq_of_mem_DComp f hv.le hvw.le haK huD).1
  have hH_all : HSep (stopMap2 w.toNNReal f) w u = HClass f w a := by
    rw [HSep_stopMap2_eq f hw0 (hu_mem.2.trans hvw.le), hHeq, HSep_eq_HClass_of_nonneg f hw0 a]
  have hD_sub : DComp f v (X f a) ⊆ HClass f w a := by
    calc DComp f v (X f a)
        ⊆ RSep (T f v) (X f a) := DComp_subset_RSep f hv.le haK
      _ = RClass (T f v) (X f a) := (RClass_eq_RSep (continuous_X f) hv.le (X f a)).symm
      _ ⊆ RClass (T f w) (X f a) := RClass_mono_T f hvw.le (X f a)
  have hK_bdd : Bornology.IsBounded (HClass f w a) :=
    (isCompact_RClass (continuous_X f) hw0 (X f a)).isBounded
  refine ⟨hu_mem, ?_, ?_, ?_⟩
  · rw [hH_all]
    exact haDiam.trans (Metric.diam_mono hD_sub hK_bdd)
  · rw [hH_all, suffix_image_eq f hw0 hw1.le]
    exact haCold
  · rw [hH_all, X_stop_add_shift_end f hw0 hw1.le, ← hfreeze]
    exact haHit

private lemma mem_envDouble_of_cold_mem_DComp
    (f : Ω) {v w d r s t u₁ u₂ : ℝ} (hv : 0 < v) (hvw : v < w) (hw1 : w < 1)
    (hs_mem : s ∈ Set.Icc (0 : ℝ) v) (ht_mem : t ∈ Set.Icc (0 : ℝ) v)
    (hsK : X f s ∈ KSet (T f v)) (htK : X f t ∈ KSet (T f v))
    (hsDiam : d ≤ Metric.diam (DComp f v (X f s)))
    (htDiam : d ≤ Metric.diam (DComp f v (X f t)))
    (hsHit : (HClass f 1 s ∩ Metric.closedBall (X f 1) r).Nonempty)
    (htHit : (HClass f 1 t ∩ Metric.closedBall (X f 1) r).Nonempty)
    (hne1 : HClass f 1 s ≠ HClass f 1 t)
    (hsCold : Disjoint (HClass f w s) (X f '' Set.Icc w 1))
    (htCold : Disjoint (HClass f w t) (X f '' Set.Icc w 1))
    (hu₁_mem : u₁ ∈ Set.Icc (0 : ℝ) v) (hu₂_mem : u₂ ∈ Set.Icc (0 : ℝ) v)
    (hu₁D : X f u₁ ∈ DComp f v (X f s)) (hu₂D : X f u₂ ∈ DComp f v (X f t)) :
    envDouble v w d r (stopMap2 w.toNNReal f) u₁ u₂ (shiftMap2 w.toNNReal f) := by
  have hw0 : 0 ≤ w := le_trans hv.le hvw.le
  have h1 := mem_envSingle_of_cold_mem_DComp f hv hvw hw1 hs_mem hsK hsDiam hsHit hsCold hu₁_mem hu₁D
  have h2 := mem_envSingle_of_cold_mem_DComp f hv hvw hw1 ht_mem htK htDiam htHit htCold hu₂_mem hu₂D
  have hs_freeze : HClass f 1 s = HClass f w s :=
    frozen_class_eq f hw0 hw1.le ⟨s, ⟨hs_mem.1, hs_mem.2.trans hvw.le⟩, rfl⟩ hsCold
  have ht_freeze : HClass f 1 t = HClass f w t :=
    frozen_class_eq f hw0 hw1.le ⟨t, ⟨ht_mem.1, ht_mem.2.trans hvw.le⟩, rfl⟩ htCold
  have hEq1 := HSep_eq_of_mem_DComp f hv.le hvw.le hsK hu₁D
  have hEq2 := HSep_eq_of_mem_DComp f hv.le hvw.le htK hu₂D
  have hK1 : X (stopMap2 w.toNNReal f) u₁ ∈ KSet (T (stopMap2 w.toNNReal f) w) := by
    rw [T_stopMap2_eq f hw0,
      X_stopMap2_of_le w.toNNReal f (by simpa [Real.coe_toNNReal w hw0] using hu₁_mem.2.trans hvw.le)]
    exact hEq1.2
  have hK2 : X (stopMap2 w.toNNReal f) u₂ ∈ KSet (T (stopMap2 w.toNNReal f) w) := by
    rw [T_stopMap2_eq f hw0,
      X_stopMap2_of_le w.toNNReal f (by simpa [Real.coe_toNNReal w hw0] using hu₂_mem.2.trans hvw.le)]
    exact hEq2.2
  have hne_w : HSep (stopMap2 w.toNNReal f) w u₁ ≠ HSep (stopMap2 w.toNNReal f) w u₂ := by
    rw [HSep_stopMap2_eq f hw0 (hu₁_mem.2.trans hvw.le),
      HSep_stopMap2_eq f hw0 (hu₂_mem.2.trans hvw.le),
      hEq1.1, hEq2.1,
      HSep_eq_HClass_of_nonneg f hw0 s, HSep_eq_HClass_of_nonneg f hw0 t,
      ← hs_freeze, ← ht_freeze]
    exact hne1
  exact ⟨hu₁_mem, hu₂_mem, hK1, hK2, h1.2.1, h2.2.1, hne_w, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2⟩

private lemma envSingle_inner_bound
    {P : Measure F} [IsProbabilityMeasure P]
    {w d r C₀ C₁ : ℝ} (hw0 : 0 ≤ w) (_hw1 : w < 1) (_hd : 0 < d) (_hr : 0 < r)
    (_hC₀ : 0 < C₀) (_hC₁ : 0 < C₁)
    (hsingle : ∀ (K : Set ℂ), IsCompact K → IsConnected K → d ≤ Metric.diam K →
      ∀ (R_K : ℝ), 0 ≤ R_K → (∀ z ∈ K, ‖z‖ ≤ R_K) →
      ∀ (z₀ : ℂ),
        (P.prod P).real {g : Ω |
          Disjoint K ((fun t => z₀ + X g t) '' Set.Icc (0 : ℝ) (1 - w)) ∧
          (K ∩ Metric.closedBall (z₀ + X g (1 - w)) r).Nonempty}
        ≤ C₀ * (R_K ^ 2 + C₁) * r ^ 2)
    (v : ℝ) (hvw : v < w) (f_w : Ω) (u : ℝ) :
    (P.prod P) {g : Ω | envSingle v w d r f_w u g}
      ≤ ENNReal.ofReal (C₀ * (traceRadius w f_w ^ 2 + C₁) * r ^ 2) := by
  by_cases hcond : u ∈ Set.Icc (0 : ℝ) v ∧ d ≤ Metric.diam (HSep f_w w u)
  · have hmemT : X f_w u ∈ T f_w w := ⟨u, ⟨hcond.1.1, hcond.1.2.trans hvw.le⟩, rfl⟩
    have hEq : HSep f_w w u = RClass (T f_w w) (X f_w u) := HSep_eq_HClass_of_nonneg f_w hw0 u
    have hKcomp : IsCompact (HSep f_w w u) := hEq ▸ isCompact_RClass (continuous_X f_w) hw0 (X f_w u)
    have hKconn : IsConnected (HSep f_w w u) := hEq ▸ isConnected_RClass (continuous_X f_w) hw0 hmemT
    have hRK_nonneg : 0 ≤ traceRadius w f_w := traceRadius_nonneg f_w hw0
    have hRK_bd : ∀ z ∈ HSep f_w w u, ‖z‖ ≤ traceRadius w f_w := by
      intro z hz
      rcases hz.2.1 with ⟨t, ht, rfl⟩
      exact norm_le_traceRadius f_w ht
    have hsub : {g : Ω | envSingle v w d r f_w u g} ⊆
        {g : Ω | Disjoint (HSep f_w w u) ((fun t => X f_w w + X g t) '' Set.Icc (0 : ℝ) (1 - w)) ∧
          (HSep f_w w u ∩ Metric.closedBall (X f_w w + X g (1 - w)) r).Nonempty} :=
      fun g hg => ⟨hg.2.2.1, hg.2.2.2⟩
    have hbd := hsingle (HSep f_w w u) hKcomp hKconn hcond.2 (traceRadius w f_w) hRK_nonneg hRK_bd (X f_w w)
    have hle : (P.prod P).real {g : Ω | envSingle v w d r f_w u g} ≤
        C₀ * (traceRadius w f_w ^ 2 + C₁) * r ^ 2 :=
      le_trans (measureReal_mono hsub) hbd
    have hfin : (P.prod P) {g : Ω | envSingle v w d r f_w u g} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hle
  · have hemp : {g : Ω | envSingle v w d r f_w u g} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hg
      exact hcond ⟨hg.1, hg.2.1⟩
    rw [hemp, measure_empty]
    exact bot_le

private lemma frozen_targets_part1
    {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {v w d m : ℝ} (hv : 0 < v) (hvw : v < w) (hw1 : w < 1) (hd : 0 < d) (hm : 0 < m) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → pFun (P.prod P) v w d m 1 r ≤ C := by
  have hw0 : 0 ≤ w := le_trans hv.le hvw.le
  have hT : 0 < 1 - w := sub_pos.mpr hw1
  obtain ⟨C₀, C₁, δ, hC₀, hC₁, hδ, hsingle⟩ := single_target_near_hit_bound hB hT hd
  set μ : Measure Ω := P.prod P
  set w_nn : ℝ≥0 := w.toNNReal
  set μ_w : Measure Ω := μ.map (stopMap2 w_nn)
  set ν₁ : Measure ℝ := L_real.restrict (Set.Icc (0 : ℝ) v)
  have : IsProbabilityMeasure μ_w :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap2 w_nn)
      (measurable_stopMap2 w_nn).aemeasurable).mpr inferInstance
  have : IsFiniteMeasure ν₁ := ⟨by simp [ν₁, L_real]⟩
  have hint : Integrable (fun f : Ω => (traceRadius w f) ^ 2) μ :=
    integrable_traceRadius_sq hB hw0
  set I_rad : ℝ := ∫ f : Ω, (traceRadius w f) ^ 2 ∂μ
  have hI_nonneg : 0 ≤ I_rad := integral_nonneg (fun f => sq_nonneg _)
  refine ⟨(v / m) * (C₀ * (I_rad + C₁)), δ, hδ, fun r hr0 hrδ => ?_⟩
  set S_env : Set ((Ω × ℝ) × Ω) := {p | envSingle v w d r p.1.1 p.1.2 p.2}
  have hS_meas : MeasurableSet S_env := measurableSet_envSingle v w d r hv hvw hw1 hd hr0
  let Φ : Ω → Ω × Ω := fun f => (stopMap2 w_nn f, shiftMap2 w_nn f)
  have hΦ_meas : Measurable Φ := (measurable_stopMap2 w_nn).prodMk (measurable_shiftMap2 w_nn)
  let ind : (Ω × Ω) → ℝ → ℝ≥0∞ := fun fg u =>
    Set.indicator S_env (fun _ => (1 : ℝ≥0∞)) ((fg.1, u), fg.2)
  have hind_meas : Measurable (Function.uncurry ind) := by
    have hcomp : Measurable (fun q : (Ω × Ω) × ℝ => ((q.1.1, q.2), q.1.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
    exact (measurable_const.indicator hS_meas).comp hcomp
  let G_f : Ω → ℝ≥0∞ := fun f => ∫⁻ u, ind (Φ f) u ∂ν₁
  have hG_meas : Measurable G_f := (hind_meas.lintegral_prod_right').comp hΦ_meas
  have hsub : evSet v w d m r 1 ⊆ {f : Ω | ENNReal.ofReal m ≤ G_f f} := by
    intro f hf
    rcases hf with ⟨s, t, hs_mem, ht_mem, hst_prop, _, _, hcases⟩
    have hcold : Disjoint (HClass f w s) (X f '' Set.Icc w 1) ∨
        Disjoint (HClass f w t) (X f '' Set.Icc w 1) := by
      rcases hcases with h0 | ⟨_, hc⟩ | ⟨h2, _⟩
      · omega
      · exact hc
      · omega
    have hex_a : ∃ a ∈ ({s, t} : Set ℝ), a ∈ Set.Icc (0 : ℝ) v ∧
        Disjoint (HClass f w a) (X f '' Set.Icc w 1) := by
      rcases hcold with hs | ht
      · exact ⟨s, Set.mem_insert s {t}, hs_mem, hs⟩
      · exact ⟨t, Set.mem_insert_of_mem s (Set.mem_singleton t), ht_mem, ht⟩
    rcases hex_a with ⟨a, ha_st, ha_mem, ha_cold⟩
    obtain ⟨haK, haMass, haDiam, haHit⟩ := hst_prop a ha_st
    have hA_sub : {u : ℝ | u ∈ Set.Icc (0 : ℝ) v ∧ X f u ∈ DComp f v (X f a)} ⊆
        {u : ℝ | u ∈ Set.Icc (0 : ℝ) v ∧ envSingle v w d r (stopMap2 w_nn f) u (shiftMap2 w_nn f)} := by
      rintro u ⟨hu_mem, huD⟩
      exact ⟨hu_mem, mem_envSingle_of_cold_mem_DComp f hv hvw hw1 ha_mem haK haDiam haHit ha_cold hu_mem huD⟩
    have hA_fin : occMass f v (DComp f v (X f a)) ≠ ⊤ := by
      have hle : occMass f v (DComp f v (X f a)) ≤ L_real (Set.Icc (0 : ℝ) v) :=
        measure_mono (fun u hu => hu.1)
      have hfin : L_real (Set.Icc (0 : ℝ) v) ≠ ⊤ := by simp [L_real]
      exact ne_top_of_le_ne_top hfin hle
    have hm_le : ENNReal.ofReal m ≤ occMass f v (DComp f v (X f a)) := by
      rw [← ENNReal.ofReal_toReal hA_fin]
      exact ENNReal.ofReal_le_ofReal haMass
    have hind_eq : G_f f = ν₁ {u : ℝ | envSingle v w d r (stopMap2 w_nn f) u (shiftMap2 w_nn f)} := by
      have hmeas_u : MeasurableSet {u : ℝ | envSingle v w d r (stopMap2 w_nn f) u (shiftMap2 w_nn f)} := by
        have hmap : Measurable (fun u : ℝ => ((stopMap2 w_nn f, u), shiftMap2 w_nn f)) :=
          (measurable_const.prodMk measurable_id).prodMk measurable_const
        exact hmap hS_meas
      have hfun : (fun u => ind (Φ f) u) =
          Set.indicator {u : ℝ | envSingle v w d r (stopMap2 w_nn f) u (shiftMap2 w_nn f)} (fun _ => 1) := by
        ext u
        by_cases h : envSingle v w d r (stopMap2 w_nn f) u (shiftMap2 w_nn f) <;>
          simp [ind, Φ, S_env, h]
      simp only [G_f, hfun, lintegral_indicator hmeas_u, lintegral_const, one_mul, Measure.restrict_apply_univ]
    have hν₁_eq : ν₁ {u : ℝ | envSingle v w d r (stopMap2 w_nn f) u (shiftMap2 w_nn f)} =
        L_real {u : ℝ | u ∈ Set.Icc (0 : ℝ) v ∧ envSingle v w d r (stopMap2 w_nn f) u (shiftMap2 w_nn f)} := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      congr 1
      ext u
      simp [and_comm]
    calc ENNReal.ofReal m
        ≤ occMass f v (DComp f v (X f a)) := hm_le
      _ ≤ L_real {u : ℝ | u ∈ Set.Icc (0 : ℝ) v ∧ envSingle v w d r (stopMap2 w_nn f) u (shiftMap2 w_nn f)} :=
          measure_mono hA_sub
      _ = G_f f := by rw [hind_eq, hν₁_eq]
  have hmarkov : ENNReal.ofReal m * μ (evSet v w d m r 1) ≤ ∫⁻ f, G_f f ∂μ := by
    calc ENNReal.ofReal m * μ (evSet v w d m r 1)
        ≤ ENNReal.ofReal m * μ {f : Ω | ENNReal.ofReal m ≤ G_f f} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ f, G_f f ∂μ := mul_meas_ge_le_lintegral hG_meas (ENNReal.ofReal m)
  have hswap : ∫⁻ f, G_f f ∂μ =
      ∫⁻ f_w, (∫⁻ u, μ {g : Ω | envSingle v w d r f_w u g} ∂ν₁) ∂μ_w := by
    have hmeas_int : Measurable (fun p : Ω × Ω => ∫⁻ u, ind p u ∂ν₁) :=
      hind_meas.lintegral_prod_right'
    have h1 : ∫⁻ f, G_f f ∂μ = ∫⁻ p, (∫⁻ u, ind p u ∂ν₁) ∂(μ.map Φ) := by
      exact (lintegral_map hmeas_int hΦ_meas).symm
    rw [h1, map_stopMap2_shiftMap2 hB.toIsPreBrownianReal w_nn,
      lintegral_prod _ hmeas_int.aemeasurable]
    refine lintegral_congr fun f_w => ?_
    have hmeas_gu : Measurable (fun q : Ω × ℝ => ind (f_w, q.1) q.2) := by
      have hm1 : Measurable (fun q : Ω × ℝ => ((f_w, q.2), q.1)) :=
        (measurable_const.prodMk measurable_snd).prodMk measurable_fst
      exact (measurable_const.indicator hS_meas).comp hm1
    rw [lintegral_lintegral_swap hmeas_gu.aemeasurable]
    refine lintegral_congr fun u => ?_
    have hmeas_g : MeasurableSet {g : Ω | envSingle v w d r f_w u g} := by
      have hm2 : Measurable (fun g : Ω => ((f_w, u), g)) := measurable_const.prodMk measurable_id
      exact hm2 hS_meas
    have hfun : (fun g => ind (f_w, g) u) =
        Set.indicator {g : Ω | envSingle v w d r f_w u g} (fun _ => 1) := by
      ext g
      by_cases h : envSingle v w d r f_w u g <;> simp [ind, S_env, h]
    rw [hfun, lintegral_indicator hmeas_g, lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hbound_int : ∫⁻ f_w, (∫⁻ u, μ {g : Ω | envSingle v w d r f_w u g} ∂ν₁) ∂μ_w ≤
      ENNReal.ofReal v * ∫⁻ f, ENNReal.ofReal (C₀ * (traceRadius w f ^ 2 + C₁) * r ^ 2) ∂μ := by
    have hinner : ∀ f_w : Ω,
        ∫⁻ u, μ {g : Ω | envSingle v w d r f_w u g} ∂ν₁ ≤
          ENNReal.ofReal v * ENNReal.ofReal (C₀ * (traceRadius w f_w ^ 2 + C₁) * r ^ 2) := by
      intro f_w
      calc ∫⁻ u, μ {g : Ω | envSingle v w d r f_w u g} ∂ν₁
          ≤ ∫⁻ _u, ENNReal.ofReal (C₀ * (traceRadius w f_w ^ 2 + C₁) * r ^ 2) ∂ν₁ :=
            lintegral_mono fun u =>
              envSingle_inner_bound hw0 hw1 hd hr0 hC₀ hC₁
                (fun K h1 h2 h3 R h4 h5 z₀ => hsingle K h1 h2 h3 R h4 h5 z₀ r hr0 hrδ)
                v hvw f_w u
        _ = ENNReal.ofReal (C₀ * (traceRadius w f_w ^ 2 + C₁) * r ^ 2) * ν₁ Set.univ :=
            lintegral_const _
        _ = ENNReal.ofReal v * ENNReal.ofReal (C₀ * (traceRadius w f_w ^ 2 + C₁) * r ^ 2) := by
            rw [mul_comm]
            congr 1
            simp [ν₁, L_real]
    have hstep1 : ∫⁻ f_w, (∫⁻ u, μ {g : Ω | envSingle v w d r f_w u g} ∂ν₁) ∂μ_w ≤
        ∫⁻ f_w, ENNReal.ofReal v * ENNReal.ofReal (C₀ * (traceRadius w f_w ^ 2 + C₁) * r ^ 2) ∂μ_w :=
      lintegral_mono hinner
    have hm_rad : Measurable (fun f_w : Ω => ENNReal.ofReal (C₀ * (traceRadius w f_w ^ 2 + C₁) * r ^ 2)) :=
      (((((measurable_traceRadius hw0).pow_const 2).add_const C₁).const_mul C₀).mul_const (r ^ 2)).ennreal_ofReal
    rw [lintegral_const_mul _ hm_rad] at hstep1
    refine hstep1.trans_eq ?_
    congr 1
    rw [lintegral_map hm_rad (measurable_stopMap2 w_nn)]
    refine lintegral_congr fun f => ?_
    rw [traceRadius_stopMap2_eq f hw0]
  have hRHS_eq : ∫⁻ f, ENNReal.ofReal (C₀ * (traceRadius w f ^ 2 + C₁) * r ^ 2) ∂μ =
      ENNReal.ofReal (C₀ * (I_rad + C₁) * r ^ 2) := by
    have hint_full : Integrable (fun f : Ω => C₀ * (traceRadius w f ^ 2 + C₁) * r ^ 2) μ :=
      ((hint.add (integrable_const C₁)).const_mul C₀).mul_const (r ^ 2)
    have hnn : ∀ f : Ω, 0 ≤ C₀ * (traceRadius w f ^ 2 + C₁) * r ^ 2 := fun f => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_full (Filter.Eventually.of_forall hnn)]
    congr 1
    rw [integral_mul_const, integral_const_mul, integral_add hint (integrable_const C₁),
      integral_const, probReal_univ, one_smul]
  have hmain_enn : ENNReal.ofReal m * μ (evSet v w d m r 1) ≤
      ENNReal.ofReal (v * (C₀ * (I_rad + C₁) * r ^ 2)) := by
    have h1 := hmarkov.trans (hswap ▸ hbound_int)
    rw [hRHS_eq, ← ENNReal.ofReal_mul hv.le] at h1
    exact h1
  have hmain_real : m * μ.real (evSet v w d m r 1) ≤ v * (C₀ * (I_rad + C₁) * r ^ 2) := by
    have hfin_ev : μ (evSet v w d m r 1) ≠ ⊤ := measure_ne_top _ _
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le,
      ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  unfold pFun
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  rw [div_le_iff₀ hr2]
  have hm_pos : (0 : ℝ) < m := hm
  have hdiv : μ.real (evSet v w d m r 1) ≤ (v / m) * (C₀ * (I_rad + C₁) * r ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos, mul_comm]
    exact hmain_real
  linarith [hdiv]

private lemma frozen_targets_part2
    {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {v w d m : ℝ} (hv : 0 < v) (hvw : v < w) (hw1 : w < 1) (hd : 0 < d) (hm : 0 < m) :
    Filter.Tendsto (pFun (P.prod P) v w d m 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hw0 : 0 ≤ w := le_trans hv.le hvw.le
  have hT : 0 < 1 - w := sub_pos.mpr hw1
  obtain ⟨C₀, C₁, δ, hC₀, hC₁, hδ, hsingle⟩ := single_target_near_hit_bound hB hT hd
  set μ : Measure Ω := P.prod P
  set w_nn : ℝ≥0 := w.toNNReal
  set μ_w : Measure Ω := μ.map (stopMap2 w_nn)
  set ν₁ : Measure ℝ := L_real.restrict (Set.Icc (0 : ℝ) v)
  set ν₂ : Measure (ℝ × ℝ) := ν₁.prod ν₁
  set μ_prod : Measure (Ω × (ℝ × ℝ)) := μ_w.prod ν₂
  have : IsProbabilityMeasure μ_w :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap2 w_nn)
      (measurable_stopMap2 w_nn).aemeasurable).mpr inferInstance
  have : IsFiniteMeasure ν₁ := ⟨by simp [ν₁, L_real]⟩
  have : IsFiniteMeasure ν₂ := inferInstance
  have : IsFiniteMeasure μ_prod := inferInstance
  let boundFn : Ω × (ℝ × ℝ) → ℝ := fun q => C₀ * (traceRadius w q.1 ^ 2 + C₁)
  have hbound_int : Integrable boundFn μ_prod := by
    have hint_w : Integrable (fun f_w : Ω => C₀ * (traceRadius w f_w ^ 2 + C₁)) μ_w := by
      have hint_orig : Integrable (fun f : Ω => C₀ * (traceRadius w f ^ 2 + C₁)) μ :=
        ((integrable_traceRadius_sq hB hw0).add (integrable_const C₁)).const_mul C₀
      have hmeas_b : Measurable (fun f_w : Ω => C₀ * (traceRadius w f_w ^ 2 + C₁)) :=
        (((measurable_traceRadius hw0).pow_const 2).add measurable_const).const_mul C₀
      rw [integrable_map_measure hmeas_b.aestronglyMeasurable (measurable_stopMap2 w_nn).aemeasurable]
      exact hint_orig.congr (Filter.Eventually.of_forall fun f => by
        dsimp only [Function.comp]
        rw [traceRadius_stopMap2_eq f hw0])
    have hcomp := hint_w.comp_fst (ν := ν₂)
    exact hcomp
  let F_int : ℝ → Ω × (ℝ × ℝ) → ℝ := fun r q =>
    if 0 < r then μ.real {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} / r ^ 2 else 0
  have hF_meas : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), AEStronglyMeasurable (F_int r) μ_prod := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have hS_meas : MeasurableSet {p : (Ω × (ℝ × ℝ)) × Ω | envDouble v w d r p.1.1 p.1.2.1 p.1.2.2 p.2} :=
      measurableSet_envDouble v w d r hv hvw hw1 hd hr0
    have hmeas_lint : Measurable (fun q : Ω × (ℝ × ℝ) =>
        μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g}) := by
      have hind : Measurable (Set.indicator {p : (Ω × (ℝ × ℝ)) × Ω | envDouble v w d r p.1.1 p.1.2.1 p.1.2.2 p.2} (fun _ => (1 : ℝ≥0∞))) :=
        measurable_const.indicator hS_meas
      have h1 := hind.lintegral_prod_right' (ν := μ)
      have heq1 : (fun q : Ω × (ℝ × ℝ) => μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g}) =
          (fun q : Ω × (ℝ × ℝ) => ∫⁻ g, Set.indicator {p : (Ω × (ℝ × ℝ)) × Ω | envDouble v w d r p.1.1 p.1.2.1 p.1.2.2 p.2} (fun _ => (1 : ℝ≥0∞)) (q, g) ∂μ) := by
        ext q
        have hmg : MeasurableSet {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} :=
          (show Measurable (fun g : Ω => (q, g)) from measurable_const.prodMk measurable_id) hS_meas
        have hfun : (fun g => Set.indicator {p : (Ω × (ℝ × ℝ)) × Ω | envDouble v w d r p.1.1 p.1.2.1 p.1.2.2 p.2}
            (fun _ => (1 : ℝ≥0∞)) (q, g)) =
            Set.indicator {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} (fun _ => 1) := by
          ext g
          by_cases h : envDouble v w d r q.1 q.2.1 q.2.2 g <;> simp [h]
        simp [hfun, lintegral_indicator hmg, lintegral_const]
      rw [heq1]
      exact h1
    have hmeas_F : Measurable (F_int r) := by
      have heq : F_int r = fun q => (μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g}).toReal / r ^ 2 := by
        ext q; simp [F_int, hr0, Measure.real]
      rw [heq]
      exact hmeas_lint.ennreal_toReal.div_const (r ^ 2)
    exact hmeas_F.aestronglyMeasurable
  have hF_dom : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ q ∂μ_prod, ‖F_int r q‖ ≤ boundFn q := by
    have hIoo : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT hδ
    filter_upwards [hIoo] with r hr
    refine Filter.Eventually.of_forall fun q => ?_
    have hr0 : 0 < r := hr.1
    have hrδ : r < δ := hr.2
    have hnonneg : 0 ≤ F_int r q := by
      simp only [F_int, hr0, ite_true]
      positivity
    rw [Real.norm_of_nonneg hnonneg]
    simp only [F_int, hr0, ite_true]
    rw [div_le_iff₀ (sq_pos_of_pos hr0)]
    have hsub : {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} ⊆
        {g : Ω | envSingle v w d r q.1 q.2.1 g} :=
      fun g hg => ⟨hg.1, hg.2.2.2.2.1, hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1⟩
    have hle_enn : μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} ≤
        ENNReal.ofReal (C₀ * (traceRadius w q.1 ^ 2 + C₁) * r ^ 2) :=
      (measure_mono hsub).trans (envSingle_inner_bound hw0 hw1 hd hr0 hC₀ hC₁
        (fun K h1 h2 h3 R h4 h5 z₀ => hsingle K h1 h2 h3 R h4 h5 z₀ r hr0 hrδ)
        v hvw q.1 q.2.1)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  have hF_lim : ∀ᵐ q ∂μ_prod, Filter.Tendsto (fun r => F_int r q) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    refine Filter.Eventually.of_forall fun q => ?_
    rcases q with ⟨f_w, u₁, u₂⟩
    by_cases hcond : u₁ ∈ Set.Icc (0 : ℝ) v ∧ u₂ ∈ Set.Icc (0 : ℝ) v ∧
        X f_w u₁ ∈ KSet (T f_w w) ∧ X f_w u₂ ∈ KSet (T f_w w) ∧
        d ≤ Metric.diam (HSep f_w w u₁) ∧ d ≤ Metric.diam (HSep f_w w u₂) ∧
        HSep f_w w u₁ ≠ HSep f_w w u₂
    · obtain ⟨hu₁, hu₂, hK1, hK2, hd1, hd2, hne⟩ := hcond
      have hEq1 : HSep f_w w u₁ = RClass (T f_w w) (X f_w u₁) := HSep_eq_HClass_of_nonneg f_w hw0 u₁
      have hEq2 : HSep f_w w u₂ = RClass (T f_w w) (X f_w u₂) := HSep_eq_HClass_of_nonneg f_w hw0 u₂
      have hcomp1 : IsCompact (HSep f_w w u₁) := hEq1 ▸ isCompact_RClass (continuous_X f_w) hw0 (X f_w u₁)
      have hcomp2 : IsCompact (HSep f_w w u₂) := hEq2 ▸ isCompact_RClass (continuous_X f_w) hw0 (X f_w u₂)
      have hconn1 : IsConnected (HSep f_w w u₁) :=
        hEq1 ▸ isConnected_RClass (continuous_X f_w) hw0 ⟨u₁, ⟨hu₁.1, hu₁.2.trans hvw.le⟩, rfl⟩
      have hconn2 : IsConnected (HSep f_w w u₂) :=
        hEq2 ▸ isConnected_RClass (continuous_X f_w) hw0 ⟨u₂, ⟨hu₂.1, hu₂.2.trans hvw.le⟩, rfl⟩
      have hfin : (HSep f_w w u₁ ∩ HSep f_w w u₂).Finite :=
        finite_inter_RSep_of_ne (continuous_X f_w) hw0 hK1 hK2 hne
      have htend := double_target_near_hit_tendsto_zero hB hT hd hcomp1 hconn1 hd1 hcomp2 hconn2 hd2 hfin (X f_w w)
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      simp only [F_int, hr0, ite_true]
      congr 2
      ext g
      simp only [Set.mem_ofPred_eq, envDouble]
      exact ⟨fun ⟨a, b, c, e⟩ => ⟨hu₁, hu₂, hK1, hK2, hd1, hd2, hne, a, b, c, e⟩,
        fun h => ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      have hemp : {g : Ω | envDouble v w d r f_w u₁ u₂ g} = ∅ := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hg
        exact hcond ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1⟩
      simp [F_int, hr0, hemp]
  have hint_tendsto : Filter.Tendsto (fun r => (1 / m ^ 2) * ∫ q, F_int r q ∂μ_prod)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have h0 := tendsto_integral_filter_of_dominated_convergence boundFn hF_meas hF_dom hbound_int hF_lim
    have hmul := h0.const_mul (1 / m ^ 2)
    simpa using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hint_tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    unfold pFun
    positivity
  · have hIoo : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hδ
    filter_upwards [hIoo] with r hr
    have hr0 : 0 < r := hr.1
    have hrδ : r < δ := hr.2
    set S_env : Set ((Ω × (ℝ × ℝ)) × Ω) := {p | envDouble v w d r p.1.1 p.1.2.1 p.1.2.2 p.2}
    have hS_meas : MeasurableSet S_env := measurableSet_envDouble v w d r hv hvw hw1 hd hr0
    let Φ : Ω → Ω × Ω := fun f => (stopMap2 w_nn f, shiftMap2 w_nn f)
    have hΦ_meas : Measurable Φ := (measurable_stopMap2 w_nn).prodMk (measurable_shiftMap2 w_nn)
    let ind : (Ω × Ω) → (ℝ × ℝ) → ℝ≥0∞ := fun fg u =>
      Set.indicator S_env (fun _ => (1 : ℝ≥0∞)) ((fg.1, u), fg.2)
    have hind_meas : Measurable (Function.uncurry ind) := by
      have hcomp : Measurable (fun q : (Ω × Ω) × (ℝ × ℝ) => ((q.1.1, q.2), q.1.2)) :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)
      exact (measurable_const.indicator hS_meas).comp hcomp
    let G_f : Ω → ℝ≥0∞ := fun f => ∫⁻ u, ind (Φ f) u ∂ν₂
    have hG_meas : Measurable G_f := (hind_meas.lintegral_prod_right').comp hΦ_meas
    have hsub : evSet v w d m r 2 ⊆ {f : Ω | ENNReal.ofReal (m ^ 2) ≤ G_f f} := by
      intro f hf
      rcases hf with ⟨s, t, hs_mem, ht_mem, hst_prop, _, hne1, hcases⟩
      have hcold : Disjoint (HClass f w s) (X f '' Set.Icc w 1) ∧
          Disjoint (HClass f w t) (X f '' Set.Icc w 1) := by
        rcases hcases with h0 | ⟨h1, _⟩ | ⟨_, hc⟩
        · omega
        · omega
        · exact hc
      obtain ⟨hsK, hsMass, hsDiam, hsHit⟩ := hst_prop s (Set.mem_insert s {t})
      obtain ⟨htK, htMass, htDiam, htHit⟩ := hst_prop t (Set.mem_insert_of_mem s (Set.mem_singleton t))
      let A_s : Set ℝ := {u : ℝ | u ∈ Set.Icc (0 : ℝ) v ∧ X f u ∈ DComp f v (X f s)}
      let A_t : Set ℝ := {u : ℝ | u ∈ Set.Icc (0 : ℝ) v ∧ X f u ∈ DComp f v (X f t)}
      have hAs_fin : L_real A_s ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [L_real]) (measure_mono (fun u hu => hu.1))
      have hAt_fin : L_real A_t ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [L_real]) (measure_mono (fun u hu => hu.1))
      have hm_s : ENNReal.ofReal m ≤ L_real A_s := by
        rw [← ENNReal.ofReal_toReal hAs_fin]; exact ENNReal.ofReal_le_ofReal hsMass
      have hm_t : ENNReal.ofReal m ≤ L_real A_t := by
        rw [← ENNReal.ofReal_toReal hAt_fin]; exact ENNReal.ofReal_le_ofReal htMass
      have hprod_sub : A_s ×ˢ A_t ⊆
          {u : ℝ × ℝ | u.1 ∈ Set.Icc (0 : ℝ) v ∧ u.2 ∈ Set.Icc (0 : ℝ) v ∧
            envDouble v w d r (stopMap2 w_nn f) u.1 u.2 (shiftMap2 w_nn f)} := by
        rintro ⟨u₁, u₂⟩ ⟨⟨hu₁, hu₁D⟩, ⟨hu₂, hu₂D⟩⟩
        exact ⟨hu₁, hu₂, mem_envDouble_of_cold_mem_DComp f hv hvw hw1 hs_mem ht_mem
          hsK htK hsDiam htDiam hsHit htHit hne1 hcold.1 hcold.2 hu₁ hu₂ hu₁D hu₂D⟩
      have hmeas_u : MeasurableSet {u : ℝ × ℝ | envDouble v w d r (stopMap2 w_nn f) u.1 u.2 (shiftMap2 w_nn f)} := by
        have hmap : Measurable (fun u : ℝ × ℝ => ((stopMap2 w_nn f, u), shiftMap2 w_nn f)) :=
          (measurable_const.prodMk measurable_id).prodMk measurable_const
        exact hmap hS_meas
      have hind_eq : G_f f = ν₂ {u : ℝ × ℝ | envDouble v w d r (stopMap2 w_nn f) u.1 u.2 (shiftMap2 w_nn f)} := by
        have hfun : (fun u => ind (Φ f) u) =
            Set.indicator {u : ℝ × ℝ | envDouble v w d r (stopMap2 w_nn f) u.1 u.2 (shiftMap2 w_nn f)} (fun _ => 1) := by
          ext u
          by_cases h : envDouble v w d r (stopMap2 w_nn f) u.1 u.2 (shiftMap2 w_nn f) <;>
            simp [ind, Φ, S_env, h]
        simp only [G_f, hfun, lintegral_indicator hmeas_u, lintegral_const, one_mul, Measure.restrict_apply_univ]
      have hν₂_eq : ν₂ {u : ℝ × ℝ | envDouble v w d r (stopMap2 w_nn f) u.1 u.2 (shiftMap2 w_nn f)} =
          (L_real.prod L_real) {u : ℝ × ℝ | u.1 ∈ Set.Icc (0 : ℝ) v ∧ u.2 ∈ Set.Icc (0 : ℝ) v ∧
            envDouble v w d r (stopMap2 w_nn f) u.1 u.2 (shiftMap2 w_nn f)} := by
        have hprod_res : ν₂ = (L_real.prod L_real).restrict (Set.Icc (0 : ℝ) v ×ˢ Set.Icc (0 : ℝ) v) := by
          simp [ν₂, ν₁, Measure.prod_restrict]
        rw [hprod_res, Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc)]
        congr 1
        ext ⟨u₁, u₂⟩
        simp [and_assoc, and_comm, and_left_comm]
      calc ENNReal.ofReal (m ^ 2)
          = ENNReal.ofReal m * ENNReal.ofReal m := by rw [sq, ENNReal.ofReal_mul hm.le]
        _ ≤ L_real A_s * L_real A_t := mul_le_mul' hm_s hm_t
        _ = (L_real.prod L_real) (A_s ×ˢ A_t) := (Measure.prod_prod A_s A_t).symm
        _ ≤ (L_real.prod L_real) {u : ℝ × ℝ | u.1 ∈ Set.Icc (0 : ℝ) v ∧ u.2 ∈ Set.Icc (0 : ℝ) v ∧
              envDouble v w d r (stopMap2 w_nn f) u.1 u.2 (shiftMap2 w_nn f)} :=
            measure_mono hprod_sub
        _ = G_f f := by rw [hind_eq, hν₂_eq]
    have hmarkov : ENNReal.ofReal (m ^ 2) * μ (evSet v w d m r 2) ≤ ∫⁻ f, G_f f ∂μ :=
      (mul_le_mul_right (measure_mono hsub) _).trans (mul_meas_ge_le_lintegral hG_meas _)
    have hswap : ∫⁻ f, G_f f ∂μ =
        ∫⁻ q, μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} ∂μ_prod := by
      have hmeas_int : Measurable (fun p : Ω × Ω => ∫⁻ u, ind p u ∂ν₂) :=
        hind_meas.lintegral_prod_right'
      have h1 : ∫⁻ f, G_f f ∂μ = ∫⁻ p, (∫⁻ u, ind p u ∂ν₂) ∂(μ.map Φ) := by
        exact (lintegral_map hmeas_int hΦ_meas).symm
      rw [h1, map_stopMap2_shiftMap2 hB.toIsPreBrownianReal w_nn,
        lintegral_prod _ hmeas_int.aemeasurable]
      have hmeas_q : Measurable (fun q : Ω × (ℝ × ℝ) => μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g}) := by
        have hind : Measurable (Set.indicator S_env (fun _ => (1 : ℝ≥0∞))) :=
          measurable_const.indicator hS_meas
        have h2 := hind.lintegral_prod_right' (ν := μ)
        have heq2 : (fun q : Ω × (ℝ × ℝ) => μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g}) =
            (fun q : Ω × (ℝ × ℝ) => ∫⁻ g, Set.indicator S_env (fun _ => (1 : ℝ≥0∞)) (q, g) ∂μ) := by
          ext q
          have hmg : MeasurableSet {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} :=
            (show Measurable (fun g : Ω => (q, g)) from measurable_const.prodMk measurable_id) hS_meas
          have hfun : (fun g => Set.indicator S_env (fun _ => (1 : ℝ≥0∞)) (q, g)) =
              Set.indicator {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} (fun _ => 1) := by
            ext g
            by_cases h : envDouble v w d r q.1 q.2.1 q.2.2 g <;> simp [S_env, h]
          simp [hfun, lintegral_indicator hmg, lintegral_const]
        rw [heq2]
        exact h2
      rw [lintegral_prod _ hmeas_q.aemeasurable]
      refine lintegral_congr fun f_w => ?_
      have hmeas_gu : Measurable (fun q : Ω × (ℝ × ℝ) => ind (f_w, q.1) q.2) := by
        have hm1 : Measurable (fun q : Ω × (ℝ × ℝ) => ((f_w, q.2), q.1)) :=
          (measurable_const.prodMk measurable_snd).prodMk measurable_fst
        exact (measurable_const.indicator hS_meas).comp hm1
      rw [lintegral_lintegral_swap hmeas_gu.aemeasurable]
      refine lintegral_congr fun u => ?_
      have hmg : MeasurableSet {g : Ω | envDouble v w d r f_w u.1 u.2 g} :=
        (show Measurable (fun g : Ω => ((f_w, u), g)) from measurable_const.prodMk measurable_id) hS_meas
      have hfun : (fun g => ind (f_w, g) u) =
          Set.indicator {g : Ω | envDouble v w d r f_w u.1 u.2 g} (fun _ => 1) := by
        ext g
        by_cases h : envDouble v w d r f_w u.1 u.2 g <;> simp [ind, S_env, h]
      rw [hfun, lintegral_indicator hmg, lintegral_const, one_mul, Measure.restrict_apply_univ]
    have hint_Fr : Integrable (F_int r) μ_prod := by
      have hmeas_F : AEStronglyMeasurable (F_int r) μ_prod := by
        have hmeas_lint : Measurable (fun q : Ω × (ℝ × ℝ) =>
            μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g}) := by
          have hind : Measurable (Set.indicator S_env (fun _ => (1 : ℝ≥0∞))) :=
            measurable_const.indicator hS_meas
          have h2 := hind.lintegral_prod_right' (ν := μ)
          have heq2 : (fun q : Ω × (ℝ × ℝ) => μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g}) =
              (fun q : Ω × (ℝ × ℝ) => ∫⁻ g, Set.indicator S_env (fun _ => (1 : ℝ≥0∞)) (q, g) ∂μ) := by
            ext q
            have hmg : MeasurableSet {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} :=
              (show Measurable (fun g : Ω => (q, g)) from measurable_const.prodMk measurable_id) hS_meas
            have hfun : (fun g => Set.indicator S_env (fun _ => (1 : ℝ≥0∞)) (q, g)) =
                Set.indicator {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} (fun _ => 1) := by
              ext g
              by_cases h : envDouble v w d r q.1 q.2.1 q.2.2 g <;> simp [S_env, h]
            simp [hfun, lintegral_indicator hmg, lintegral_const]
          rw [heq2]
          exact h2
        have heq : F_int r = fun q => (μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g}).toReal / r ^ 2 := by
          ext q; simp [F_int, hr0, Measure.real]
        rw [heq]
        exact (hmeas_lint.ennreal_toReal.div_const (r ^ 2)).aestronglyMeasurable
      refine hbound_int.mono' hmeas_F (Filter.Eventually.of_forall fun q => ?_)
      have hnn : 0 ≤ F_int r q := by simp only [F_int, hr0, ite_true]; positivity
      rw [Real.norm_of_nonneg hnn]
      simp only [F_int, hr0, ite_true]
      rw [div_le_iff₀ (sq_pos_of_pos hr0)]
      have hsub2 : {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} ⊆
          {g : Ω | envSingle v w d r q.1 q.2.1 g} :=
        fun g hg => ⟨hg.1, hg.2.2.2.2.1, hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1⟩
      have hle_enn := (measure_mono hsub2).trans (envSingle_inner_bound hw0 hw1 hd hr0 hC₀ hC₁
        (fun K h1 h2 h3 R h4 h5 z₀ => hsingle K h1 h2 h3 R h4 h5 z₀ r hr0 hrδ)
        v hvw q.1 q.2.1)
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_ofReal (by positivity)] at hto
      exact hto
    have hlint_eq : ∫⁻ q, μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} ∂μ_prod =
        ENNReal.ofReal ((∫ q, F_int r q ∂μ_prod) * r ^ 2) := by
      have hnn : ∀ q, 0 ≤ F_int r q * r ^ 2 := fun q => by
        simp only [F_int, hr0, ite_true]; positivity
      rw [← integral_mul_const, ofReal_integral_eq_lintegral_ofReal (hint_Fr.mul_const (r ^ 2))
        (Filter.Eventually.of_forall hnn)]
      refine lintegral_congr fun q => ?_
      simp only [F_int, hr0, ite_true, div_mul_cancel₀ _ (sq_pos_of_pos hr0).ne']
      exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    have hmain_enn : ENNReal.ofReal (m ^ 2) * μ (evSet v w d m r 2) ≤
        ENNReal.ofReal ((∫ q, F_int r q ∂μ_prod) * r ^ 2) := by
      calc ENNReal.ofReal (m ^ 2) * μ (evSet v w d m r 2)
          ≤ ∫⁻ f, G_f f ∂μ := hmarkov
        _ = ∫⁻ q, μ {g : Ω | envDouble v w d r q.1 q.2.1 q.2.2 g} ∂μ_prod := hswap
        _ = ENNReal.ofReal ((∫ q, F_int r q ∂μ_prod) * r ^ 2) := hlint_eq
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain_enn
    have hint_nn : 0 ≤ ∫ q, F_int r q ∂μ_prod :=
      integral_nonneg fun q => by simp only [F_int, hr0, ite_true]; positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg m),
      ENNReal.toReal_ofReal (mul_nonneg hint_nn (sq_nonneg r))] at hto
    unfold pFun
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
    rw [div_le_iff₀ hr2, one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hm2, mul_comm]
    exact hto

end

end Conjectures.BrownianBuriedPoints.FrozenTargetsAssembly

theorem Conjectures.BrownianBuriedPoints.FrozenTargets : (by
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
    let mass (f : Ω) (t : ℝ) (S : Set ℂ) := L {s | s ∈ Set.Icc 0 t ∧ X f s ∈ S}
    let arc (S A B : Set ℂ) (n : ℕ) := ∃ γ : Fin n → ℝ → ℂ,
    (∀ i, ContinuousOn (γ i) I ∧ Set.InjOn (γ i) I ∧ Set.MapsTo (γ i) I S ∧ γ i 0 ∈ A ∧ γ i 1 ∈ B) ∧
    (∀ i j, i ≠ j → Disjoint (γ i '' I) (γ j '' I))
    let R (S : Set ℂ) (x : ℂ) := {y | x ∈ S ∧ y ∈ S ∧ (x = y ∨ ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc S (Metric.ball x r) (Metric.ball y r) n)}
    let H (f : Ω) (u s : ℝ) := R (T f u) (X f s)
    let ev (v w d m r : ℝ) (k : ℕ) : Set Ω := {f | ∃ s t : ℝ,
    s ∈ Set.Icc 0 v ∧ t ∈ Set.Icc 0 v ∧
    (∀ a ∈ ({s,t} : Set ℝ), X f a ∈ K (T f v) ∧ m ≤ (mass f v (D f v (X f a))).toReal ∧
    d ≤ Metric.diam (D f v (X f a)) ∧ (H f 1 a ∩ Metric.closedBall (X f 1) r).Nonempty) ∧
    (∀ x ∈ H f v s, ∀ y ∈ H f v t, d ≤ dist x y) ∧ H f 1 s ≠ H f 1 t ∧
    let cold (a : ℝ) := Disjoint (H f w a) (X f '' Set.Icc w 1)
    (k = 0 ∨ (k = 1 ∧ (cold s ∨ cold t)) ∨ (k = 2 ∧ cold s ∧ cold t))}
    let p (v w d m : ℝ) (k : ℕ) (r : ℝ) := μ.real (ev v w d m r k) / r^2
    let pos (g : ℝ → ℝ) := ∃ c C δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → c ≤ g r ∧ g r ≤ C
    μ E = 1 → ∀ v : ℚ, ∀ w d m : ℝ, 0 < v → (v:ℝ) < w → w < 1 → 0 < d → 0 < m →
    (∃ C δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → p v w d m 1 r ≤ C) ∧
    Filter.Tendsto (p v w d m 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  dsimp only
  intro P hP hB _hE v w d m hv hvw hw1 hd hm
  have : MeasureTheory.IsProbabilityMeasure P := hP
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  exact ⟨Conjectures.BrownianBuriedPoints.FrozenTargetsAssembly.frozen_targets_part1 hB hv_pos hvw hw1 hd hm,
    Conjectures.BrownianBuriedPoints.FrozenTargetsAssembly.frozen_targets_part2 hB hv_pos hvw hw1 hd hm⟩
