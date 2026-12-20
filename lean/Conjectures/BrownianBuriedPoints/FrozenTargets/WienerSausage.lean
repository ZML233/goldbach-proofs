import Conjectures.BrownianBuriedPoints.FrozenTargets.Defs
import Conjectures.BrownianBuriedPoints.Excursions.PosLoop

namespace Conjectures.BrownianBuriedPoints.FrozenTargets

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.ExcursionsGridLoop
open Conjectures.BrownianBuriedPoints.ExcursionsPosLoop
open scoped ENNReal NNReal

noncomputable section

/-! ### Maximum trace radius and square integrability -/

/-- Maximum Euclidean radius of the planar Brownian trace `X f` on `[0, w]`. -/
private def traceRadius (w : ℝ) (f : Ω) : ℝ :=
  sSup ((fun t => ‖X f t‖) '' Set.Icc (0 : ℝ) w)

private lemma norm_X_le_traceRadius {w : ℝ} {f : Ω} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) w) :
    ‖X f t‖ ≤ traceRadius w f := by
  refine le_csSup ?_ ⟨t, ht, rfl⟩
  exact (isCompact_Icc.image (continuous_X f).norm).bddAbove

private lemma traceRadius_nonneg {w : ℝ} (hw : 0 ≤ w) (f : Ω) :
    0 ≤ traceRadius w f :=
  (norm_nonneg (X f 0)).trans (norm_X_le_traceRadius ⟨le_rfl, hw⟩)

private lemma traceRadius_le_iff {w : ℝ} (hw : 0 ≤ w) (f : Ω) {c : ℝ} :
    traceRadius w f ≤ c ↔ ∀ t ∈ Set.Icc (0 : ℝ) w, ‖X f t‖ ≤ c := by
  constructor
  · intro h t ht
    exact (norm_X_le_traceRadius ht).trans h
  · intro h
    refine csSup_le ⟨‖X f 0‖, ⟨0, ⟨le_rfl, hw⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht

private lemma measurable_traceRadius {w : ℝ} (hw : 0 ≤ w) : Measurable (traceRadius w) := by
  refine measurable_of_Iic fun c => ?_
  rcases eq_or_lt_of_le hw with rfl | hwpos
  · have heq : traceRadius 0 ⁻¹' Set.Iic c = {f : Ω | ‖X f 0‖ ≤ c} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, traceRadius_le_iff le_rfl]
      constructor
      · intro h; exact h 0 ⟨le_rfl, le_rfl⟩
      · intro h t ht
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        rwa [ht0]
    rw [heq]
    exact measurableSet_le (measurable_X_eval 0).norm measurable_const
  · have heq : traceRadius w ⁻¹' Set.Iic c =
        ⋂ q : ℚ, ⋂ (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ w), {f : Ω | ‖X f (q : ℝ)‖ ≤ c} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq,
        traceRadius_le_iff hw]
      constructor
      · intro h q hq; exact h (q : ℝ) hq
      · intro h t ht
        exact le_on_Icc_of_rat (continuous_X f).norm hwpos (fun q hq0 hqw => h q ⟨hq0, hqw⟩) t ht
    rw [heq]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (measurable_X_eval (q : ℝ)).norm measurable_const

private lemma lintegral_traceRadius_sq_lt_top
    {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {w : ℝ} (hw : 0 ≤ w) :
    ∫⁻ f, ENNReal.ofReal ((traceRadius w f) ^ 2) ∂(P.prod P) < ⊤ := by
  let μ := P.prod P
  rcases eq_or_lt_of_le hw with rfl | hwpos
  · have h0 := hB.eval_zero_ae_eq_zero
    have hf1 : ∀ᵐ f ∂μ, f.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae h0
    have hf2 : ∀ᵐ f ∂μ, f.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae h0
    have hae : ∀ᵐ f ∂μ, ENNReal.ofReal ((traceRadius 0 f) ^ 2) = 0 := by
      filter_upwards [hf1, hf2] with f hf1 hf2
      have hX0 : X f 0 = 0 := by simp [X, hf1, hf2]
      have hR0 : traceRadius 0 f = 0 := by
        apply le_antisymm
        · rw [traceRadius_le_iff le_rfl]
          intro t ht
          have ht0 : t = 0 := le_antisymm ht.2 ht.1
          simp [ht0, hX0]
        · exact traceRadius_nonneg le_rfl f
      simp [hR0]
    rw [lintegral_congr_ae hae, lintegral_zero]
    exact ENNReal.zero_lt_top
  · set c : ℝ≥0 := w.toNNReal
    have hc_coe : (c : ℝ) = w := Real.coe_toNNReal w hw
    have hc_ne : c ≠ 0 := by
      intro h0
      have : w ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith
    have hmp : MeasurePreserving (scaleMap2 c) μ μ := measurePreserving_scaleMap2 hB hc_ne
    have hfin1 : ∀ᵐ ω ∂P, dyadicSum ω < ⊤ :=
      ae_lt_top measurable_dyadicSum (lintegral_dyadicSum_lt_top hB).ne
    have hae_fin_fst : ∀ᵐ g ∂μ, dyadicSum g.1 < ⊤ := Measure.quasiMeasurePreserving_fst.ae hfin1
    have hae_fin_snd : ∀ᵐ g ∂μ, dyadicSum g.2 < ⊤ := Measure.quasiMeasurePreserving_snd.ae hfin1
    have hae_z_fst : ∀ᵐ f ∂μ, f.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae hB.eval_zero_ae_eq_zero
    have hae_z_snd : ∀ᵐ f ∂μ, f.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae hB.eval_zero_ae_eq_zero
    have hae_sc_fst : ∀ᵐ f ∂μ, dyadicSum (scaleMap2 c f).1 < ⊤ :=
      hmp.quasiMeasurePreserving.ae hae_fin_fst
    have hae_sc_snd : ∀ᵐ f ∂μ, dyadicSum (scaleMap2 c f).2 < ⊤ :=
      hmp.quasiMeasurePreserving.ae hae_fin_snd
    have hpt : ∀ᵐ f ∂μ, ENNReal.ofReal ((traceRadius w f) ^ 2) ≤
        ENNReal.ofReal (2 * w) *
          ((dyadicSum (scaleMap2 c f).1) ^ 2 + (dyadicSum (scaleMap2 c f).2) ^ 2) := by
      filter_upwards [hae_z_fst, hae_z_snd, hae_sc_fst, hae_sc_snd] with f hf1 hf2 hlt1 hlt2
      set s1 : ℝ := (dyadicSum (scaleMap2 c f).1).toReal
      set s2 : ℝ := (dyadicSum (scaleMap2 c f).2).toReal
      have hs1_nn : 0 ≤ s1 := ENNReal.toReal_nonneg
      have hs2_nn : 0 ≤ s2 := ENNReal.toReal_nonneg
      have h01 : (scaleMap2 c f).1 0 = 0 := by simp [scaleMap2, scaleMap, hf1]
      have h02 : (scaleMap2 c f).2 0 = 0 := by simp [scaleMap2, scaleMap, hf2]
      have hR_le : traceRadius w f ≤ Real.sqrt w * (s1 + s2) := by
        rw [traceRadius_le_iff hw]
        intro t ⟨ht0, htw⟩
        set u : ℝ := t / w
        have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht0 hwpos.le, (div_le_one hwpos).mpr htw⟩
        have hsc := X_scaleMap2 c f hu.1
        have hcu : (c : ℝ) * u = t := by rw [hc_coe]; dsimp only [u]; exact mul_div_cancel₀ t hwpos.ne'
        rw [hcu, hc_coe] at hsc
        have hXeq : X f t = ((Real.sqrt w : ℝ) : ℂ) * X (scaleMap2 c f) u := by
          rw [hsc, ← mul_assoc]
          have hsqrt_ne : ((Real.sqrt w : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_pos.mpr hwpos).ne'
          rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
        have hnorm : ‖X f t‖ = Real.sqrt w * ‖X (scaleMap2 c f) u‖ := by
          rw [hXeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hwpos)]
        have hre_le : |(scaleMap2 c f).1 u.toNNReal| ≤ s1 := by
          have h1 := enorm_le_dyadicSum (scaleMap2 c f).1 h01 u hu
          rw [Real.eNorm_eq_ofReal_abs] at h1
          exact (ENNReal.ofReal_le_iff_le_toReal hlt1.ne).mp h1
        have him_le : |(scaleMap2 c f).2 u.toNNReal| ≤ s2 := by
          have h2 := enorm_le_dyadicSum (scaleMap2 c f).2 h02 u hu
          rw [Real.eNorm_eq_ofReal_abs] at h2
          exact (ENNReal.ofReal_le_iff_le_toReal hlt2.ne).mp h2
        have hsum : ‖X (scaleMap2 c f) u‖ ≤ s1 + s2 := by
          have h1 := complex_norm_le_abs_re_add_abs_im (X (scaleMap2 c f) u)
          have hre : (X (scaleMap2 c f) u).re = (scaleMap2 c f).1 u.toNNReal := by simp [X]
          have him : (X (scaleMap2 c f) u).im = (scaleMap2 c f).2 u.toNNReal := by simp [X]
          rw [hre, him] at h1
          linarith
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg w)
      have hsq : (traceRadius w f) ^ 2 ≤ 2 * w * (s1 ^ 2 + s2 ^ 2) := by
        have h1 : (traceRadius w f) ^ 2 ≤ (Real.sqrt w * (s1 + s2)) ^ 2 :=
          pow_le_pow_left₀ (traceRadius_nonneg hw f) hR_le 2
        have h2 : (Real.sqrt w * (s1 + s2)) ^ 2 = w * (s1 + s2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hw]
        have h3 : (s1 + s2) ^ 2 ≤ 2 * (s1 ^ 2 + s2 ^ 2) := by nlinarith only [sq_nonneg (s1 - s2)]
        nlinarith only [h1, h2, h3, hw]
      calc ENNReal.ofReal ((traceRadius w f) ^ 2)
          ≤ ENNReal.ofReal (2 * w * (s1 ^ 2 + s2 ^ 2)) := ENNReal.ofReal_le_ofReal hsq
        _ = ENNReal.ofReal (2 * w) * (ENNReal.ofReal (s1 ^ 2) + ENNReal.ofReal (s2 ^ 2)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg s1) (sq_nonneg s2)]
        _ = ENNReal.ofReal (2 * w) *
              ((dyadicSum (scaleMap2 c f).1) ^ 2 + (dyadicSum (scaleMap2 c f).2) ^ 2) := by
            rw [ENNReal.ofReal_pow hs1_nn, ENNReal.ofReal_pow hs2_nn,
              ENNReal.ofReal_toReal hlt1.ne, ENNReal.ofReal_toReal hlt2.ne]
    have hsq_le_pow4 : ∀ a : ℝ≥0∞, a ^ 2 ≤ 1 + a ^ 4 := fun a => by
      by_cases h : a ≤ 1
      · calc a ^ 2 ≤ 1 ^ 2 := pow_le_pow_left' h 2
          _ = 1 := one_pow 2
          _ ≤ 1 + a ^ 4 := le_self_add
      · push Not at h
        refine le_trans ?_ le_add_self
        calc a ^ 2 = 1 ^ 2 * a ^ 2 := by simp
          _ ≤ a ^ 2 * a ^ 2 := mul_le_mul_left (pow_le_pow_left' h.le 2) _
          _ = a ^ 4 := by ring
    have hdy_sq_lt : ∫⁻ ω, (dyadicSum ω) ^ 2 ∂P < ⊤ := by
      calc ∫⁻ ω, (dyadicSum ω) ^ 2 ∂P
          ≤ ∫⁻ ω, (1 + (dyadicSum ω) ^ 4) ∂P := lintegral_mono fun ω => hsq_le_pow4 (dyadicSum ω)
        _ = 1 + ∫⁻ ω, (dyadicSum ω) ^ 4 ∂P := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by norm_num, lintegral_dyadicSum_pow4_lt_top hB⟩
    have hm1 : Measurable (fun g : Ω => (dyadicSum g.1) ^ 2) :=
      (measurable_dyadicSum.comp measurable_fst).pow_const 2
    have hm2 : Measurable (fun g : Ω => (dyadicSum g.2) ^ 2) :=
      (measurable_dyadicSum.comp measurable_snd).pow_const 2
    have hm_sum : Measurable (fun g : Ω => (dyadicSum g.1) ^ 2 + (dyadicSum g.2) ^ 2) :=
      hm1.add hm2
    have hint_sum : ∫⁻ g, ((dyadicSum g.1) ^ 2 + (dyadicSum g.2) ^ 2) ∂μ < ⊤ := by
      rw [lintegral_add_left hm1]
      have h1 : ∫⁻ g, (dyadicSum g.1) ^ 2 ∂μ = ∫⁻ ω, (dyadicSum ω) ^ 2 ∂P := by
        rw [lintegral_prod _ hm1.aemeasurable]
        simp [lintegral_const, measure_univ]
      have h2 : ∫⁻ g, (dyadicSum g.2) ^ 2 ∂μ = ∫⁻ ω, (dyadicSum ω) ^ 2 ∂P := by
        rw [lintegral_prod _ hm2.aemeasurable]
        simp [lintegral_const, measure_univ]
      rw [h1, h2]
      exact ENNReal.add_lt_top.mpr ⟨hdy_sq_lt, hdy_sq_lt⟩
    calc ∫⁻ f, ENNReal.ofReal ((traceRadius w f) ^ 2) ∂μ
        ≤ ∫⁻ f, ENNReal.ofReal (2 * w) *
            ((dyadicSum (scaleMap2 c f).1) ^ 2 + (dyadicSum (scaleMap2 c f).2) ^ 2) ∂μ :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (2 * w) *
            ∫⁻ f, ((dyadicSum (scaleMap2 c f).1) ^ 2 + (dyadicSum (scaleMap2 c f).2) ^ 2) ∂μ :=
          lintegral_const_mul _ (hm_sum.comp (measurable_scaleMap2 c))
      _ = ENNReal.ofReal (2 * w) *
            ∫⁻ g, ((dyadicSum g.1) ^ 2 + (dyadicSum g.2) ^ 2) ∂μ := by
          rw [hmp.lintegral_comp hm_sum]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_sum

/-- The squared maximum radius of planar Brownian trace on `[0, w]` is integrable. -/
theorem integrable_traceRadius_sq
    {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {w : ℝ} (hw : 0 ≤ w) :
    Integrable (fun f : Ω => (sSup ((fun t => ‖X f t‖) '' Set.Icc (0 : ℝ) w)) ^ 2) (P.prod P) := by
  change Integrable (fun f : Ω => (traceRadius w f) ^ 2) (P.prod P)
  refine ⟨((measurable_traceRadius hw).pow_const 2).aestronglyMeasurable, ?_⟩
  show ∫⁻ f, ‖(traceRadius w f) ^ 2‖ₑ ∂(P.prod P) < ⊤
  have heq : (fun f : Ω => ‖(traceRadius w f) ^ 2‖ₑ) =
      fun f : Ω => ENNReal.ofReal ((traceRadius w f) ^ 2) := by
    ext f
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [heq]
  exact lintegral_traceRadius_sq_lt_top hB.toIsPreBrownianReal hw

/-! ### Geometric corridor loop intersection lemma -/

private lemma exists_far_point_of_diam {K : Set ℂ} {d : ℝ} (hd : 0 < d)
    (hdiam : d ≤ Metric.diam K) (x : ℂ) :
    ∃ w ∈ K, d / 3 ≤ dist w x := by
  by_contra hno
  push Not at hno
  have hle : Metric.diam K ≤ 2 * d / 3 := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
    have h1 : dist u x < d / 3 := hno u hu
    have h2 : dist v x < d / 3 := hno v hv
    calc dist u v ≤ dist u x + dist x v := dist_triangle u x v
      _ = dist u x + dist v x := by rw [dist_comm x v]
      _ ≤ 2 * d / 3 := by linarith
  linarith

private lemma scaled_goodLoop_hits_connected
    {K : Set ℂ} (hK_conn : IsConnected K) {d : ℝ} (hd : 0 < d) (hdiam : d ≤ Metric.diam K)
    {y : ℂ} {r : ℝ} (hr : 0 < r) (hrd : r < d / 400)
    (hnear : (K ∩ Metric.closedBall y r).Nonempty)
    {ω : Ω} (hω : scaleMap2 ((8 * r) ^ 2).toNNReal ω ∈ GoodLoop) :
    ∃ s ∈ Set.Icc (0 : ℝ) (64 * r ^ 2), y + X ω s ∈ K ∧ dist (y + X ω s) y ≤ 3500 * r := by
  rcases hnear with ⟨x, hxK, hxball⟩
  rw [Metric.mem_closedBall] at hxball
  set ρ : ℝ := 8 * r
  have hρ_pos : 0 < ρ := by positivity
  have hρc_ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
  set c : ℝ≥0 := (ρ ^ 2).toNNReal
  have hc_coe : (c : ℝ) = ρ ^ 2 := Real.coe_toNNReal _ (sq_nonneg ρ)
  have hsqrt_c : Real.sqrt (c : ℝ) = ρ := by rw [hc_coe, Real.sqrt_sq hρ_pos.le]
  set g : Ω := scaleMap2 c ω
  have hXg : ∀ u ∈ Set.Icc (0 : ℝ) 1, X g u = X ω (ρ ^ 2 * u) / (ρ : ℂ) := fun u hu => by
    rw [X_scaleMap2 c ω hu.1, hsqrt_c, hc_coe, div_eq_inv_mul]
  let γ : ℝ → ℂ := fun u => (y + X ω (ρ ^ 2 * u) - x) / (ρ : ℂ)
  have hγ_cont : Continuous γ := by
    have h1 : Continuous (fun u : ℝ => X ω (ρ ^ 2 * u)) := (continuous_X ω).comp (by fun_prop)
    exact ((continuous_const.add h1).sub continuous_const).div_const _
  have hclose : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖γ u - targetLoop u‖ < 1 / 2 := by
    intro u hu
    have hsplit : γ u - targetLoop u = (X g u - targetLoop u) + (y - x) / (ρ : ℂ) := by
      dsimp only [γ]
      rw [hXg u hu]
      ring
    rw [hsplit]
    have h1 : ‖X g u - targetLoop u‖ ≤ 1 / 4 := hω u hu
    have h2 : ‖(y - x) / (ρ : ℂ)‖ ≤ 1 / 8 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, ← dist_eq_norm,
        dist_comm, div_le_iff₀ hρ_pos]
      dsimp only [ρ]
      linarith
    calc ‖(X g u - targetLoop u) + (y - x) / (ρ : ℂ)‖
        ≤ ‖X g u - targetLoop u‖ + ‖(y - x) / (ρ : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 8 := add_le_add h1 h2
      _ < 1 / 2 := by norm_num
  have hcorr : IsCorridorCurve γ 1 := isCorridorCurve_of_close_targetLoop hclose
  obtain ⟨w, hwK, hwx⟩ := exists_far_point_of_diam hd hdiam x
  let φ : ℂ → ℂ := fun z => (z - x) / (ρ : ℂ)
  have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).div_const _
  have hΓ_conn : IsConnected (φ '' K) := hK_conn.image φ hφ_cont.continuousOn
  have h0_mem : (0 : ℂ) ∈ φ '' K := ⟨x, hxK, by simp [φ]⟩
  have hw_mem : φ w ∈ φ '' K := ⟨w, hwK, rfl⟩
  have hw_far : (15 : ℝ) ≤ ‖φ w‖ := by
    dsimp only [φ]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, ← dist_eq_norm,
      le_div_iff₀ hρ_pos]
    dsimp only [ρ]
    linarith
  obtain ⟨z', ⟨z, hzK, rfl⟩, _, ⟨u, hu, hγu⟩⟩ :=
    corridor_curve_separates hγ_cont hcorr hΓ_conn h0_mem hw_mem hw_far
  have hz_eq : z = y + X ω (ρ ^ 2 * u) := by
    have hmul := congrArg (fun q : ℂ => q * (ρ : ℂ)) hγu
    dsimp only [γ, φ] at hmul
    rw [div_mul_cancel₀ _ hρc_ne, div_mul_cancel₀ _ hρc_ne] at hmul
    linear_combination -hmul
  have hρ2 : ρ ^ 2 = 64 * r ^ 2 := by dsimp only [ρ]; ring
  refine ⟨ρ ^ 2 * u, ⟨mul_nonneg (sq_nonneg ρ) hu.1, ?_⟩, hz_eq ▸ hzK, ?_⟩
  · rw [hρ2]
    nlinarith only [hu.2, sq_nonneg r]
  · rw [dist_eq_norm, add_sub_cancel_left]
    have hXω : X ω (ρ ^ 2 * u) = (ρ : ℂ) * X g u := by
      rw [hXg u hu, mul_div_cancel₀ _ hρc_ne]
    have htarg : ‖targetLoop u‖ ≤ 432 := by
      have hlip := targetLoop_lipschitz u 0
      rw [targetLoop_zero, sub_zero, sub_zero, abs_of_nonneg hu.1] at hlip
      linarith [hu.2]
    have hXg_le : ‖X g u‖ ≤ 433 := by
      calc ‖X g u‖ = ‖(X g u - targetLoop u) + targetLoop u‖ := by ring_nf
        _ ≤ ‖X g u - targetLoop u‖ + ‖targetLoop u‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 432 := add_le_add (hω u hu) htarg
        _ ≤ 433 := by norm_num
    rw [hXω, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
    dsimp only [ρ]
    nlinarith only [hXg_le, hr]

/-! ### Joint measurability of Brownian hitting and avoidance events -/

private lemma measurableSet_hit {K : Set ℂ} (hK : IsClosed K) {a b : ℝ} (hab : a ≤ b) :
    MeasurableSet {p : ℂ × Ω | ∃ u ∈ Set.Icc a b, p.1 + X p.2 u ∈ K} := by
  by_cases hKne : K.Nonempty
  · let clamp : ℚ → ℝ := fun q => min b (max a (q : ℝ))
    have hclamp_mem : ∀ q : ℚ, clamp q ∈ Set.Icc a b := fun q =>
      ⟨le_min hab (le_max_left a _), min_le_left b _⟩
    have heq : {p : ℂ × Ω | ∃ u ∈ Set.Icc a b, p.1 + X p.2 u ∈ K} =
        ⋂ n : ℕ, ⋃ q : ℚ, {p : ℂ × Ω | Metric.infDist (p.1 + X p.2 (clamp q)) K < (1 : ℝ) / (n + 1)} := by
      ext ⟨x, ω⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · rintro ⟨u, hu, huK⟩ n
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have hcont0 : Continuous (fun t : ℝ => x + X ω t) := continuous_const.add (continuous_X ω)
        have hcont := hcont0.continuousAt (x := u)
        rw [Metric.continuousAt_iff] at hcont
        rcases hcont _ hpos with ⟨δ, hδ, hball⟩
        rcases exists_rat_btwn (sub_lt_self u hδ) with ⟨q, hq1, hq2⟩
        have hcl_lt : dist (clamp q) u < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : u - δ < clamp q := lt_min (by linarith [hu.2]) (lt_max_of_lt_right hq1)
          have h2 : clamp q ≤ u := (min_le_right _ _).trans (max_le hu.1 hq2.le)
          constructor <;> linarith
        refine ⟨q, (Metric.infDist_le_dist_of_mem huK).trans_lt (hball hcl_lt)⟩
      · intro h
        have hcont : Continuous (fun u : ℝ => Metric.infDist (x + X ω u) K) :=
          (Metric.continuous_infDist_pt K).comp (continuous_const.add (continuous_X ω))
        obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hcont.continuousOn
        have hzero : Metric.infDist (x + X ω u₀) K = 0 := by
          apply le_antisymm _ Metric.infDist_nonneg
          by_contra hpos
          push Not at hpos
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
          obtain ⟨q, hq⟩ := h n
          have hle : Metric.infDist (x + X ω u₀) K ≤ Metric.infDist (x + X ω (clamp q)) K :=
            hmin (hclamp_mem q)
          linarith
        exact ⟨u₀, hu₀, (hK.mem_iff_infDist_zero hKne).mpr hzero⟩
    rw [heq]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
    have hm : Measurable (fun p : ℂ × Ω => Metric.infDist (p.1 + X p.2 (clamp q)) K) :=
      (Metric.continuous_infDist_pt K).measurable.comp
        (measurable_fst.add ((measurable_X_eval (clamp q)).comp measurable_snd))
    exact measurableSet_lt hm measurable_const
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    simp

private lemma measurableSet_near_compact {K : Set ℂ} (hK : IsCompact K) (z₀ : ℂ) (t r : ℝ) :
    MeasurableSet {g : Ω | (K ∩ Metric.closedBall (z₀ + X g t) r).Nonempty} := by
  by_cases hKne : K.Nonempty
  · have heq : {g : Ω | (K ∩ Metric.closedBall (z₀ + X g t) r).Nonempty} =
        {g : Ω | Metric.infDist (z₀ + X g t) K ≤ r} := by
      ext g
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hxK, hxball⟩
        rw [Metric.mem_closedBall, dist_comm] at hxball
        exact (Metric.infDist_le_dist_of_mem hxK).trans hxball
      · intro hle
        obtain ⟨x, hxK, hxeq⟩ := hK.exists_infDist_eq_dist hKne (z₀ + X g t)
        refine ⟨x, hxK, ?_⟩
        rw [Metric.mem_closedBall, dist_comm, ← hxeq]
        exact hle
    rw [heq]
    have hm : Measurable (fun g : Ω => Metric.infDist (z₀ + X g t) K) :=
      (Metric.continuous_infDist_pt K).measurable.comp (measurable_const.add (measurable_X_eval t))
    exact measurableSet_le hm measurable_const
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    simp

private lemma measurableSet_disjoint_trace {K : Set ℂ} (hK : IsClosed K) (z₀ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {g : Ω | Disjoint K ((fun u => z₀ + X g u) '' Set.Icc (0 : ℝ) t)} := by
  have heq : {g : Ω | Disjoint K ((fun u => z₀ + X g u) '' Set.Icc (0 : ℝ) t)} =
      ((fun g : Ω => (z₀, g)) ⁻¹' {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) t, p.1 + X p.2 u ∈ K})ᶜ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.disjoint_right,
      Set.mem_image, not_exists, not_and]
    constructor
    · intro h u hu hmem
      exact h ⟨u, hu, rfl⟩ hmem
    · rintro h _ ⟨u, hu, rfl⟩ hmem
      exact h u hu hmem
  rw [heq]
  exact ((measurableSet_hit hK ht).preimage (measurable_const.prodMk measurable_id)).compl

/-! ### Spitzer Wiener-sausage antitonicity and shift bound -/

private def sausageHitSet (K M_tgt : Set ℂ) (s h : ℝ) : Set (ℂ × Ω) :=
  {p : ℂ × Ω | (∀ u ∈ Set.Icc (0 : ℝ) s, p.1 + X p.2 u ∉ K) ∧
    (∃ u ∈ Set.Icc s (s + h), p.1 + X p.2 u ∈ M_tgt)}

private def sausageDelta (μ : Measure Ω) (K M_tgt : Set ℂ) (s h : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℂ, μ {ω : Ω | (x, ω) ∈ sausageHitSet K M_tgt s h} ∂volume

private lemma measurableSet_sausageHitSet {K M_tgt : Set ℂ} (hK : IsClosed K) (hM : IsClosed M_tgt)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    MeasurableSet (sausageHitSet K M_tgt s h) := by
  have heq : sausageHitSet K M_tgt s h =
      {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) s, p.1 + X p.2 u ∈ K}ᶜ ∩
      {p : ℂ × Ω | ∃ u ∈ Set.Icc s (s + h), p.1 + X p.2 u ∈ M_tgt} := by
    ext p
    simp [sausageHitSet]
  rw [heq]
  exact (measurableSet_hit hK hs).compl.inter (measurableSet_hit hM (by linarith))

private lemma measurable_volume_sausage_pair {K M_tgt : Set ℂ} (hK : IsClosed K) (hM : IsClosed M_tgt)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    Measurable (fun p : Ω × Ω =>
      (volume : Measure ℂ) {y : ℂ |
        (∀ t ∈ Set.Icc (0 : ℝ) s, y - X p.1 t ∉ K) ∧
        (∃ u ∈ Set.Icc (0 : ℝ) h, y + X p.2 u ∈ M_tgt)}) := by
  let S : Set ((Ω × Ω) × ℂ) :=
    {q | (∀ t ∈ Set.Icc (0 : ℝ) s, q.2 - X q.1.1 t ∉ K) ∧
      (∃ u ∈ Set.Icc (0 : ℝ) h, q.2 + X q.1.2 u ∈ M_tgt)}
  have hS_meas : MeasurableSet S := by
    have hnegK : IsClosed ((fun z : ℂ => -z) ⁻¹' K) := hK.preimage continuous_neg
    let f1 : (Ω × Ω) × ℂ → ℂ × Ω := fun q => (-q.2, q.1.1)
    have hmf1 : Measurable f1 := measurable_snd.neg.prodMk (measurable_fst.comp measurable_fst)
    have h1 : MeasurableSet (f1 ⁻¹' {p : ℂ × Ω | ∃ t ∈ Set.Icc (0 : ℝ) s, p.1 + X p.2 t ∈ (fun z : ℂ => -z) ⁻¹' K}) :=
      (measurableSet_hit hnegK hs).preimage hmf1
    have h1eq : {q : (Ω × Ω) × ℂ | ∀ t ∈ Set.Icc (0 : ℝ) s, q.2 - X q.1.1 t ∉ K} =
        (f1 ⁻¹' {p : ℂ × Ω | ∃ t ∈ Set.Icc (0 : ℝ) s, p.1 + X p.2 t ∈ (fun z : ℂ => -z) ⁻¹' K})ᶜ := by
      ext ⟨⟨ω₁, ω₂⟩, y⟩
      simp only [f1, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, not_exists, not_and]
      refine forall_congr' fun t => imp_congr_right fun _ => ?_
      have hneg : -(-y + X ω₁ t) = y - X ω₁ t := by ring
      rw [hneg]
    let f2 : (Ω × Ω) × ℂ → ℂ × Ω := fun q => (q.2, q.1.2)
    have hmf2 : Measurable f2 := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have h2 : MeasurableSet (f2 ⁻¹' {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) h, p.1 + X p.2 u ∈ M_tgt}) :=
      (measurableSet_hit hM hh).preimage hmf2
    have h2eq : {q : (Ω × Ω) × ℂ | ∃ u ∈ Set.Icc (0 : ℝ) h, q.2 + X q.1.2 u ∈ M_tgt} =
        f2 ⁻¹' {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) h, p.1 + X p.2 u ∈ M_tgt} := rfl
    have hSeq : S = {q : (Ω × Ω) × ℂ | ∀ t ∈ Set.Icc (0 : ℝ) s, q.2 - X q.1.1 t ∉ K} ∩
        {q : (Ω × Ω) × ℂ | ∃ u ∈ Set.Icc (0 : ℝ) h, q.2 + X q.1.2 u ∈ M_tgt} := rfl
    rw [hSeq, h1eq, h2eq]
    exact h1.compl.inter h2
  have h0 : Measurable (Set.indicator S (1 : (Ω × Ω) × ℂ → ℝ≥0∞)) :=
    measurable_const.indicator hS_meas
  have h' := h0.lintegral_prod_right' (ν := (volume : Measure ℂ))
  have hfun : (fun p : Ω × Ω => ∫⁻ y : ℂ, Set.indicator S (1 : (Ω × Ω) × ℂ → ℝ≥0∞) (p, y) ∂volume) =
      fun p : Ω × Ω =>
        (volume : Measure ℂ) {y : ℂ |
          (∀ t ∈ Set.Icc (0 : ℝ) s, y - X p.1 t ∉ K) ∧
          (∃ u ∈ Set.Icc (0 : ℝ) h, y + X p.2 u ∈ M_tgt)} := by
    ext p
    have hs_slice : (fun y : ℂ => Set.indicator S (1 : (Ω × Ω) × ℂ → ℝ≥0∞) (p, y)) =
        Set.indicator ((fun y : ℂ => (p, y)) ⁻¹' S) (1 : ℂ → ℝ≥0∞) := by
      ext y; rfl
    have hm_mk : Measurable (fun y : ℂ => (p, y)) := measurable_const.prodMk measurable_id
    rw [hs_slice, lintegral_indicator_one (hS_meas.preimage hm_mk)]
    rfl
  rwa [hfun] at h'

private lemma sausageDelta_eq_indep {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {K M_tgt : Set ℂ} (hK : IsClosed K) (hM : IsClosed M_tgt)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    sausageDelta (P.prod P) K M_tgt s h =
      ∫⁻ ω₁ : Ω, ∫⁻ ω₂ : Ω,
        (volume : Measure ℂ) {y : ℂ |
          (∀ t ∈ Set.Icc (0 : ℝ) s, y - X ω₁ t ∉ K) ∧
          (∃ u ∈ Set.Icc (0 : ℝ) h, y + X ω₂ u ∈ M_tgt)} ∂(P.prod P) ∂(P.prod P) := by
  let μ := P.prod P
  set q : ℝ≥0 := s.toNNReal
  have hq_coe : (q : ℝ) = s := Real.coe_toNNReal s hs
  let G : Ω × Ω → ℝ≥0∞ := fun p =>
    (volume : Measure ℂ) {y : ℂ |
      (∀ t ∈ Set.Icc (0 : ℝ) s, y - X p.1 t ∉ K) ∧
      (∃ u ∈ Set.Icc (0 : ℝ) h, y + X p.2 u ∈ M_tgt)}
  have hmG : Measurable G := measurable_volume_sausage_pair hK hM hs hh
  have hmS : MeasurableSet (sausageHitSet K M_tgt s h) :=
    measurableSet_sausageHitSet hK hM hs hh
  have htonelli : sausageDelta μ K M_tgt s h =
      ∫⁻ ω : Ω, (volume : Measure ℂ) {x : ℂ | (x, ω) ∈ sausageHitSet K M_tgt s h} ∂μ := by
    have h1 : sausageDelta μ K M_tgt s h =
        ∫⁻ x : ℂ, ∫⁻ ω : Ω, Set.indicator (sausageHitSet K M_tgt s h)
          (1 : ℂ × Ω → ℝ≥0∞) (x, ω) ∂μ ∂volume := by
      unfold sausageDelta
      congr 1; ext x
      have hslice : (fun ω : Ω => Set.indicator (sausageHitSet K M_tgt s h)
          (1 : ℂ × Ω → ℝ≥0∞) (x, ω)) =
          Set.indicator ((fun ω : Ω => (x, ω)) ⁻¹' sausageHitSet K M_tgt s h) (1 : Ω → ℝ≥0∞) := by
        ext ω; rfl
      have hm_mk : Measurable (fun ω : Ω => (x, ω)) := measurable_const.prodMk measurable_id
      rw [hslice, lintegral_indicator_one (hmS.preimage hm_mk)]
      rfl
    rw [h1, lintegral_lintegral_swap (f := fun x ω =>
      Set.indicator (sausageHitSet K M_tgt s h) (1 : ℂ × Ω → ℝ≥0∞) (x, ω))
      (measurable_const.indicator hmS).aemeasurable]
    congr 1; ext ω
    have hslice : (fun x : ℂ => Set.indicator (sausageHitSet K M_tgt s h)
        (1 : ℂ × Ω → ℝ≥0∞) (x, ω)) =
        Set.indicator ((fun x : ℂ => (x, ω)) ⁻¹' sausageHitSet K M_tgt s h) (1 : ℂ → ℝ≥0∞) := by
      ext x; rfl
    have hm_mk : Measurable (fun x : ℂ => (x, ω)) := measurable_id.prodMk measurable_const
    rw [hslice, lintegral_indicator_one (hmS.preimage hm_mk)]
    rfl
  have hvol_eq : ∀ ω : Ω,
      (volume : Measure ℂ) {x : ℂ | (x, ω) ∈ sausageHitSet K M_tgt s h} =
        G (revFull2 q (stopMap2 q ω), shiftMap2 q ω) := by
    intro ω
    have hset : {y : ℂ |
        (∀ t ∈ Set.Icc (0 : ℝ) s, y - X (revFull2 q (stopMap2 q ω)) t ∉ K) ∧
        (∃ u ∈ Set.Icc (0 : ℝ) h, y + X (shiftMap2 q ω) u ∈ M_tgt)} =
        (fun x : ℂ => X ω s + x) '' {x : ℂ | (x, ω) ∈ sausageHitSet K M_tgt s h} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image, sausageHitSet]
      constructor
      · rintro ⟨hav, ⟨u, hu, hhit⟩⟩
        refine ⟨y - X ω s, ⟨?_, ?_⟩, by ring⟩
        · intro v ⟨hv0, hvs⟩
          have hrev := X_revFull2_of_le q (stopMap2 q ω) (t := s - v) (by linarith) (by rw [hq_coe]; linarith)
          rw [hq_coe, X_stopMap2_of_le q ω (by rw [hq_coe]),
            X_stopMap2_of_le q ω (by rw [hq_coe]; linarith),
            show s - (s - v) = v by ring] at hrev
          have h1 := hav (s - v) ⟨by linarith, by linarith⟩
          rw [hrev] at h1
          have hsub : y - (X ω s - X ω v) = (y - X ω s) + X ω v := by ring
          rwa [hsub] at h1
        · refine ⟨s + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
          rw [X_shiftMap2 q ω hu.1, hq_coe] at hhit
          have hadd : (y - X ω s) + X ω (s + u) = y + (X ω (s + u) - X ω s) := by ring
          rwa [hadd]
      · rintro ⟨x, ⟨hav, ⟨v, hv, hhit⟩⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro t ⟨ht0, hts⟩
          have hrev := X_revFull2_of_le q (stopMap2 q ω) ht0 (by rw [hq_coe]; exact hts)
          rw [hq_coe, X_stopMap2_of_le q ω (by rw [hq_coe]),
            X_stopMap2_of_le q ω (by rw [hq_coe]; linarith)] at hrev
          rw [hrev]
          have hadd : X ω s + x - (X ω s - X ω (s - t)) = x + X ω (s - t) := by ring
          rw [hadd]
          exact hav (s - t) ⟨by linarith, by linarith⟩
        · refine ⟨v - s, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
          rw [X_shiftMap2 q ω (by linarith [hv.1]), hq_coe, show s + (v - s) = v by ring]
          have hadd : X ω s + x + (X ω v - X ω s) = x + X ω v := by ring
          rwa [hadd]
    dsimp only [G]
    rw [hset, volume_image_add_left]
  have hG_stop : ∀ ω₁ ω₂ : Ω, G (revFull2 q (stopMap2 q ω₁), ω₂) = G (revFull2 q ω₁, ω₂) := by
    intro ω₁ ω₂
    dsimp only [G]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq]
    refine and_congr_left fun _ => forall_congr' fun t => imp_congr_right fun ht => ?_
    rw [X_revFull2_of_le q (stopMap2 q ω₁) ht.1 (by rw [hq_coe]; exact ht.2),
      X_revFull2_of_le q ω₁ ht.1 (by rw [hq_coe]; exact ht.2),
      hq_coe, X_stopMap2_of_le q ω₁ (by rw [hq_coe]),
      X_stopMap2_of_le q ω₁ (by rw [hq_coe]; linarith [ht.1])]
  have hP1 : IsProbabilityMeasure (μ.map (stopMap2 q)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap2 q)
      (measurable_stopMap2 q).aemeasurable).mpr inferInstance
  have hmG_rev : Measurable (fun p : Ω × Ω => G (revFull2 q p.1, p.2)) :=
    hmG.comp ((measurable_revFull2 q).prodMap measurable_id)
  have hm_pair : Measurable (fun ω : Ω => (stopMap2 q ω, shiftMap2 q ω)) :=
    (measurable_stopMap2 q).prodMk (measurable_shiftMap2 q)
  rw [htonelli]
  simp_rw [hvol_eq]
  calc ∫⁻ ω : Ω, G (revFull2 q (stopMap2 q ω), shiftMap2 q ω) ∂μ
      = ∫⁻ p : Ω × Ω, G (revFull2 q p.1, p.2) ∂(μ.map (fun ω : Ω => (stopMap2 q ω, shiftMap2 q ω))) :=
        (lintegral_map hmG_rev hm_pair).symm
    _ = ∫⁻ p : Ω × Ω, G (revFull2 q p.1, p.2) ∂((μ.map (stopMap2 q)).prod μ) := by
        rw [map_stopMap2_shiftMap2 hB q]
    _ = ∫⁻ ω₁ : Ω, (∫⁻ ω₂ : Ω, G (revFull2 q ω₁, ω₂) ∂μ) ∂(μ.map (stopMap2 q)) :=
        lintegral_prod _ hmG_rev.aemeasurable
    _ = ∫⁻ ω₁ : Ω, (∫⁻ ω₂ : Ω, G (revFull2 q (stopMap2 q ω₁), ω₂) ∂μ) ∂μ :=
        lintegral_map hmG_rev.lintegral_prod_right' (measurable_stopMap2 q)
    _ = ∫⁻ ω₁ : Ω, (∫⁻ ω₂ : Ω, G (revFull2 q ω₁, ω₂) ∂μ) ∂μ := by simp_rw [hG_stop]
    _ = ∫⁻ ω₁ : Ω, (∫⁻ ω₂ : Ω, G (ω₁, ω₂) ∂μ) ∂μ :=
        (measurePreserving_revFull2 hB q).lintegral_comp hmG.lintegral_prod_right'

private lemma sausageDelta_antitone {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {K M_tgt : Set ℂ} (hK : IsClosed K) (hM : IsClosed M_tgt)
    {s₁ s₂ h : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hh : 0 ≤ h) :
    sausageDelta (P.prod P) K M_tgt s₂ h ≤ sausageDelta (P.prod P) K M_tgt s₁ h := by
  rw [sausageDelta_eq_indep hB hK hM (hs₁.trans hs₁₂) hh,
    sausageDelta_eq_indep hB hK hM hs₁ hh]
  refine lintegral_mono fun ω₁ => lintegral_mono fun ω₂ => measure_mono ?_
  rintro y ⟨hav, hhit⟩
  exact ⟨fun t ht => hav t ⟨ht.1, ht.2.trans hs₁₂⟩, hhit⟩

private lemma lintegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : Measurable (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left hfi, ih hfs]

private lemma wiener_sausage_shift_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {K M_tgt : Set ℂ} (hK : IsClosed K) (hM : IsClosed M_tgt) (hMK : M_tgt ⊆ K)
    {T_len h : ℝ} (hT : 0 < T_len) (hh : 0 < h) (hhT : h ≤ T_len / 4) :
    sausageDelta (P.prod P) K M_tgt (T_len / 2) h ≤
      ENNReal.ofReal (4 * h / T_len) *
        ∫⁻ ω : Ω, (volume : Measure ℂ)
          {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂(P.prod P) := by
  let μ := P.prod P
  set m : ℕ := Nat.floor ((T_len / 2) / h)
  have h2_le_div : (2 : ℝ) ≤ (T_len / 2) / h := by
    rw [le_div_iff₀ hh]; linarith
  have hm_ge2 : 2 ≤ m := Nat.le_floor h2_le_div
  have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hm_le : (m : ℝ) * h ≤ T_len / 2 := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (T_len / 2) / h)
    rwa [le_div_iff₀ hh] at this
  have hdiv_le_2m : T_len / (4 * h) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((T_len / 2) / h)
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h2 : (T_len / 2) / h = 2 * (T_len / (4 * h)) := by ring
    linarith
  have hm_mul_le : (m : ℝ≥0∞) * sausageDelta μ K M_tgt (T_len / 2) h ≤
      ∫⁻ ω : Ω, (volume : Measure ℂ)
        {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂μ := by
    have hsum_ge : (m : ℝ≥0∞) * sausageDelta μ K M_tgt (T_len / 2) h ≤
        ∑ j ∈ Finset.range m, sausageDelta μ K M_tgt ((j : ℝ) * h) h := by
      have hcard : (m : ℝ≥0∞) * sausageDelta μ K M_tgt (T_len / 2) h =
          ∑ _j ∈ Finset.range m, sausageDelta μ K M_tgt (T_len / 2) h := by
        simp [Finset.sum_const, Finset.card_range]
      rw [hcard]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : (j : ℝ) * h ≤ T_len / 2 := by
        have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact (mul_le_mul_of_nonneg_right hjm hh.le).trans hm_le
      exact sausageDelta_antitone hB hK hM (mul_nonneg (Nat.cast_nonneg j) hh.le) hj_le hh.le
    have hmeas_sec : ∀ j : ℕ, Measurable (fun x : ℂ =>
        μ {ω : Ω | (x, ω) ∈ sausageHitSet K M_tgt ((j : ℝ) * h) h}) := fun j => by
      have hS := measurableSet_sausageHitSet hK hM (mul_nonneg (Nat.cast_nonneg j) hh.le) hh.le
      exact measurable_measure_prodMk_left hS
    have hsum_eq : ∑ j ∈ Finset.range m, sausageDelta μ K M_tgt ((j : ℝ) * h) h =
        ∫⁻ x : ℂ, ∑ j ∈ Finset.range m,
          μ {ω : Ω | (x, ω) ∈ sausageHitSet K M_tgt ((j : ℝ) * h) h} ∂volume := by
      unfold sausageDelta
      exact (lintegral_finset_sum_aux volume (Finset.range m) _ fun j _ => hmeas_sec j).symm
    have hpt_x : ∀ x : ℂ, ∑ j ∈ Finset.range m,
        μ {ω : Ω | (x, ω) ∈ sausageHitSet K M_tgt ((j : ℝ) * h) h} ≤
        μ {ω : Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} := by
      intro x
      let A : ℕ → Set Ω := fun j => {ω : Ω | (x, ω) ∈ sausageHitSet K M_tgt ((j : ℝ) * h) h}
      have hAm : ∀ j ∈ Finset.range m, MeasurableSet (A j) := fun j _ =>
        (measurableSet_sausageHitSet hK hM (mul_nonneg (Nat.cast_nonneg j) hh.le) hh.le).preimage
          (measurable_const.prodMk measurable_id)
      have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) A := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω hω1 hω2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases hω1.2 with ⟨u, ⟨hu1, hu2⟩, huM⟩
          have hle : (j₁ : ℝ) * h + h ≤ (j₂ : ℝ) * h := by
            have h1 : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
            push_cast at h1
            nlinarith only [h1, hh]
          exact hω2.1 u ⟨(mul_nonneg (Nat.cast_nonneg j₁) hh.le).trans hu1, hu2.trans hle⟩ (hMK huM)
        · rcases hω2.2 with ⟨u, ⟨hu1, hu2⟩, huM⟩
          have hle : (j₂ : ℝ) * h + h ≤ (j₁ : ℝ) * h := by
            have h1 : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
            push_cast at h1
            nlinarith only [h1, hh]
          exact hω1.1 u ⟨(mul_nonneg (Nat.cast_nonneg j₂) hh.le).trans hu1, hu2.trans hle⟩ (hMK huM)
      rw [← measure_biUnion_finset hdisj hAm]
      refine measure_mono ?_
      rintro ω hω
      simp only [Set.mem_iUnion] at hω
      rcases hω with ⟨j, hj, hωj⟩
      rcases hωj.2 with ⟨u, ⟨hu1, hu2⟩, huM⟩
      have hjm : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
      have hu_le : u ≤ T_len / 2 := by
        push_cast at hjm
        have : (j : ℝ) * h + h ≤ (m : ℝ) * h := by nlinarith only [hjm, hh]
        linarith
      exact ⟨u, ⟨(mul_nonneg (Nat.cast_nonneg j) hh.le).trans hu1, hu_le⟩, huM⟩
    have hmHit : MeasurableSet {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), p.1 + X p.2 u ∈ M_tgt} :=
      measurableSet_hit hM (by positivity)
    have hswap : ∫⁻ x : ℂ, μ {ω : Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂volume =
        ∫⁻ ω : Ω, (volume : Measure ℂ)
          {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂μ := by
      have h1 : ∫⁻ x : ℂ, μ {ω : Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂volume =
          ∫⁻ x : ℂ, ∫⁻ ω : Ω,
            Set.indicator {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), p.1 + X p.2 u ∈ M_tgt}
              (1 : ℂ × Ω → ℝ≥0∞) (x, ω) ∂μ ∂volume := by
        congr 1; ext x
        have hslice : (fun ω : Ω =>
            Set.indicator {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), p.1 + X p.2 u ∈ M_tgt}
              (1 : ℂ × Ω → ℝ≥0∞) (x, ω)) =
            Set.indicator ((fun ω : Ω => (x, ω)) ⁻¹'
              {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), p.1 + X p.2 u ∈ M_tgt})
              (1 : Ω → ℝ≥0∞) := by
          ext ω; simp [Set.indicator]
        have hm_mk : Measurable (fun ω : Ω => (x, ω)) := measurable_const.prodMk measurable_id
        rw [hslice, lintegral_indicator_one (hmHit.preimage hm_mk)]
        rfl
      rw [h1, lintegral_lintegral_swap (f := fun x ω =>
        Set.indicator {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), p.1 + X p.2 u ∈ M_tgt}
          (1 : ℂ × Ω → ℝ≥0∞) (x, ω))
        (measurable_const.indicator hmHit).aemeasurable]
      congr 1; ext ω
      have hslice : (fun x : ℂ =>
          Set.indicator {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), p.1 + X p.2 u ∈ M_tgt}
            (1 : ℂ × Ω → ℝ≥0∞) (x, ω)) =
          Set.indicator ((fun x : ℂ => (x, ω)) ⁻¹'
            {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), p.1 + X p.2 u ∈ M_tgt})
            (1 : ℂ → ℝ≥0∞) := by
        ext x; simp [Set.indicator]
      have hm_mk : Measurable (fun x : ℂ => (x, ω)) := measurable_id.prodMk measurable_const
      rw [hslice, lintegral_indicator_one (hmHit.preimage hm_mk)]
      rfl
    calc (m : ℝ≥0∞) * sausageDelta μ K M_tgt (T_len / 2) h
        ≤ ∑ j ∈ Finset.range m, sausageDelta μ K M_tgt ((j : ℝ) * h) h := hsum_ge
      _ = ∫⁻ x : ℂ, ∑ j ∈ Finset.range m,
            μ {ω : Ω | (x, ω) ∈ sausageHitSet K M_tgt ((j : ℝ) * h) h} ∂volume := hsum_eq
      _ ≤ ∫⁻ x : ℂ, μ {ω : Ω | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂volume :=
          lintegral_mono hpt_x
      _ = ∫⁻ ω : Ω, (volume : Measure ℂ)
            {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂μ := hswap
  have hinv_le : (m : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (4 * h / T_len) := by
    have hpos : (0 : ℝ) < T_len / (4 * h) := by positivity
    have hle_enn : ENNReal.ofReal (T_len / (4 * h)) ≤ (m : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hdiv_le_2m
    calc (m : ℝ≥0∞)⁻¹ ≤ (ENNReal.ofReal (T_len / (4 * h)))⁻¹ := ENNReal.inv_le_inv.mpr hle_enn
      _ = ENNReal.ofReal ((T_len / (4 * h))⁻¹) := (ENNReal.ofReal_inv_of_pos hpos).symm
      _ = ENNReal.ofReal (4 * h / T_len) := by rw [inv_div]
  calc sausageDelta μ K M_tgt (T_len / 2) h
      = (m : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * sausageDelta μ K M_tgt (T_len / 2) h) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hm_ne0 hm_ne_top, one_mul]
    _ ≤ ENNReal.ofReal (4 * h / T_len) *
          ∫⁻ ω : Ω, (volume : Measure ℂ)
            {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂μ :=
        mul_le_mul' hinv_le hm_mul_le

/-! ### Gaussian density upper bound and master near-hit inequality -/

private lemma gaussianReal_le_smul_volume {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) • (volume : Measure ℝ) := by
  rw [Measure.le_iff]
  intro s hs
  rw [gaussianReal_apply 0 hv, smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine setLIntegral_mono' hs fun x _ => ?_
  unfold gaussianPDF
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal_def]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
      ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := mul_one _

private lemma gauss2D_shift_le_smul_volume {v : ℝ≥0} (hv : v ≠ 0) (z₀ : ℂ) :
    (gauss2D v).map (fun w : ℂ => z₀ + w) ≤
      ENNReal.ofReal (1 / (2 * Real.pi * (v : ℝ))) • (volume : Measure ℂ) := by
  set c₁ : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc1_sq : c₁ * c₁ = ENNReal.ofReal (1 / (2 * Real.pi * (v : ℝ))) := by
    dsimp only [c₁]
    rw [← ENNReal.ofReal_mul (by positivity), ← sq, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have h1d : gaussianReal 0 v ≤ c₁ • (volume : Measure ℝ) := gaussianReal_le_smul_volume hv
  have h2d : (gaussianReal 0 v).prod (gaussianReal 0 v) ≤
      (c₁ * c₁) • (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.le_iff]
    intro B hB
    rw [Measure.prod_apply hB, smul_apply, smul_eq_mul, Measure.volume_eq_prod,
      Measure.prod_apply hB]
    calc ∫⁻ x : ℝ, gaussianReal 0 v (Prod.mk x ⁻¹' B) ∂(gaussianReal 0 v)
        ≤ ∫⁻ x : ℝ, c₁ * (volume : Measure ℝ) (Prod.mk x ⁻¹' B) ∂(gaussianReal 0 v) := by
          refine lintegral_mono fun x => ?_
          have h := h1d (Prod.mk x ⁻¹' B)
          simpa [smul_apply, smul_eq_mul] using h
      _ = c₁ * ∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' B) ∂(gaussianReal 0 v) :=
          lintegral_const_mul _ (measurable_measure_prodMk_left hB)
      _ ≤ c₁ * ∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' B) ∂(c₁ • (volume : Measure ℝ)) :=
          mul_le_mul_right (lintegral_mono' h1d le_rfl) c₁
      _ = c₁ * c₁ * ∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' B) ∂volume := by
          rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]
  have hgauss : gauss2D v ≤ ENNReal.ofReal (1 / (2 * Real.pi * (v : ℝ))) • (volume : Measure ℂ) := by
    rw [Measure.le_iff]
    intro s hs
    unfold gauss2D
    rw [Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hs]
    have h := h2d (Complex.measurableEquivRealProd.symm ⁻¹' s)
    rw [smul_apply, smul_eq_mul, hc1_sq] at h
    have hvol : (volume : Measure (ℝ × ℝ)) (Complex.measurableEquivRealProd.symm ⁻¹' s) =
        (volume : Measure ℂ) s := by
      rw [← Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hs,
        Complex.volume_preserving_equiv_real_prod.symm.map_eq]
    rw [hvol] at h
    simpa [smul_apply, smul_eq_mul] using h
  rw [Measure.le_iff]
  intro s hs
  have hm_add : Measurable (fun w : ℂ => z₀ + w) := measurable_const.add measurable_id
  rw [Measure.map_apply hm_add hs]
  have h := hgauss ((fun w : ℂ => z₀ + w) ⁻¹' s)
  have hvol : (volume : Measure ℂ) ((fun w : ℂ => z₀ + w) ⁻¹' s) = (volume : Measure ℂ) s :=
    (measurePreserving_add_left (volume : Measure ℂ) z₀).measure_preimage hs.nullMeasurableSet
  rw [smul_apply, smul_eq_mul, hvol] at h
  simpa [smul_apply, smul_eq_mul] using h

private lemma master_near_hit_bound
    {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {T_len d : ℝ} (hT : 0 < T_len) (hd : 0 < d)
    {K M_tgt : Set ℂ} (hK_comp : IsCompact K) (hK_conn : IsConnected K) (hdiam : d ≤ Metric.diam K)
    (hM_closed : IsClosed M_tgt) (hMK : M_tgt ⊆ K)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hrd : r < d / 400) (hrT : 64 * r ^ 2 ≤ T_len / 4)
    {E_near : Set Ω} (hE_meas : MeasurableSet E_near)
    (hE_stop : stopMap2 T_len.toNNReal ⁻¹' E_near = E_near)
    (hE_avoid : ∀ g ∈ E_near, ∀ u ∈ Set.Icc (0 : ℝ) T_len, z₀ + X g u ∉ K)
    (hE_near : ∀ g ∈ E_near, (K ∩ Metric.closedBall (z₀ + X g T_len) r).Nonempty)
    (hE_sub : ∀ g ∈ E_near, K ∩ Metric.closedBall (z₀ + X g T_len) (3500 * r) ⊆ M_tgt) :
    (P.prod P) E_near ≤
      ((P.prod P) GoodLoop)⁻¹ *
      ENNReal.ofReal (256 / (Real.pi * T_len ^ 2)) *
      ENNReal.ofReal (r ^ 2) *
      ∫⁻ ω : Ω, (volume : Measure ℂ)
        {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂(P.prod P) := by
  let μ := P.prod P
  set h : ℝ := 64 * r ^ 2
  have hh_pos : 0 < h := by positivity
  set tT : ℝ≥0 := T_len.toNNReal
  have htT_coe : (tT : ℝ) = T_len := Real.coe_toNNReal T_len hT.le
  set c : ℝ≥0 := ((8 * r) ^ 2).toNNReal
  have hc_ne : c ≠ 0 := by
    intro h0
    have : (8 * r) ^ 2 ≤ 0 := Real.toNNReal_eq_zero.mp h0
    nlinarith only [this, hr]
  set E_hit : Set Ω := {g : Ω |
    (∀ u ∈ Set.Icc (0 : ℝ) T_len, z₀ + X g u ∉ K) ∧
    (∃ u ∈ Set.Icc T_len (T_len + h), z₀ + X g u ∈ M_tgt)}
  -- Step A: Positive-probability corridor loop hits `M_tgt` within `[T_len, T_len + h]`
  have hstepA : μ E_near * μ GoodLoop ≤ μ E_hit := by
    have hsub : (stopMap2 tT ⁻¹' E_near) ∩ (shiftMap2 tT ⁻¹' (scaleMap2 c ⁻¹' GoodLoop)) ⊆ E_hit := by
      rintro g ⟨hgE, hgLoop⟩
      rw [hE_stop] at hgE
      refine ⟨hE_avoid g hgE, ?_⟩
      obtain ⟨s, hs, hsK, hsdist⟩ :=
        scaled_goodLoop_hits_connected hK_conn hd hdiam hr hrd (hE_near g hgE) hgLoop
      have hsM : (z₀ + X g T_len) + X (shiftMap2 tT g) s ∈ M_tgt :=
        hE_sub g hgE ⟨hsK, by rwa [Metric.mem_closedBall]⟩
      refine ⟨T_len + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [X_shiftMap2 tT g hs.1, htT_coe] at hsM
      have hadd : z₀ + X g (T_len + s) = z₀ + X g T_len + (X g (T_len + s) - X g T_len) := by ring
      rwa [hadd]
    have hmLoop : MeasurableSet (scaleMap2 c ⁻¹' GoodLoop) :=
      measurableSet_GoodLoop.preimage (measurable_scaleMap2 c)
    have hprod := measure_stop_inter_shift hB tT hE_meas hmLoop
    rw [hE_stop, (measurePreserving_scaleMap2 hB hc_ne).measure_preimage
      measurableSet_GoodLoop.nullMeasurableSet] at hprod
    rw [hE_stop] at hsub
    rw [← hprod]
    exact measure_mono hsub
  -- Step B: Drop avoidance on `[0, T_len / 2)` and bound midpoint Gaussian density
  set th : ℝ≥0 := (T_len / 2).toNNReal
  have hth_coe : (th : ℝ) = T_len / 2 := Real.coe_toNNReal (T_len / 2) (by positivity)
  have hth_ne : th ≠ 0 := by
    intro h0
    have : T_len / 2 ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith
  have hmS : MeasurableSet (sausageHitSet K M_tgt (T_len / 2) h) :=
    measurableSet_sausageHitSet hK_comp.isClosed hM_closed (by positivity) hh_pos.le
  have hstepB : μ E_hit ≤ ENNReal.ofReal (1 / (Real.pi * T_len)) *
      sausageDelta μ K M_tgt (T_len / 2) h := by
    let Ψ₀ : Ω → ℂ × Ω := fun g => (z₀ + (X g (th : ℝ) - X g 0), shiftMap2 th g)
    have hmΨ₀ : Measurable Ψ₀ :=
      (measurable_const.add ((measurable_X_eval (th : ℝ)).sub (measurable_X_eval 0))).prodMk
        (measurable_shiftMap2 th)
    have h0_ae : ∀ᵐ g ∂μ, X g 0 = 0 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB.eval_zero_ae_eq_zero,
        Measure.quasiMeasurePreserving_snd.ae hB.eval_zero_ae_eq_zero] with g h1 h2
      simp [X, h1, h2]
    have hsub_ae : ∀ᵐ g ∂μ, g ∈ E_hit → g ∈ Ψ₀ ⁻¹' sausageHitSet K M_tgt (T_len / 2) h := by
      filter_upwards [h0_ae] with g hg0 ⟨hav, ⟨v, hv, hvM⟩⟩
      simp only [Set.mem_preimage, Ψ₀, hg0, sub_zero, hth_coe, sausageHitSet, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [X_shiftMap2 th g hu.1, hth_coe]
        have hadd : z₀ + X g (T_len / 2) + (X g (T_len / 2 + u) - X g (T_len / 2)) =
            z₀ + X g (T_len / 2 + u) := by ring
        rw [hadd]
        exact hav (T_len / 2 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · refine ⟨v - T_len / 2, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
        rw [X_shiftMap2 th g (by linarith [hv.1]), hth_coe,
          show T_len / 2 + (v - T_len / 2) = v by ring]
        have hadd : z₀ + X g (T_len / 2) + (X g v - X g (T_len / 2)) = z₀ + X g v := by ring
        rwa [hadd]
    have hlaw_Ψ₀ : μ.map Ψ₀ = ((gauss2D th).map (fun w : ℂ => z₀ + w)).prod μ := by
      let Φ : Ω → Ω × (ℂ × Ω) := fun f => (stopMap2 0 f, (X f (th : ℝ) - X f 0, shiftMap2 th f))
      have hmΦ : Measurable Φ :=
        (measurable_stopMap2 0).prodMk
          (((measurable_X_eval (th : ℝ)).sub (measurable_X_eval 0)).prodMk (measurable_shiftMap2 th))
      let proj : Ω × (ℂ × Ω) → ℂ × Ω := fun p => (z₀ + p.2.1, p.2.2)
      have hm_proj : Measurable proj :=
        (measurable_const.add (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)
      have hcomp : Ψ₀ = proj ∘ Φ := rfl
      have hP1 : IsProbabilityMeasure (μ.map (stopMap2 0)) :=
        (Measure.isProbabilityMeasure_map_iff (f := stopMap2 0)
          (measurable_stopMap2 0).aemeasurable).mpr inferInstance
      have htriple := map_triple_2d_general hB (show (0 : ℝ≥0) ≤ th from bot_le)
      simp only [NNReal.coe_zero, tsub_zero] at htriple
      rw [hcomp, ← Measure.map_map hm_proj hmΦ]
      change (((μ.map Φ).map proj)) = _
      rw [htriple]
      have hm_add : Measurable (fun w : ℂ => z₀ + w) := measurable_const.add measurable_id
      have hproj_comp : proj = Prod.map (fun w : ℂ => z₀ + w) id ∘ Prod.snd := rfl
      rw [hproj_comp, ← Measure.map_map (hm_add.prodMap measurable_id)
        measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        ← Measure.map_prod_map _ _ hm_add measurable_id,
        Measure.map_id]
    have hdens := gauss2D_shift_le_smul_volume hth_ne z₀
    have h2pi : 2 * Real.pi * (th : ℝ) = Real.pi * T_len := by rw [hth_coe]; ring
    rw [h2pi] at hdens
    calc μ E_hit ≤ μ (Ψ₀ ⁻¹' sausageHitSet K M_tgt (T_len / 2) h) := measure_mono_ae hsub_ae
      _ = (μ.map Ψ₀) (sausageHitSet K M_tgt (T_len / 2) h) := (Measure.map_apply hmΨ₀ hmS).symm
      _ = (((gauss2D th).map (fun w : ℂ => z₀ + w)).prod μ) (sausageHitSet K M_tgt (T_len / 2) h) := by
          rw [hlaw_Ψ₀]
      _ = ∫⁻ x : ℂ, μ {ω : Ω | (x, ω) ∈ sausageHitSet K M_tgt (T_len / 2) h}
            ∂((gauss2D th).map (fun w : ℂ => z₀ + w)) := Measure.prod_apply hmS
      _ ≤ ∫⁻ x : ℂ, μ {ω : Ω | (x, ω) ∈ sausageHitSet K M_tgt (T_len / 2) h}
            ∂(ENNReal.ofReal (1 / (Real.pi * T_len)) • (volume : Measure ℂ)) :=
          lintegral_mono' hdens le_rfl
      _ = ENNReal.ofReal (1 / (Real.pi * T_len)) * sausageDelta μ K M_tgt (T_len / 2) h := by
          rw [lintegral_smul_measure, smul_eq_mul]; rfl
  -- Step C: Combine Step A, Step B, and Spitzer Wiener-sausage shift bound
  have hstepC := wiener_sausage_shift_bound hB hK_comp.isClosed hM_closed hMK hT hh_pos hrT
  have hloop_pos : 0 < μ GoodLoop := pos_prob_goodLoop hB
  have hloop_ne0 : μ GoodLoop ≠ 0 := hloop_pos.ne'
  have hloop_ne_top : μ GoodLoop ≠ ⊤ := measure_ne_top μ GoodLoop
  have hconst : ENNReal.ofReal (1 / (Real.pi * T_len)) * ENNReal.ofReal (4 * h / T_len) =
      ENNReal.ofReal (256 / (Real.pi * T_len ^ 2)) * ENNReal.ofReal (r ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [h]
    field_simp
    ring
  calc μ E_near
      = (μ GoodLoop)⁻¹ * (μ E_near * μ GoodLoop) := by
        rw [mul_comm (μ E_near), ← mul_assoc, ENNReal.inv_mul_cancel hloop_ne0 hloop_ne_top, one_mul]
    _ ≤ (μ GoodLoop)⁻¹ * (ENNReal.ofReal (1 / (Real.pi * T_len)) *
          (ENNReal.ofReal (4 * h / T_len) *
            ∫⁻ ω : Ω, (volume : Measure ℂ)
              {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂μ)) := by
        refine mul_le_mul_right (hstepA.trans (hstepB.trans ?_)) _
        exact mul_le_mul_right hstepC _
    _ = (μ GoodLoop)⁻¹ *
          ENNReal.ofReal (256 / (Real.pi * T_len ^ 2)) *
          ENNReal.ofReal (r ^ 2) *
          ∫⁻ ω : Ω, (volume : Measure ℂ)
            {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂μ := by
        rw [← mul_assoc (ENNReal.ofReal (1 / (Real.pi * T_len))), hconst]
        ring

/-! ### Volume bound on balls and single-target near-hit theorem -/

private lemma volume_closedBall_le_four_sq {L : ℝ} (hL : 0 ≤ L) :
    (volume : Measure ℂ) (Metric.closedBall (0 : ℂ) L) ≤ ENNReal.ofReal (4 * L ^ 2) := by
  have hsub : Metric.closedBall (0 : ℂ) L ⊆
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hz),
      abs_le.mp ((Complex.abs_im_le_norm z).trans hz)⟩
  calc (volume : Measure ℂ) (Metric.closedBall (0 : ℂ) L)
      ≤ (volume : Measure ℂ)
          (Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)) :=
        measure_mono hsub
    _ = volume (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) :=
        Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding _
    _ = ENNReal.ofReal (L - -L) * ENNReal.ofReal (L - -L) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    _ = ENNReal.ofReal (4 * L ^ 2) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

/-- Single frozen target near-hit probability bound `O(r^2)` with explicit quadratic dependence
    on the bounding radius `R_K` of `K`. -/
theorem single_target_near_hit_bound
    {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {T_len d : ℝ} (hT : 0 < T_len) (hd : 0 < d) :
    ∃ C₀ C₁ δ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < δ ∧
      ∀ (K : Set ℂ), IsCompact K → IsConnected K → d ≤ Metric.diam K →
        ∀ (R_K : ℝ), 0 ≤ R_K → (∀ z ∈ K, ‖z‖ ≤ R_K) →
        ∀ (z₀ : ℂ) (r : ℝ), 0 < r → r < δ →
          (P.prod P).real {g : Ω |
            Disjoint K ((fun t => z₀ + X g t) '' Set.Icc (0 : ℝ) T_len) ∧
            (K ∩ Metric.closedBall (z₀ + X g T_len) r).Nonempty}
          ≤ C₀ * (R_K ^ 2 + C₁) * r ^ 2 := by
  let μ := P.prod P
  have hpre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  have hloop_pos : 0 < μ GoodLoop := pos_prob_goodLoop hpre
  have hloop_ne_top : μ GoodLoop ≠ ⊤ := measure_ne_top μ GoodLoop
  have hloop_toReal_pos : 0 < (μ GoodLoop).toReal := ENNReal.toReal_pos hloop_pos.ne' hloop_ne_top
  set I_R_enn : ℝ≥0∞ := ∫⁻ ω : Ω, ENNReal.ofReal ((traceRadius (T_len / 2) ω) ^ 2) ∂μ
  have hI_R_lt : I_R_enn < ⊤ := lintegral_traceRadius_sq_lt_top hpre (by positivity)
  set C₀ : ℝ := (μ GoodLoop).toReal⁻¹ * (256 / (Real.pi * T_len ^ 2)) * 8
  set C₁ : ℝ := I_R_enn.toReal + 1
  set δ : ℝ := min (d / 400) (Real.sqrt (T_len / 256))
  have hC₀_pos : 0 < C₀ := by positivity
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ I_R_enn.toReal := ENNReal.toReal_nonneg
    linarith
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨C₀, C₁, δ, hC₀_pos, hC₁_pos, hδ_pos, ?_⟩
  intro K hK_comp hK_conn hK_diam R_K hR_K hK_rad z₀ r hr hrδ
  have hrd : r < d / 400 := hrδ.trans_le (min_le_left _ _)
  have hrT : 64 * r ^ 2 ≤ T_len / 4 := by
    have h1 : r < Real.sqrt (T_len / 256) := hrδ.trans_le (min_le_right _ _)
    have h2 : r ^ 2 ≤ (Real.sqrt (T_len / 256)) ^ 2 := pow_le_pow_left₀ hr.le h1.le 2
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith
  set E_near : Set Ω := {g : Ω |
    Disjoint K ((fun t => z₀ + X g t) '' Set.Icc (0 : ℝ) T_len) ∧
    (K ∩ Metric.closedBall (z₀ + X g T_len) r).Nonempty}
  have hE_meas : MeasurableSet E_near :=
    (measurableSet_disjoint_trace hK_comp.isClosed z₀ hT.le).inter
      (measurableSet_near_compact hK_comp z₀ T_len r)
  have hE_stop : stopMap2 T_len.toNNReal ⁻¹' E_near = E_near := by
    ext g
    have htT : (T_len.toNNReal : ℝ) = T_len := Real.coe_toNNReal T_len hT.le
    have him : (fun t => z₀ + X (stopMap2 T_len.toNNReal g) t) '' Set.Icc (0 : ℝ) T_len =
        (fun t => z₀ + X g t) '' Set.Icc (0 : ℝ) T_len := by
      ext z; simp only [Set.mem_image]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [X_stopMap2_of_le T_len.toNNReal g (by rw [htT]; exact ht.2)]
    simp only [E_near, Set.mem_preimage, Set.mem_ofPred_eq, him]
    rw [X_stopMap2_of_le T_len.toNNReal g (by rw [htT])]
  have hE_avoid : ∀ g ∈ E_near, ∀ u ∈ Set.Icc (0 : ℝ) T_len, z₀ + X g u ∉ K := fun g hg u hu hmem =>
    Set.disjoint_left.mp hg.1 hmem ⟨u, hu, rfl⟩
  have hmaster := master_near_hit_bound hpre hT hd hK_comp hK_conn hK_diam
    hK_comp.isClosed subset_rfl hr hrd hrT hE_meas hE_stop hE_avoid
    (fun g hg => hg.2) (fun _ _ => Set.inter_subset_left)
  have hvol_le : ∫⁻ ω : Ω, (volume : Measure ℂ)
      {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ K} ∂μ ≤
      ENNReal.ofReal 8 * (ENNReal.ofReal (R_K ^ 2) + I_R_enn) := by
    have hpt : ∀ ω : Ω, (volume : Measure ℂ)
        {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ K} ≤
        ENNReal.ofReal 8 * (ENNReal.ofReal (R_K ^ 2) + ENNReal.ofReal ((traceRadius (T_len / 2) ω) ^ 2)) := by
      intro ω
      have hsub : {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ K} ⊆
          Metric.closedBall (0 : ℂ) (R_K + traceRadius (T_len / 2) ω) := by
        rintro x ⟨u, hu, huK⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖x + X ω u‖ ≤ R_K := hK_rad _ huK
        have h2 : ‖X ω u‖ ≤ traceRadius (T_len / 2) ω := norm_X_le_traceRadius hu
        calc ‖x‖ = ‖(x + X ω u) - X ω u‖ := by ring_nf
          _ ≤ ‖x + X ω u‖ + ‖X ω u‖ := norm_sub_le _ _
          _ ≤ R_K + traceRadius (T_len / 2) ω := add_le_add h1 h2
      have hnn : 0 ≤ R_K + traceRadius (T_len / 2) ω := by
        exact add_nonneg hR_K (traceRadius_nonneg (by positivity) ω)
      have hsq : 4 * (R_K + traceRadius (T_len / 2) ω) ^ 2 ≤
          8 * (R_K ^ 2 + (traceRadius (T_len / 2) ω) ^ 2) := by
        nlinarith only [sq_nonneg (R_K - traceRadius (T_len / 2) ω)]
      calc (volume : Measure ℂ) {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ K}
          ≤ (volume : Measure ℂ) (Metric.closedBall (0 : ℂ) (R_K + traceRadius (T_len / 2) ω)) :=
            measure_mono hsub
        _ ≤ ENNReal.ofReal (4 * (R_K + traceRadius (T_len / 2) ω) ^ 2) :=
            volume_closedBall_le_four_sq hnn
        _ ≤ ENNReal.ofReal (8 * (R_K ^ 2 + (traceRadius (T_len / 2) ω) ^ 2)) :=
            ENNReal.ofReal_le_ofReal hsq
        _ = ENNReal.ofReal 8 *
              (ENNReal.ofReal (R_K ^ 2) + ENNReal.ofReal ((traceRadius (T_len / 2) ω) ^ 2)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have hm_r : Measurable (fun ω : Ω => ENNReal.ofReal ((traceRadius (T_len / 2) ω) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((measurable_traceRadius (by positivity)).pow_const 2)
    have hm_add : Measurable (fun ω : Ω =>
        ENNReal.ofReal (R_K ^ 2) + ENNReal.ofReal ((traceRadius (T_len / 2) ω) ^ 2)) :=
      measurable_const.add hm_r
    calc ∫⁻ ω : Ω, (volume : Measure ℂ)
          {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ K} ∂μ
        ≤ ∫⁻ ω : Ω, ENNReal.ofReal 8 *
            (ENNReal.ofReal (R_K ^ 2) + ENNReal.ofReal ((traceRadius (T_len / 2) ω) ^ 2)) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal 8 * (ENNReal.ofReal (R_K ^ 2) + I_R_enn) := by
          rw [lintegral_const_mul _ hm_add, lintegral_add_right _ hm_r, lintegral_const,
            measure_univ, mul_one]
  have hbound_enn : μ E_near ≤
      (μ GoodLoop)⁻¹ * ENNReal.ofReal (256 / (Real.pi * T_len ^ 2)) * ENNReal.ofReal (r ^ 2) *
        (ENNReal.ofReal 8 * (ENNReal.ofReal (R_K ^ 2) + I_R_enn)) :=
    hmaster.trans (mul_le_mul_right hvol_le _)
  have hrhs_ne_top :
      (μ GoodLoop)⁻¹ * ENNReal.ofReal (256 / (Real.pi * T_len ^ 2)) * ENNReal.ofReal (r ^ 2) *
        (ENNReal.ofReal 8 * (ENNReal.ofReal (R_K ^ 2) + I_R_enn)) ≠ ⊤ := by
    have h1 : (μ GoodLoop)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hloop_pos.ne'
    have h2 : ENNReal.ofReal (R_K ^ 2) + I_R_enn ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hI_R_lt⟩).ne
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top h1 ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2)
  have hreal := ENNReal.toReal_mono hrhs_ne_top hbound_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sq_nonneg r),
    ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hI_R_lt.ne,
    ENNReal.toReal_ofReal (sq_nonneg R_K)] at hreal
  change (μ E_near).toReal ≤ C₀ * (R_K ^ 2 + C₁) * r ^ 2
  have hstep : (μ GoodLoop).toReal⁻¹ * (256 / (Real.pi * T_len ^ 2)) * r ^ 2 *
      (8 * (R_K ^ 2 + I_R_enn.toReal)) =
      C₀ * (R_K ^ 2 + I_R_enn.toReal) * r ^ 2 := by
    dsimp only [C₀]; ring
  rw [hstep] at hreal
  have hC1_ge : R_K ^ 2 + I_R_enn.toReal ≤ R_K ^ 2 + C₁ := by dsimp only [C₁]; linarith
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC1_ge hC₀_pos.le) (sq_nonneg r))

/-! ### Double-target near-hit `o(r^2)` theorem -/

private lemma exists_radius_close_inter {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ z : ℂ, (K₁ ∩ Metric.closedBall z r₀).Nonempty →
      (K₂ ∩ Metric.closedBall z r₀).Nonempty →
      ∃ p ∈ K₁ ∩ K₂, dist z p ≤ ε := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ z a b : ℂ, a ∈ K₁ ∧ dist a z ≤ 1 / ((n : ℝ) + 1) ∧
      b ∈ K₂ ∧ dist b z ≤ 1 / ((n : ℝ) + 1) ∧ ∀ p ∈ K₁ ∩ K₂, ε < dist z p := by
    intro n
    obtain ⟨z, ⟨a, haK, haz⟩, ⟨b, hbK, hbz⟩, hfar⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨z, a, b, haK, Metric.mem_closedBall.mp haz, hbK, Metric.mem_closedBall.mp hbz, hfar⟩
  choose z a b haK haz hbK hbz hfar using hseq
  obtain ⟨p, hpK₁, φ, hφ_mono, hφ_lim⟩ := hK₁.tendsto_subseq haK
  have hinv_lim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (g := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    have hle : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
    gcongr
  have hz_lim : Filter.Tendsto (fun n : ℕ => z (φ n)) Filter.atTop (nhds p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1) + dist (a (φ n)) p) ?_ ?_
    · intro n
      calc dist (z (φ n)) p ≤ dist (z (φ n)) (a (φ n)) + dist (a (φ n)) p := dist_triangle _ _ _
        _ = dist (a (φ n)) (z (φ n)) + dist (a (φ n)) p := by rw [dist_comm]
        _ ≤ 1 / ((φ n : ℝ) + 1) + dist (a (φ n)) p := add_le_add_left (haz (φ n)) _
    · simpa using hinv_lim.add (tendsto_iff_dist_tendsto_zero.mp hφ_lim)
  have hb_lim : Filter.Tendsto (fun n : ℕ => b (φ n)) Filter.atTop (nhds p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1) + dist (z (φ n)) p) ?_ ?_
    · intro n
      calc dist (b (φ n)) p ≤ dist (b (φ n)) (z (φ n)) + dist (z (φ n)) p := dist_triangle _ _ _
        _ ≤ 1 / ((φ n : ℝ) + 1) + dist (z (φ n)) p := add_le_add_left (hbz (φ n)) _
    · simpa using hinv_lim.add (tendsto_iff_dist_tendsto_zero.mp hz_lim)
  have hpK₂ : p ∈ K₂ := hK₂.isClosed.mem_of_tendsto hb_lim (Filter.Eventually.of_forall fun n => hbK (φ n))
  have hdist0 : Filter.Tendsto (fun n : ℕ => dist (z (φ n)) p) Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hz_lim
  have hle0 : ε ≤ 0 :=
    ge_of_tendsto hdist0 (Filter.Eventually.of_forall fun n => (hfar (φ n) p ⟨hpK₁, hpK₂⟩).le)
  linarith

private def sausageBallSet (w ε : ℝ) (ω : Ω) : Set ℂ :=
  {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) w, x + X ω u ∈ Metric.closedBall (0 : ℂ) ε}

private lemma measurable_volume_sausageBallSet {w ε : ℝ} (hw : 0 ≤ w) :
    Measurable (fun ω : Ω => (volume : Measure ℂ) (sausageBallSet w ε ω)) := by
  let sw : Ω × ℂ → ℂ × Ω := fun p => (p.2, p.1)
  have hmsw : Measurable sw := measurable_snd.prodMk measurable_fst
  let S : Set (Ω × ℂ) :=
    sw ⁻¹' {p : ℂ × Ω | ∃ u ∈ Set.Icc (0 : ℝ) w, p.1 + X p.2 u ∈ Metric.closedBall (0 : ℂ) ε}
  have hS_meas : MeasurableSet S :=
    (measurableSet_hit Metric.isClosed_closedBall hw).preimage hmsw
  have h0 : Measurable (Set.indicator S (1 : Ω × ℂ → ℝ≥0∞)) :=
    measurable_const.indicator hS_meas
  have h' := h0.lintegral_prod_right' (ν := (volume : Measure ℂ))
  have hfun : (fun ω : Ω => ∫⁻ x : ℂ, Set.indicator S (1 : Ω × ℂ → ℝ≥0∞) (ω, x) ∂volume) =
      fun ω : Ω => (volume : Measure ℂ) (sausageBallSet w ε ω) := by
    ext ω
    have hslice : (fun x : ℂ => Set.indicator S (1 : Ω × ℂ → ℝ≥0∞) (ω, x)) =
        Set.indicator ((fun x : ℂ => (ω, x)) ⁻¹' S) (1 : ℂ → ℝ≥0∞) := by
      ext x; rfl
    have hm_mk : Measurable (fun x : ℂ => (ω, x)) := measurable_const.prodMk measurable_id
    rw [hslice, lintegral_indicator_one (hS_meas.preimage hm_mk)]
    rfl
  rwa [hfun] at h'

private lemma tendsto_lintegral_sausageBallSet
    {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {w : ℝ} (hw : 0 ≤ w) :
    Filter.Tendsto
      (fun n : ℕ => ∫⁻ ω : Ω, (volume : Measure ℂ) (sausageBallSet w ((2 : ℝ) / ((n : ℝ) + 1)) ω) ∂(P.prod P))
      Filter.atTop (nhds 0) := by
  let μ := P.prod P
  let Fseq : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    (volume : Measure ℂ) (sausageBallSet w ((2 : ℝ) / ((n : ℝ) + 1)) ω)
  let bound : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal 8 * (ENNReal.ofReal 4 + ENNReal.ofReal ((traceRadius w ω) ^ 2))
  have hF_meas : ∀ n : ℕ, Measurable (Fseq n) := fun n => measurable_volume_sausageBallSet hw
  have hbound_le : ∀ n : ℕ, ∀ ω : Ω, Fseq n ω ≤ bound ω := by
    intro n ω
    have hε_le : (2 : ℝ) / ((n : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hsub : sausageBallSet w ((2 : ℝ) / ((n : ℝ) + 1)) ω ⊆
        Metric.closedBall (0 : ℂ) (2 + traceRadius w ω) := by
      rintro x ⟨u, hu, hball⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hball ⊢
      have h2 : ‖X ω u‖ ≤ traceRadius w ω := norm_X_le_traceRadius hu
      calc ‖x‖ = ‖(x + X ω u) - X ω u‖ := by ring_nf
        _ ≤ ‖x + X ω u‖ + ‖X ω u‖ := norm_sub_le _ _
        _ ≤ 2 + traceRadius w ω := by linarith
    have hsq : 4 * (2 + traceRadius w ω) ^ 2 ≤ 8 * (4 + (traceRadius w ω) ^ 2) := by
      nlinarith only [sq_nonneg (2 - traceRadius w ω)]
    calc Fseq n ω ≤ (volume : Measure ℂ) (Metric.closedBall (0 : ℂ) (2 + traceRadius w ω)) :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal (4 * (2 + traceRadius w ω) ^ 2) :=
          volume_closedBall_le_four_sq (add_nonneg (by norm_num) (traceRadius_nonneg hw ω))
      _ ≤ ENNReal.ofReal (8 * (4 + (traceRadius w ω) ^ 2)) := ENNReal.ofReal_le_ofReal hsq
      _ = bound ω := by
          dsimp only [bound]
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
  have hbound_fin : ∫⁻ ω : Ω, bound ω ∂μ ≠ ⊤ := by
    have hm_r : Measurable (fun ω : Ω => ENNReal.ofReal ((traceRadius w ω) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((measurable_traceRadius hw).pow_const 2)
    have hm_add : Measurable (fun ω : Ω =>
        ENNReal.ofReal 4 + ENNReal.ofReal ((traceRadius w ω) ^ 2)) :=
      measurable_const.add hm_r
    have hcalc : ∫⁻ ω : Ω, bound ω ∂μ =
        ENNReal.ofReal 8 * (ENNReal.ofReal 4 + ∫⁻ ω : Ω, ENNReal.ofReal ((traceRadius w ω) ^ 2) ∂μ) := by
      dsimp only [bound]
      rw [lintegral_const_mul _ hm_add, lintegral_add_right _ hm_r, lintegral_const,
        measure_univ, mul_one]
    rw [hcalc]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, lintegral_traceRadius_sq_lt_top hB hw⟩)).ne
  have hlim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n : ℕ => Fseq n ω) Filter.atTop (nhds 0) := by
    filter_upwards [ae_volume_T_u_eq_zero hB hw] with ω hT0
    have hs_meas : ∀ n : ℕ, NullMeasurableSet (sausageBallSet w ((2 : ℝ) / ((n : ℝ) + 1)) ω) volume := fun n =>
      ((measurableSet_hit Metric.isClosed_closedBall hw).preimage
        (measurable_id.prodMk measurable_const)).nullMeasurableSet
    have hs_anti : Antitone (fun n : ℕ => sausageBallSet w ((2 : ℝ) / ((n : ℝ) + 1)) ω) := by
      intro m n hmn x ⟨u, hu, hball⟩
      refine ⟨u, hu, Metric.closedBall_subset_closedBall ?_ hball⟩
      have hle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      gcongr
    have hs_fin : ∃ i : ℕ, (volume : Measure ℂ) (sausageBallSet w ((2 : ℝ) / ((i : ℝ) + 1)) ω) ≠ ⊤ := by
      refine ⟨0, ne_top_of_le_ne_top ?_ (hbound_le 0 ω)⟩
      dsimp only [bound]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    have hinter : ⋂ n : ℕ, sausageBallSet w ((2 : ℝ) / ((n : ℝ) + 1)) ω =
        (fun z : ℂ => (0 : ℂ) - z) '' T ω w := by
      ext x
      simp only [Set.mem_iInter, sausageBallSet, Set.mem_ofPred_eq, Metric.mem_closedBall,
        dist_zero_right, Set.mem_image, T, zero_sub]
      constructor
      · intro h
        have hcont : Continuous (fun u : ℝ => ‖x + X ω u‖) :=
          continuous_norm.comp (continuous_const.add (continuous_X ω))
        obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hw⟩ hcont.continuousOn
        have hzero : ‖x + X ω u₀‖ = 0 := by
          apply le_antisymm _ (norm_nonneg _)
          by_contra hpos
          push Not at hpos
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hpos)
          obtain ⟨u, hu, hle⟩ := h n
          have h1 : ‖x + X ω u₀‖ ≤ ‖x + X ω u‖ := hmin hu
          have h2 : (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
          linarith
        have hxeq : x = -X ω u₀ := by
          have : x + X ω u₀ = 0 := norm_eq_zero.mp hzero
          linear_combination this
        exact ⟨X ω u₀, ⟨u₀, hu₀, rfl⟩, hxeq.symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩ n
        refine ⟨u, hu, ?_⟩
        have hpos : (0 : ℝ) ≤ (2 : ℝ) / ((n : ℝ) + 1) := by positivity
        simpa using hpos
    have htend := tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
    rw [hinter, volume_image_sub_left, hT0] at htend
    exact htend
  have hdom := tendsto_lintegral_of_dominated_convergence bound hF_meas
    (fun n => Filter.Eventually.of_forall (hbound_le n)) hbound_fin hlim
  simpa using hdom

/-- Double frozen target near-hit probability is `o(r^2)` whenever `K₁ ∩ K₂` is finite. -/
theorem double_target_near_hit_tendsto_zero
    {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {T_len d : ℝ} (hT : 0 < T_len) (hd : 0 < d)
    {K₁ K₂ : Set ℂ}
    (hK₁_comp : IsCompact K₁) (hK₁_conn : IsConnected K₁) (hK₁_diam : d ≤ Metric.diam K₁)
    (hK₂_comp : IsCompact K₂) (_hK₂_conn : IsConnected K₂) (_hK₂_diam : d ≤ Metric.diam K₂)
    (hFin : (K₁ ∩ K₂).Finite) (z₀ : ℂ) :
    Filter.Tendsto
      (fun r : ℝ =>
        (P.prod P).real {g : Ω |
          Disjoint K₁ ((fun t => z₀ + X g t) '' Set.Icc (0 : ℝ) T_len) ∧
          Disjoint K₂ ((fun t => z₀ + X g t) '' Set.Icc (0 : ℝ) T_len) ∧
          (K₁ ∩ Metric.closedBall (z₀ + X g T_len) r).Nonempty ∧
          (K₂ ∩ Metric.closedBall (z₀ + X g T_len) r).Nonempty} / r ^ 2)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  let μ := P.prod P
  have hpre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  have hloop_pos : 0 < μ GoodLoop := pos_prob_goodLoop hpre
  have hloop_ne_top : μ GoodLoop ≠ ⊤ := measure_ne_top μ GoodLoop
  have hloop_toReal_pos : 0 < (μ GoodLoop).toReal := ENNReal.toReal_pos hloop_pos.ne' hloop_ne_top
  set C_univ : ℝ := (μ GoodLoop).toReal⁻¹ * (256 / (Real.pi * T_len ^ 2))
  have hC_pos : 0 < C_univ := by positivity
  set F_int : Finset ℂ := hFin.toFinset
  set N_card : ℝ := (F_int.card : ℝ) + 1
  have hN_pos : 0 < N_card := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have htend := tendsto_lintegral_sausageBallSet hpre (w := T_len / 2) (by positivity)
  have hthresh_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (η / (2 * C_univ * N_card)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hev := htend.eventually (gt_mem_nhds hthresh_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨n, hn⟩ := hev
  have hVn_lt : ∫⁻ ω : Ω, (volume : Measure ℂ)
      (sausageBallSet (T_len / 2) ((2 : ℝ) / ((n : ℝ) + 1)) ω) ∂μ <
      ENNReal.ofReal (η / (2 * C_univ * N_card)) := hn n le_rfl
  have hVn_ne_top : ∫⁻ ω : Ω, (volume : Measure ℂ)
      (sausageBallSet (T_len / 2) ((2 : ℝ) / ((n : ℝ) + 1)) ω) ∂μ ≠ ⊤ :=
    (hVn_lt.trans ENNReal.ofReal_lt_top).ne
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have h2ε : 2 * ε = (2 : ℝ) / ((n : ℝ) + 1) := by dsimp only [ε]; ring
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_radius_close_inter hK₁_comp hK₂_comp hε_pos
  set δ_η : ℝ := min r₀ (min (ε / 3500) (min (d / 400) (Real.sqrt (T_len / 256))))
  have hδ_pos : 0 < δ_η :=
    lt_min hr₀_pos (lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))))
  refine ⟨δ_η, hδ_pos, fun r hr_pos hr_dist => ?_⟩
  rw [Set.mem_Ioi] at hr_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
  have hr_r0 : r < r₀ := hr_dist.trans_le (min_le_left _ _)
  have hr_eps : r < ε / 3500 :=
    hr_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_d : r < d / 400 :=
    hr_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_T : 64 * r ^ 2 ≤ T_len / 4 := by
    have h1 : r < Real.sqrt (T_len / 256) :=
      hr_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : r ^ 2 ≤ (Real.sqrt (T_len / 256)) ^ 2 := pow_le_pow_left₀ hr_pos.le h1.le 2
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith
  set E_dbl : Set Ω := {g : Ω |
    Disjoint K₁ ((fun t => z₀ + X g t) '' Set.Icc (0 : ℝ) T_len) ∧
    Disjoint K₂ ((fun t => z₀ + X g t) '' Set.Icc (0 : ℝ) T_len) ∧
    (K₁ ∩ Metric.closedBall (z₀ + X g T_len) r).Nonempty ∧
    (K₂ ∩ Metric.closedBall (z₀ + X g T_len) r).Nonempty}
  set M_tgt : Set ℂ := K₁ ∩ ⋃ p ∈ F_int, Metric.closedBall p (2 * ε)
  have hU_closed : IsClosed (⋃ p ∈ F_int, Metric.closedBall p (2 * ε)) := by
    induction F_int using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact Metric.isClosed_closedBall.union ih
  have hM_closed : IsClosed M_tgt := hK₁_comp.isClosed.inter hU_closed
  have hE_meas : MeasurableSet E_dbl :=
    (measurableSet_disjoint_trace hK₁_comp.isClosed z₀ hT.le).inter
      ((measurableSet_disjoint_trace hK₂_comp.isClosed z₀ hT.le).inter
        ((measurableSet_near_compact hK₁_comp z₀ T_len r).inter
          (measurableSet_near_compact hK₂_comp z₀ T_len r)))
  have hE_stop : stopMap2 T_len.toNNReal ⁻¹' E_dbl = E_dbl := by
    ext g
    have htT : (T_len.toNNReal : ℝ) = T_len := Real.coe_toNNReal T_len hT.le
    have him : (fun t => z₀ + X (stopMap2 T_len.toNNReal g) t) '' Set.Icc (0 : ℝ) T_len =
        (fun t => z₀ + X g t) '' Set.Icc (0 : ℝ) T_len := by
      ext z; simp only [Set.mem_image]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [X_stopMap2_of_le T_len.toNNReal g (by rw [htT]; exact ht.2)]
    simp only [E_dbl, Set.mem_preimage, Set.mem_ofPred_eq, him]
    rw [X_stopMap2_of_le T_len.toNNReal g (by rw [htT])]
  have hE_avoid : ∀ g ∈ E_dbl, ∀ u ∈ Set.Icc (0 : ℝ) T_len, z₀ + X g u ∉ K₁ := fun g hg u hu hmem =>
    Set.disjoint_left.mp hg.1 hmem ⟨u, hu, rfl⟩
  have hE_sub : ∀ g ∈ E_dbl, K₁ ∩ Metric.closedBall (z₀ + X g T_len) (3500 * r) ⊆ M_tgt := by
    intro g hg y ⟨hyK₁, hyball⟩
    have h1 : (K₁ ∩ Metric.closedBall (z₀ + X g T_len) r₀).Nonempty :=
      hg.2.2.1.mono (Set.inter_subset_inter_right K₁ (Metric.closedBall_subset_closedBall hr_r0.le))
    have h2 : (K₂ ∩ Metric.closedBall (z₀ + X g T_len) r₀).Nonempty :=
      hg.2.2.2.mono (Set.inter_subset_inter_right K₂ (Metric.closedBall_subset_closedBall hr_r0.le))
    obtain ⟨p, hp_inter, hzp⟩ := hr₀ (z₀ + X g T_len) h1 h2
    refine ⟨hyK₁, Set.mem_iUnion₂.mpr ⟨p, hFin.mem_toFinset.mpr hp_inter, ?_⟩⟩
    rw [Metric.mem_closedBall] at hyball ⊢
    calc dist y p ≤ dist y (z₀ + X g T_len) + dist (z₀ + X g T_len) p := dist_triangle _ _ _
      _ ≤ 3500 * r + ε := add_le_add hyball hzp
      _ ≤ 2 * ε := by linarith
  have hmaster := master_near_hit_bound hpre hT hd hK₁_comp hK₁_conn hK₁_diam
    hM_closed Set.inter_subset_left hr_pos hr_d hr_T hE_meas hE_stop hE_avoid
    (fun g hg => hg.2.2.1) hE_sub
  have hvol_le : ∫⁻ ω : Ω, (volume : Measure ℂ)
      {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂μ ≤
      (F_int.card : ℝ≥0∞) *
        ∫⁻ ω : Ω, (volume : Measure ℂ) (sausageBallSet (T_len / 2) (2 * ε) ω) ∂μ := by
    have hpt : ∀ ω : Ω, (volume : Measure ℂ)
        {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ≤
        (F_int.card : ℝ≥0∞) * (volume : Measure ℂ) (sausageBallSet (T_len / 2) (2 * ε) ω) := by
      intro ω
      have hsub : {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ⊆
          ⋃ p ∈ F_int, (fun y : ℂ => p + y) '' sausageBallSet (T_len / 2) (2 * ε) ω := by
        rintro x ⟨u, hu, ⟨_, huU⟩⟩
        rw [Set.mem_iUnion₂] at huU ⊢
        rcases huU with ⟨p, hp, hball⟩
        refine ⟨p, hp, x - p, ⟨u, hu, ?_⟩, by ring⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hball
        have heq : x - p + X ω u = x + X ω u - p := by ring
        rwa [heq]
      calc (volume : Measure ℂ) {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt}
          ≤ (volume : Measure ℂ) (⋃ p ∈ F_int, (fun y : ℂ => p + y) '' sausageBallSet (T_len / 2) (2 * ε) ω) :=
            measure_mono hsub
        _ ≤ ∑ p ∈ F_int, (volume : Measure ℂ) ((fun y : ℂ => p + y) '' sausageBallSet (T_len / 2) (2 * ε) ω) :=
            measure_biUnion_finset_le _ _
        _ = ∑ _p ∈ F_int, (volume : Measure ℂ) (sausageBallSet (T_len / 2) (2 * ε) ω) := by
            refine Finset.sum_congr rfl fun p _ => volume_image_add_left p _
        _ = (F_int.card : ℝ≥0∞) * (volume : Measure ℂ) (sausageBallSet (T_len / 2) (2 * ε) ω) := by
            simp [Finset.sum_const]
    calc ∫⁻ ω : Ω, (volume : Measure ℂ)
          {x : ℂ | ∃ u ∈ Set.Icc (0 : ℝ) (T_len / 2), x + X ω u ∈ M_tgt} ∂μ
        ≤ ∫⁻ ω : Ω, (F_int.card : ℝ≥0∞) * (volume : Measure ℂ) (sausageBallSet (T_len / 2) (2 * ε) ω) ∂μ :=
          lintegral_mono hpt
      _ = (F_int.card : ℝ≥0∞) *
            ∫⁻ ω : Ω, (volume : Measure ℂ) (sausageBallSet (T_len / 2) (2 * ε) ω) ∂μ :=
          lintegral_const_mul _ (measurable_volume_sausageBallSet (by positivity))
  have hbound_enn : μ E_dbl ≤
      (μ GoodLoop)⁻¹ * ENNReal.ofReal (256 / (Real.pi * T_len ^ 2)) * ENNReal.ofReal (r ^ 2) *
        ((F_int.card : ℝ≥0∞) *
          ∫⁻ ω : Ω, (volume : Measure ℂ) (sausageBallSet (T_len / 2) (2 * ε) ω) ∂μ) :=
    hmaster.trans (mul_le_mul_right hvol_le _)
  rw [h2ε] at hbound_enn
  have hrhs_ne_top :
      (μ GoodLoop)⁻¹ * ENNReal.ofReal (256 / (Real.pi * T_len ^ 2)) * ENNReal.ofReal (r ^ 2) *
        ((F_int.card : ℝ≥0∞) *
          ∫⁻ ω : Ω, (volume : Measure ℂ) (sausageBallSet (T_len / 2) ((2 : ℝ) / ((n : ℝ) + 1)) ω) ∂μ) ≠ ⊤ := by
    have h1 : (μ GoodLoop)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hloop_pos.ne'
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top h1 ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hVn_ne_top)
  have hreal := ENNReal.toReal_mono hrhs_ne_top hbound_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sq_nonneg r),
    ENNReal.toReal_natCast] at hreal
  have hVn_real : (∫⁻ ω : Ω, (volume : Measure ℂ)
      (sausageBallSet (T_len / 2) ((2 : ℝ) / ((n : ℝ) + 1)) ω) ∂μ).toReal ≤
      η / (2 * C_univ * N_card) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVn_lt.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hdiv_le : μ.real E_dbl / r ^ 2 ≤ η / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
    change (μ E_dbl).toReal ≤ (η / 2) * r ^ 2
    have hF_le_N : (F_int.card : ℝ) ≤ N_card := by dsimp only [N_card]; linarith
    have hmul_eq : (μ GoodLoop).toReal⁻¹ * (256 / (Real.pi * T_len ^ 2)) * r ^ 2 *
        ((F_int.card : ℝ) *
          (∫⁻ ω : Ω, (volume : Measure ℂ)
            (sausageBallSet (T_len / 2) ((2 : ℝ) / ((n : ℝ) + 1)) ω) ∂μ).toReal) =
        C_univ * (F_int.card : ℝ) *
          (∫⁻ ω : Ω, (volume : Measure ℂ)
            (sausageBallSet (T_len / 2) ((2 : ℝ) / ((n : ℝ) + 1)) ω) ∂μ).toReal * r ^ 2 := by
      dsimp only [C_univ]; ring
    rw [hmul_eq] at hreal
    have hcoeff : C_univ * (F_int.card : ℝ) *
        (∫⁻ ω : Ω, (volume : Measure ℂ)
          (sausageBallSet (T_len / 2) ((2 : ℝ) / ((n : ℝ) + 1)) ω) ∂μ).toReal ≤ η / 2 := by
      calc C_univ * (F_int.card : ℝ) *
            (∫⁻ ω : Ω, (volume : Measure ℂ)
              (sausageBallSet (T_len / 2) ((2 : ℝ) / ((n : ℝ) + 1)) ω) ∂μ).toReal
          ≤ C_univ * N_card * (η / (2 * C_univ * N_card)) := by
            have h1 : C_univ * (F_int.card : ℝ) ≤ C_univ * N_card :=
              mul_le_mul_of_nonneg_left hF_le_N hC_pos.le
            exact mul_le_mul h1 hVn_real ENNReal.toReal_nonneg (by positivity)
        _ = η / 2 := by field_simp
    exact hreal.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg r))
  have hnn : 0 ≤ μ.real E_dbl / r ^ 2 := div_nonneg ENNReal.toReal_nonneg (sq_nonneg r)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end

end Conjectures.BrownianBuriedPoints.FrozenTargets
