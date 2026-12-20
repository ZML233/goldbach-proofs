import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Conjectures.BrownianBuriedPoints.OrderedVisits.HarmonicMVP
import Conjectures.BrownianBuriedPoints.OrderedVisits.RotationalTube
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsExitHarmonic

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.OrderedVisitsHarmonicMVP
open Conjectures.BrownianBuriedPoints.OrderedVisitsRotationalTube
open scoped ENNReal NNReal Real

noncomputable section

lemma probReal_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {s : Set α} : μ.real s ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

/-! ### Generic Exit-Event Continuity, Circular MVP, and Harmonicity Engine -/

set_option maxHeartbeats 600000 in
/-- Gaussian smoothing at tiny deterministic time `t₀` proves continuity of any local exit probability. -/
lemma exitProb_continuousOn_of_local {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (Ev : ℂ → Set Ω)
    (hEv_meas : MeasurableSet {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1})
    (hloc : ∀ z ∈ V, ∀ r > 0, Metric.ball z r ⊆ V → ∀ t₀ : ℝ≥0, ∀ f : Ω,
      (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), z + X f s ∈ Metric.ball z r) →
      (f ∈ Ev z ↔ shiftMap2 t₀ f ∈ Ev (z + X f t₀))) :
    ContinuousOn (fun z : ℂ => (P.prod P).real (Ev z)) V := by
  let μ := P.prod P
  set v : ℂ → ℝ := fun z => μ.real (Ev z)
  have hv_meas : Measurable (Set.indicator V v) := by
    have hm1 : Measurable (fun z : ℂ => μ (Prod.mk z ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1})) :=
      measurable_measure_prodMk_left hEv_meas
    have heq : Set.indicator V v = fun z : ℂ =>
        (μ (Prod.mk z ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1})).toReal := by
      ext z
      by_cases hz : z ∈ V
      · rw [Set.indicator_of_mem hz]
        have : Prod.mk z ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1} = Ev z := by ext f; simp [hz]
        rw [this]; rfl
      · rw [Set.indicator_of_notMem hz]
        have : Prod.mk z ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1} = ∅ := by ext f; simp [hz]
        rw [this, measure_empty, ENNReal.toReal_zero]
    rw [heq]
    exact hm1.ennreal_toReal
  have hv_bd : ∀ z : ℂ, 0 ≤ Set.indicator V v z ∧ Set.indicator V v z ≤ 1 := fun z => by
    by_cases hz : z ∈ V
    · rw [Set.indicator_of_mem hz]
      exact ⟨measureReal_nonneg, probReal_le_one⟩
    · rw [Set.indicator_of_notMem hz]; norm_num
  -- Prove continuity at each `z₀ ∈ V`
  intro z₀ hz₀
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  -- Pick `t₀ > 0` so small that `μ {sup_{[0, t₀]} ‖X‖ ≥ r / 4} < ε / 8`
  set K₁ : ℝ := (∫⁻ ω, dyadicSum ω ∂P).toReal
  have hK₁_ne : ∫⁻ ω, dyadicSum ω ∂P ≠ ⊤ := (lintegral_dyadicSum_lt_top hB).ne
  have hK₁_nn : 0 ≤ K₁ := ENNReal.toReal_nonneg
  set t₀_real : ℝ := (ε * r / (128 * (K₁ + 1))) ^ 2
  have ht₀_pos : 0 < t₀_real := by positivity
  set t₀ : ℝ≥0 := t₀_real.toNNReal
  have ht₀_coe : (t₀ : ℝ) = t₀_real := Real.coe_toNNReal _ ht₀_pos.le
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    have h1 : (t₀ : ℝ) = 0 := by simp [h0]
    linarith
  set Small : Set Ω := {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), ‖X f s‖ ≤ r / 4}
  have hSmall_m : MeasurableSet Small := measurableSet_forall_Icc_norm_le (ht₀_coe ▸ ht₀_pos)
  have hSmall_stop : stopMap2 t₀ ⁻¹' Small = Small := by
    ext f
    simp only [Small, Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall_congr' fun s => imp_congr_right fun hs => ?_
    rw [X_stopMap2_of_le t₀ f hs.2]
  have hSmall_compl : μ.real Smallᶜ < ε / 4 := by
    have hsub : Smallᶜ ⊆ {f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), r / 4 ≤ ‖X f s‖} := by
      intro f hf
      simp only [Small, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hf
      rcases hf with ⟨s, hs, hlt⟩
      exact ⟨s, hs, hlt.le⟩
    have hle := (measure_mono hsub).trans (prob_sup_norm_ge_le hB ht₀_ne (by positivity : 0 < r / 4))
    have hreal : μ.real Smallᶜ ≤ (4 * Real.sqrt (t₀ : ℝ) / (r / 4)) * K₁ := by
      have h1 : μ Smallᶜ ≤ ENNReal.ofReal ((4 * Real.sqrt (t₀ : ℝ) / (r / 4)) * K₁) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK₁_ne]; exact hle
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have hsqrt : Real.sqrt (t₀ : ℝ) = ε * r / (128 * (K₁ + 1)) := by
      rw [ht₀_coe]; exact Real.sqrt_sq (by positivity)
    rw [hsqrt] at hreal
    have hcalc : (4 * (ε * r / (128 * (K₁ + 1))) / (r / 4)) * K₁ =
        (ε / 8) * (K₁ / (K₁ + 1)) := by field_simp [hr.ne', show K₁ + 1 ≠ 0 by linarith]; ring
    rw [hcalc] at hreal
    have hfrac : K₁ / (K₁ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  -- Smooth Gaussian convolution `g(z) := ∫ w, indicator V v w * gaussPDF2D t₀ (w - z) dw`
  let g : ℂ → ℝ := fun z => ∫ f : Ω, Set.indicator V v (z + X f (t₀ : ℝ)) ∂μ
  -- First show `|v z - g z| ≤ μ.real Smallᶜ < ε / 4` for all `z ∈ Metric.ball z₀ (r / 2)`!
  have happrox : ∀ z ∈ Metric.ball z₀ (r / 2), |v z - g z| < ε / 4 := by
    intro z hz
    have hz_ball : Metric.ball z (r / 2) ⊆ V := by
      intro w hw
      apply hball
      have h1 : dist w z < r / 2 := Metric.mem_ball.mp hw
      have h2 : dist z z₀ < r / 2 := Metric.mem_ball.mp hz
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle w z z₀) (by linarith))
    have hzV : z ∈ V := hz_ball (Metric.mem_ball_self (by positivity))
    -- Use `strongMarkov_single` at deterministic `t₀` on `Small`!
    let H : Set (Ω × Ω) := {p : Ω × Ω | z + X p.1 (t₀ : ℝ) ∈ V ∧ p.2 ∈ Ev (z + X p.1 (t₀ : ℝ))}
    have hHm : MeasurableSet H :=
      hEv_meas.preimage ((measurable_const.add ((measurable_X_eval (t₀ : ℝ)).comp measurable_fst)).prodMk measurable_snd)
    have hEv_Small : Small ∩ Ev z = Small ∩ {f : Ω | (stopMap2 t₀ f, shiftMap2 t₀ f) ∈ H} := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, H]
      refine and_congr_right fun hfS => ?_
      rw [X_stopMap2_of_le t₀ f le_rfl]
      have hstay : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), z + X f s ∈ Metric.ball z (r / 2) := fun s hs => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (hfS s hs).trans_lt (by linarith)
      have hmemV : z + X f (t₀ : ℝ) ∈ V := hz_ball (hstay (t₀ : ℝ) ⟨ht₀_coe.symm ▸ ht₀_pos.le, le_rfl⟩)
      rw [and_iff_right hmemV]
      exact hloc z hzV (r / 2) (by positivity) hz_ball t₀ f hstay
    have hsm := strongMarkov_single hB t₀ hSmall_m hSmall_stop hHm
    rw [← hEv_Small] at hsm
    have hsm_real : μ.real (Small ∩ Ev z) = ∫ f in Small, Set.indicator V v (z + X f (t₀ : ℝ)) ∂μ := by
      have hsec_eq : ∀ f ∈ Small, μ {g' : Ω | (stopMap2 t₀ f, g') ∈ H} =
          ENNReal.ofReal (Set.indicator V v (z + X f (t₀ : ℝ))) := fun f hfS => by
        have hstay : z + X f (t₀ : ℝ) ∈ Metric.ball z (r / 2) := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact (hfS (t₀ : ℝ) ⟨ht₀_coe.symm ▸ ht₀_pos.le, le_rfl⟩).trans_lt (by linarith)
        have hmemV : z + X f (t₀ : ℝ) ∈ V := hz_ball hstay
        rw [Set.indicator_of_mem hmemV]
        have hset : {g' : Ω | (stopMap2 t₀ f, g') ∈ H} = Ev (z + X f (t₀ : ℝ)) := by
          ext g'; simp [H, X_stopMap2_of_le t₀ f le_rfl, hmemV]
        rw [hset]
        change μ (Ev (z + X f (t₀ : ℝ))) = ENNReal.ofReal (μ.real (Ev (z + X f (t₀ : ℝ))))
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      have hlin : μ (Small ∩ Ev z) = ∫⁻ f in Small, ENNReal.ofReal (Set.indicator V v (z + X f (t₀ : ℝ))) ∂μ := by
        rw [hsm]; exact setLIntegral_congr_fun hSmall_m hsec_eq
      have hint_z : Integrable (fun f : Ω => Set.indicator V v (z + X f (t₀ : ℝ))) μ := by
        refine Integrable.of_bound
          (hv_meas.comp (measurable_const.add (measurable_X_eval (t₀ : ℝ)))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun f => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hv_bd _).1]; exact (hv_bd _).2
      rw [Measure.real, hlin, integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun f => (hv_bd _).1) hint_z.integrableOn.aestronglyMeasurable]
    -- Compare `v z = μ.real (Ev z)` to `μ.real (Small ∩ Ev z)`, and `g z` to `∫_Small ...`
    have hdiff1 : |v z - μ.real (Small ∩ Ev z)| ≤ μ.real Smallᶜ := by
      have hEv_m : MeasurableSet (Ev z) := by
        have h := hEv_meas.preimage (measurable_const.prodMk measurable_id : Measurable (fun f : Ω => (z, f)))
        have heq : (fun f : Ω => (z, f)) ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1} = Ev z := by
          ext f; simp [hzV]
        rwa [heq] at h
      have hle1 : μ.real (Small ∩ Ev z) ≤ v z := measureReal_mono Set.inter_subset_right
      have hle2 : v z ≤ μ.real (Small ∩ Ev z) + μ.real Smallᶜ := by
        have hcov : Ev z ⊆ (Small ∩ Ev z) ∪ Smallᶜ := fun f hf => by
          by_cases hs : f ∈ Small
          · exact Or.inl ⟨hs, hf⟩
          · exact Or.inr hs
        exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
      rw [abs_le]; constructor <;> linarith
    have hdiff2 : |g z - μ.real (Small ∩ Ev z)| ≤ μ.real Smallᶜ := by
      rw [hsm_real]
      have hint_z : Integrable (fun f : Ω => Set.indicator V v (z + X f (t₀ : ℝ))) μ := by
        refine Integrable.of_bound
          (hv_meas.comp (measurable_const.add (measurable_X_eval (t₀ : ℝ)))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun f => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hv_bd _).1]; exact (hv_bd _).2
      have hsplit : g z = (∫ f in Small, Set.indicator V v (z + X f (t₀ : ℝ)) ∂μ) +
          (∫ f in Smallᶜ, Set.indicator V v (z + X f (t₀ : ℝ)) ∂μ) :=
        (integral_add_compl hSmall_m hint_z).symm
      rw [hsplit, add_sub_cancel_left]
      have hnn : 0 ≤ ∫ f in Smallᶜ, Set.indicator V v (z + X f (t₀ : ℝ)) ∂μ :=
        setIntegral_nonneg hSmall_m.compl fun f _ => (hv_bd _).1
      have hle : ∫ f in Smallᶜ, Set.indicator V v (z + X f (t₀ : ℝ)) ∂μ ≤ μ.real Smallᶜ := by
        calc _ ≤ ∫ _ in Smallᶜ, (1 : ℝ) ∂μ :=
              setIntegral_mono_on hint_z.integrableOn (integrableOn_const) hSmall_m.compl fun f _ => (hv_bd _).2
          _ = μ.real Smallᶜ := by simp
      rw [abs_of_nonneg hnn]; exact hle
    have htri : |v z - g z| ≤ |v z - μ.real (Small ∩ Ev z)| + |g z - μ.real (Small ∩ Ev z)| := by
      have : v z - g z = (v z - μ.real (Small ∩ Ev z)) - (g z - μ.real (Small ∩ Ev z)) := by ring
      rw [this]; exact abs_sub _ _
    -- Actually wait: `v z - g z = μ.real (Smallᶜ ∩ Ev z) - ∫_{Smallᶜ} ...`, both in `[0, μ.real Smallᶜ]`,
    -- so `|v z - g z| ≤ μ.real Smallᶜ < ε / 4`!
    have hnn1 : 0 ≤ v z - μ.real (Small ∩ Ev z) := sub_nonneg.mpr (measureReal_mono Set.inter_subset_right)
    have hnn2 : 0 ≤ g z - μ.real (Small ∩ Ev z) := by
      rw [hsm_real]
      have hint_z : Integrable (fun f : Ω => Set.indicator V v (z + X f (t₀ : ℝ))) μ := by
        refine Integrable.of_bound
          (hv_meas.comp (measurable_const.add (measurable_X_eval (t₀ : ℝ)))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun f => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hv_bd _).1]; exact (hv_bd _).2
      dsimp only [g]
      rw [← integral_add_compl hSmall_m hint_z, add_sub_cancel_left]
      exact setIntegral_nonneg hSmall_m.compl fun f _ => (hv_bd _).1
    rw [abs_of_nonneg hnn1] at hdiff1
    rw [abs_of_nonneg hnn2] at hdiff2
    rw [abs_lt]
    constructor <;> linarith
  -- Next show `g` is continuous at `z₀` (because `X f t₀ ~ gauss2D t₀` has continuous density!)
  have hg_cont : ContinuousAt g z₀ := by
    have hlaw_X : μ.map (fun f : Ω => X f (t₀ : ℝ)) = gauss2D t₀ := by
      have hcomp : (fun f : Ω => X f (t₀ : ℝ)) =
          Complex.measurableEquivRealProd.symm ∘ Prod.map (fun x : F => x t₀) (fun x : F => x t₀) := by
        funext f
        apply Complex.ext
        · simp [X, Complex.measurableEquivRealProd_symm_apply]
        · simp [X, Complex.measurableEquivRealProd_symm_apply]
      rw [hcomp, ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable
          ((ContinuousMap.measurable_eval t₀).prodMap (ContinuousMap.measurable_eval t₀)),
        ← Measure.map_prod_map P P (ContinuousMap.measurable_eval t₀) (ContinuousMap.measurable_eval t₀),
        (hB.hasLaw_eval t₀).map_eq]
      rfl
    have hgauss_dens : gauss2D t₀ =
        (volume : Measure ℂ).withDensity (fun w : ℂ =>
          gaussianPDF 0 t₀ w.re * gaussianPDF 0 t₀ w.im) := by
      unfold gauss2D
      rw [gaussianReal_of_var_ne_zero 0 ht₀_ne,
        prod_withDensity (measurable_gaussianPDF 0 t₀) (measurable_gaussianPDF 0 t₀),
        ← Measure.volume_eq_prod]
      ext s hs
      rw [Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hs,
        withDensity_apply _ (hs.preimage Complex.measurableEquivRealProd.symm.measurable),
        withDensity_apply _ hs]
      have hmp := Complex.volume_preserving_equiv_real_prod.symm
      rw [← lintegral_indicator (hs.preimage Complex.measurableEquivRealProd.symm.measurable),
        ← lintegral_indicator hs]
      have hm_d : Measurable (fun w : ℂ => gaussianPDF 0 t₀ w.re * gaussianPDF 0 t₀ w.im) :=
        ((measurable_gaussianPDF 0 t₀).comp Complex.continuous_re.measurable).mul
          ((measurable_gaussianPDF 0 t₀).comp Complex.continuous_im.measurable)
      have heq : Set.indicator (Complex.measurableEquivRealProd.symm ⁻¹' s)
          (fun p : ℝ × ℝ => gaussianPDF 0 t₀ p.1 * gaussianPDF 0 t₀ p.2) =
          (Set.indicator s (fun w : ℂ => gaussianPDF 0 t₀ w.re * gaussianPDF 0 t₀ w.im)) ∘
            Complex.measurableEquivRealProd.symm := by
        funext ⟨x, y⟩
        by_cases h : Complex.measurableEquivRealProd.symm (x, y) ∈ s
        · rw [Set.indicator_of_mem (show (x, y) ∈ Complex.measurableEquivRealProd.symm ⁻¹' s from h),
            Function.comp_apply, Set.indicator_of_mem h]
          simp [Complex.measurableEquivRealProd_symm_apply]
        · rw [Set.indicator_of_notMem (show (x, y) ∉ Complex.measurableEquivRealProd.symm ⁻¹' s from h),
            Function.comp_apply, Set.indicator_of_notMem h]
      rw [heq]
      exact hmp.lintegral_comp (hm_d.indicator hs)
    let K : ℂ → ℝ := fun w => gaussianPDFReal 0 t₀ w.re * gaussianPDFReal 0 t₀ w.im
    have hg_eq : ∀ z : ℂ, g z = ∫ w : ℂ, Set.indicator V v w * K (w - z) ∂volume := by
      intro z
      dsimp only [g]
      have h1 : (∫ f : Ω, Set.indicator V v (z + X f (t₀ : ℝ)) ∂μ) =
          ∫ u : ℂ, Set.indicator V v (z + u) ∂(gauss2D t₀) := by
        symm
        rw [← hlaw_X]
        exact integral_map (measurable_X_eval (t₀ : ℝ)).aemeasurable
          (hv_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      rw [h1, hgauss_dens, integral_withDensity_eq_integral_toReal_smul]
      · have h2 : (∫ u : ℂ, (gaussianPDF 0 t₀ u.re * gaussianPDF 0 t₀ u.im).toReal •
            Set.indicator V v (z + u) ∂volume) =
            ∫ u : ℂ, Set.indicator V v (z + u) * K u ∂volume := by
          congr 1; ext u
          rw [smul_eq_mul, mul_comm]
          congr 1
          simp only [K, gaussianPDF, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
        rw [h2]
        have hsh := MeasureTheory.integral_add_left_eq_self
          (fun w : ℂ => Set.indicator V v w * K (w - z)) (μ := (volume : Measure ℂ)) z
        simpa [add_sub_cancel_left] using hsh
      · exact ((measurable_gaussianPDF 0 t₀).comp Complex.continuous_re.measurable).mul
          ((measurable_gaussianPDF 0 t₀).comp Complex.continuous_im.measurable)
      · exact Filter.Eventually.of_forall fun u =>
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    -- Dominated convergence for `g z` as `z → z₀`
    have hK_cont : Continuous K := by
      unfold K gaussianPDFReal; fun_prop
    have hg_tend : Tendsto g (𝓝 z₀) (𝓝 (g z₀)) := by
      rw [show g = fun z => ∫ w : ℂ, Set.indicator V v w * K (w - z) ∂volume from funext hg_eq]
      let bound' : ℂ → ℝ := fun w =>
        ((Real.sqrt (2 * Real.pi * (t₀ : ℝ)))⁻¹) ^ 2 *
          Real.exp ((‖z₀‖ + 1) ^ 2 / (2 * (t₀ : ℝ))) *
          (Real.exp (-w.re ^ 2 / (4 * (t₀ : ℝ))) * Real.exp (-w.im ^ 2 / (4 * (t₀ : ℝ))))
      have hbound'_int : Integrable bound' (volume : Measure ℂ) := by
        have h1d : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / (4 * (t₀ : ℝ)))) (volume : Measure ℝ) := by
          have h := integrable_exp_neg_mul_sq (show 0 < (4 * (t₀ : ℝ))⁻¹ by positivity)
          simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc, neg_mul] using h
        have h2d : Integrable (fun p : ℝ × ℝ =>
            Real.exp (-p.1 ^ 2 / (4 * (t₀ : ℝ))) * Real.exp (-p.2 ^ 2 / (4 * (t₀ : ℝ))))
            (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.volume_eq_prod]; exact h1d.mul_prod h1d
        have hcomp1 := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
            Complex.measurableEquivRealProd.measurableEmbedding).mpr h2d
        have hcomp : Integrable (fun w : ℂ =>
            Real.exp (-w.re ^ 2 / (4 * (t₀ : ℝ))) * Real.exp (-w.im ^ 2 / (4 * (t₀ : ℝ))))
            (volume : Measure ℂ) :=
          hcomp1.congr (Filter.Eventually.of_forall fun w => by
            simp [Function.comp_apply, Complex.measurableEquivRealProd_apply])
        exact hcomp.const_mul _
      refine tendsto_integral_filter_of_dominated_convergence
        (F := fun z w => Set.indicator V v w * K (w - z))
        (f := fun w => Set.indicator V v w * K (w - z₀))
        (l := 𝓝 z₀) bound' ?_ ?_ hbound'_int ?_
      · exact Filter.Eventually.of_forall fun z =>
          (hv_meas.mul (hK_cont.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
        refine Filter.Eventually.of_forall fun w => ?_
        have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have h1 : ‖z - z₀‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + 1 := by linarith
        have hsq : w.re ^ 2 / 2 + w.im ^ 2 / 2 - (‖z₀‖ + 1) ^ 2 ≤
            (w - z).re ^ 2 + (w - z).im ^ 2 := by
          have h1 : w.re ^ 2 / 2 - z.re ^ 2 ≤ (w.re - z.re) ^ 2 := by nlinarith [sq_nonneg (w.re - 2 * z.re)]
          have h2 : w.im ^ 2 / 2 - z.im ^ 2 ≤ (w.im - z.im) ^ 2 := by nlinarith [sq_nonneg (w.im - 2 * z.im)]
          have h3 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have h4 : ‖z‖ ^ 2 ≤ (‖z₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzn 2
          simp only [Complex.sub_re, Complex.sub_im]; linarith
        have hK_nn : 0 ≤ K (w - z) := mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv_bd w).1, abs_of_nonneg hK_nn]
        calc Set.indicator V v w * K (w - z)
            ≤ 1 * K (w - z) := mul_le_mul_of_nonneg_right (hv_bd w).2 hK_nn
          _ = ((Real.sqrt (2 * Real.pi * (t₀ : ℝ)))⁻¹) ^ 2 *
                Real.exp (-((w - z).re ^ 2 + (w - z).im ^ 2) / (2 * (t₀ : ℝ))) := by
              rw [one_mul]; dsimp only [K]; simp only [gaussianPDFReal_def, sub_zero]
              rw [show (√(2 * π * ↑t₀))⁻¹ * rexp (-(w - z).re ^ 2 / (2 * ↑t₀)) *
                  ((√(2 * π * ↑t₀))⁻¹ * rexp (-(w - z).im ^ 2 / (2 * ↑t₀))) =
                  ((√(2 * π * ↑t₀))⁻¹) ^ 2 *
                  (rexp (-(w - z).re ^ 2 / (2 * ↑t₀)) * rexp (-(w - z).im ^ 2 / (2 * ↑t₀))) by ring,
                ← Real.exp_add]
              congr 2; ring
          _ ≤ ((Real.sqrt (2 * Real.pi * (t₀ : ℝ)))⁻¹) ^ 2 *
                Real.exp (-(w.re ^ 2 / 2 + w.im ^ 2 / 2 - (‖z₀‖ + 1) ^ 2) / (2 * (t₀ : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
          _ = bound' w := by
              dsimp only [bound']
              rw [mul_assoc ((Real.sqrt (2 * Real.pi * (t₀ : ℝ)))⁻¹ ^ 2), ← Real.exp_add, ← Real.exp_add]
              congr 2; ring
      · exact Filter.Eventually.of_forall fun w =>
          ((hK_cont.continuousAt.comp (continuousAt_const.sub continuousAt_id)).const_mul _).tendsto
    exact hg_tend
  -- Combine `|v z - g z| < ε / 4` and continuity of `g` at `z₀`
  obtain ⟨δ, hδ, hδ_g⟩ := Metric.continuousAt_iff.mp hg_cont (ε / 2) (by positivity)
  refine ⟨min (r / 2) δ, lt_min (by positivity) hδ, fun z hz => ?_⟩
  have hz_r : z ∈ Metric.ball z₀ (r / 2) := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_δ : dist z z₀ < δ := lt_of_lt_of_le hz (min_le_right _ _)
  have h1 := happrox z hz_r
  have h2 := happrox z₀ (Metric.mem_ball_self (by positivity))
  have h3 : |g z - g z₀| < ε / 2 := by simpa [Real.dist_eq] using hδ_g hz_δ
  rw [Real.dist_eq]
  have htri : |v z - v z₀| ≤ |v z - g z| + |g z - g z₀| + |v z₀ - g z₀| := by
    calc |v z - v z₀| = |(v z - g z) + (g z - g z₀) - (v z₀ - g z₀)| := by ring_nf
      _ ≤ |(v z - g z) + (g z - g z₀)| + |v z₀ - g z₀| := abs_sub _ _
      _ ≤ |v z - g z| + |g z - g z₀| + |v z₀ - g z₀| := add_le_add (abs_add_le _ _) le_rfl
  linarith


/-- Circular Mean Value Property for any local exit probability via dyadic exit times and rotation. -/
lemma exitProb_circular_mvp_of_local {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (Ev : ℂ → Set Ω)
    (hEv_meas : MeasurableSet {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1})
    (hloc : ∀ z ∈ V, ∀ r > 0, Metric.ball z r ⊆ V → ∀ t₀ : ℝ≥0, ∀ f : Ω,
      (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), z + X f s ∈ Metric.ball z r) →
      (f ∈ Ev z ↔ shiftMap2 t₀ f ∈ Ev (z + X f t₀)))
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (hball : Metric.ball z₀ R ⊆ V)
    {z : ℂ} (hz : z ∈ Metric.ball z₀ R) {r : ℝ} (hr : 0 < r) (hrR : r < R - dist z z₀) :
    (P.prod P).real (Ev z) = (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (P.prod P).real (Ev (z + (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * Complex.I)) := by
  let μ := P.prod P
  have hpre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  set v : ℂ → ℝ := fun w => μ.real (Ev w)
  set vInd : ℂ → ℝ := Set.indicator V v
  have hv_cont : ContinuousOn v V := exitProb_continuousOn_of_local hpre hV Ev hEv_meas hloc
  have hv_meas : Measurable vInd := by
    have hm1 : Measurable (fun w : ℂ => μ (Prod.mk w ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1})) :=
      measurable_measure_prodMk_left hEv_meas
    have heq : vInd = fun w : ℂ =>
        (μ (Prod.mk w ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1})).toReal := by
      ext w
      by_cases hw : w ∈ V
      · simp only [vInd, Set.indicator_of_mem hw]
        have : Prod.mk w ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1} = Ev w := by ext f; simp [hw]
        rw [this]; rfl
      · simp only [vInd, Set.indicator_of_notMem hw]
        have : Prod.mk w ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1} = ∅ := by ext f; simp [hw]
        rw [this, measure_empty, ENNReal.toReal_zero]
    rw [heq]; exact hm1.ennreal_toReal
  have hv_bd : ∀ w : ℂ, 0 ≤ vInd w ∧ vInd w ≤ 1 := fun w => by
    by_cases hw : w ∈ V
    · simp only [vInd, Set.indicator_of_mem hw]; exact ⟨measureReal_nonneg, probReal_le_one⟩
    · simp only [vInd, Set.indicator_of_notMem hw]; norm_num
  set ρ : ℝ := (r + (R - dist z z₀)) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρ_sub : Metric.ball z ρ ⊆ V := fun w hw => hball (Metric.mem_ball.mpr (by
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ < ρ + dist z z₀ := add_lt_add_of_lt_of_le (Metric.mem_ball.mp hw) le_rfl
      _ < R := by dsimp [ρ]; linarith))
  have hzV : z ∈ V := hball hz
  have hEvz_m : MeasurableSet (Ev z) := by
    have h := hEv_meas.preimage (measurable_const.prodMk measurable_id : Measurable (fun f : Ω => (z, f)))
    have heq : (fun f : Ω => (z, f)) ⁻¹' {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1} = Ev z := by
      ext f; simp [hzV]
    rwa [heq] at h
  -- First exit time `τ f = sInf {t ≥ 0 | r ≤ ‖X f t‖}`
  let τ : Ω → ℝ := fun f => sInf {t : ℝ | 0 ≤ t ∧ r ≤ ‖X f t‖}
  have hae_hit : ∀ᵐ f ∂μ, X f 0 = 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ ‖(0 : ℂ) + X f t‖ = r := by
    filter_upwards [ae_X_zero hpre, ae_hits_sphere hB 0 (by simpa using hr)] with f h1 h2
    exact ⟨h1, h2⟩
  have hae_τ : ∀ᵐ f ∂μ, 0 < τ f ∧ ‖X f (τ f)‖ = r ∧ ∀ s ∈ Set.Ico 0 (τ f), ‖X f s‖ < r := by
    filter_upwards [hae_hit] with f ⟨hX0, t₁, ht₁0, ht₁r⟩
    simp only [zero_add] at ht₁r
    set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ r ≤ ‖X f t‖}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁0, ht₁r.ge⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter (isClosed_Ici.preimage (continuous_norm.comp (continuous_X f)))
    have hτ_mem : τ f ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ_pos : 0 < τ f := lt_of_le_of_ne hτ_mem.1 fun h0 => by
      have h1 := hτ_mem.2; rw [← h0, hX0, norm_zero] at h1; linarith
    have hlt_before : ∀ s ∈ Set.Ico 0 (τ f), ‖X f s‖ < r := fun s ⟨hs0, hst⟩ => by
      by_contra hge; push Not at hge
      exact not_le_of_gt hst (csInf_le hS_bdd ⟨hs0, hge⟩)
    have hτ_eq : ‖X f (τ f)‖ = r := by
      apply le_antisymm _ hτ_mem.2
      by_contra hgt; push Not at hgt
      have hopen : IsOpen ((fun s => ‖X f s‖) ⁻¹' Set.Ioi r) :=
        isOpen_Ioi.preimage (continuous_norm.comp (continuous_X f))
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen (τ f) hgt
      set s' := max 0 (τ f - δ / 2)
      have hs'1 : s' < τ f := max_lt hτ_pos (by linarith)
      have hs'2 : s' ∈ Metric.ball (τ f) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : τ f - δ / 2 ≤ s' := le_max_right _ _
        exact ⟨by linarith, by linarith⟩
      exact not_lt_of_ge (hlt_before s' ⟨le_max_left _ _, hs'1⟩).le (hb hs'2)
    exact ⟨hτ_pos, hτ_eq, hlt_before⟩
  -- Dyadic stopping partition `A n k` at mesh `2^{-n}`
  let step : ℕ → ℕ → ℝ≥0 := fun n k => (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)
  let A : ℕ → ℕ → Set Ω := fun n k =>
    {f : Ω | (∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ n), ‖X f s‖ < r) ∧
      (∃ s ∈ Set.Icc (0 : ℝ) (step n k : ℝ), r ≤ ‖X f s‖) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) (step n k : ℝ), ‖X f s‖ ≤ (r + ρ) / 2)}
  have hstep_coe : ∀ n k, (step n k : ℝ) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := fun n k => by
    simp [step]
  have hstep_pos : ∀ n k, (0 : ℝ) < (step n k : ℝ) := fun n k => by rw [hstep_coe]; positivity
  have hAm : ∀ n k, MeasurableSet (A n k) := fun n k => by
    have h1 : MeasurableSet {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ n), ‖X f s‖ < r} := by
      by_cases hk : k = 0
      · subst hk
        simp only [Nat.cast_zero]
        have heq : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((0 : ℝ) / (2 : ℝ) ^ n), ‖X f s‖ < r} =
            {f : Ω | ‖X f 0‖ < r} := by ext f; simp
        rw [heq]; exact measurableSet_lt (measurable_X_eval 0).norm measurable_const
      · have heq : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ n), ‖X f s‖ < r} =
            ({f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ n), r ≤ ‖X f s‖})ᶜ := by
          ext f; simp [not_exists, not_le]
        rw [heq]; exact (measurableSet_exists_Icc_norm_ge (by positivity)).compl
    exact h1.inter ((measurableSet_exists_Icc_norm_ge (hstep_pos n k)).inter
      (measurableSet_forall_Icc_norm_le (hstep_pos n k)))
  have hAstop : ∀ n k, stopMap2 (step n k) ⁻¹' A n k = A n k := fun n k => by
    ext f
    have hle_k : (k : ℝ) / (2 : ℝ) ^ n ≤ (step n k : ℝ) := by
      rw [hstep_coe]; gcongr; exact_mod_cast Nat.le_succ k
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
    refine and_congr ?_ (and_congr ?_ ?_)
    · exact forall_congr' fun s => imp_congr_right fun hs => by
        rw [X_stopMap2_of_le (step n k) f (hs.2.trans hle_k)]
    · exact exists_congr fun s => and_congr_right fun hs => by
        rw [X_stopMap2_of_le (step n k) f hs.2]
    · exact forall_congr' fun s => imp_congr_right fun hs => by
        rw [X_stopMap2_of_le (step n k) f hs.2]
  have hAdisj : ∀ n, Pairwise fun i j => Disjoint (A n i) (A n j) := fun n i j hij => by
    dsimp only
    rw [Set.disjoint_left]
    intro f hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rcases hi.2.1 with ⟨s, hs, hsr⟩
      have hs_le : s ≤ (j : ℝ) / (2 : ℝ) ^ n := hs.2.trans (by
        rw [hstep_coe]; gcongr; exact_mod_cast hlt)
      exact not_le_of_gt (hj.1 s ⟨hs.1, hs_le⟩) hsr
    · rcases hj.2.1 with ⟨s, hs, hsr⟩
      have hs_le : s ≤ (i : ℝ) / (2 : ℝ) ^ n := hs.2.trans (by
        rw [hstep_coe]; gcongr; exact_mod_cast hgt)
      exact not_le_of_gt (hi.1 s ⟨hs.1, hs_le⟩) hsr
  let fn_enn : ℕ → Ω → ℝ≥0∞ := fun n f =>
    ∑' k : ℕ, Set.indicator (A n k) (fun g => ENNReal.ofReal (vInd (z + X g (step n k : ℝ)))) f
  let gn : ℕ → Ω → ℝ := fun n f => (fn_enn n f).toReal
  have hfn_at : ∀ n k f, f ∈ A n k → fn_enn n f = ENNReal.ofReal (vInd (z + X f (step n k : ℝ))) := by
    intro n k f hfk
    dsimp only [fn_enn]
    rw [tsum_eq_single k]
    · exact Set.indicator_of_mem hfk _
    · intro j hj
      exact Set.indicator_of_notMem (Set.disjoint_right.mp (hAdisj n hj) hfk) _
  have hfn_le1 : ∀ n f, fn_enn n f ≤ 1 := fun n f => by
    by_cases hex : ∃ k, f ∈ A n k
    · rcases hex with ⟨k, hfk⟩
      rw [hfn_at n k f hfk]
      exact ENNReal.ofReal_le_one.mpr (hv_bd _).2
    · push Not at hex
      have : fn_enn n f = 0 := by
        dsimp only [fn_enn]
        simp [Set.indicator_of_notMem (hex _)]
      rw [this]; exact zero_le_one
  have hgn_at : ∀ n k f, f ∈ A n k → gn n f = vInd (z + X f (step n k : ℝ)) := fun n k f hfk => by
    dsimp only [gn]; rw [hfn_at n k f hfk, ENNReal.toReal_ofReal (hv_bd _).1]
  have hgn_bd : ∀ n f, 0 ≤ gn n f ∧ gn n f ≤ 1 := fun n f =>
    ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_le_toReal (lt_of_le_of_lt (hfn_le1 n f) ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr (hfn_le1 n f) |>.trans_eq ENNReal.toReal_one⟩
  have hfn_meas : ∀ n, Measurable (fn_enn n) := fun n => by
    have heq_sup : fn_enn n = fun f =>
        ⨆ N : ℕ, ∑ k ∈ Finset.range N,
          Set.indicator (A n k) (fun g => ENNReal.ofReal (vInd (z + X g (step n k : ℝ)))) f := by
      funext f; exact ENNReal.tsum_eq_iSup_nat
    rw [heq_sup]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun k _ =>
      (ENNReal.measurable_ofReal.comp (hv_meas.comp (measurable_const.add (measurable_X_eval _)))).indicator (hAm n k)
  have hgn_meas : ∀ n, Measurable (gn n) := fun n => (hfn_meas n).ennreal_toReal
  -- Exact Strong Markov identity at each dyadic mesh `n`
  have hsm_n : ∀ n : ℕ, μ.real (Ev z ∩ ⋃ k : ℕ, A n k) = ∫ f : Ω, gn n f ∂μ := by
    intro n
    let H : ℕ → Set (Ω × Ω) := fun k =>
      {p : Ω × Ω | z + X p.1 (step n k : ℝ) ∈ V ∧ p.2 ∈ Ev (z + X p.1 (step n k : ℝ))}
    have hHm : ∀ k, MeasurableSet (H k) := fun k =>
      hEv_meas.preimage ((measurable_const.add ((measurable_X_eval (step n k : ℝ)).comp measurable_fst)).prodMk measurable_snd)
    have hEv_eq : Ev z ∩ ⋃ k : ℕ, A n k =
        ⋃ k : ℕ, A n k ∩ {f : Ω | (stopMap2 (step n k) f, shiftMap2 (step n k) f) ∈ H k} := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, H]
      constructor
      · rintro ⟨hfEv, k, hfAk⟩
        refine ⟨k, hfAk, ?_⟩
        rw [X_stopMap2_of_le (step n k) f le_rfl]
        have hstay : ∀ s ∈ Set.Icc (0 : ℝ) (step n k : ℝ), z + X f s ∈ Metric.ball z ρ := fun s hs => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact (hfAk.2.2 s hs).trans_lt (by linarith)
        exact ⟨hρ_sub (hstay _ ⟨(hstep_pos n k).le, le_rfl⟩),
          (hloc z hzV ρ (hr.trans hrρ) hρ_sub (step n k) f hstay).mp hfEv⟩
      · rintro ⟨k, hfAk, hmemV, hsh⟩
        rw [X_stopMap2_of_le (step n k) f le_rfl] at hmemV hsh
        have hstay : ∀ s ∈ Set.Icc (0 : ℝ) (step n k : ℝ), z + X f s ∈ Metric.ball z ρ := fun s hs => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact (hfAk.2.2 s hs).trans_lt (by linarith)
        exact ⟨(hloc z hzV ρ (hr.trans hrρ) hρ_sub (step n k) f hstay).mpr hsh, k, hfAk⟩
    have hsm := strongMarkov_nat_stop hpre (step n) (A n) (hAm n) (hAstop n) (hAdisj n) H hHm
    rw [← hEv_eq] at hsm
    have hterm : ∀ k : ℕ,
        (∫⁻ f in A n k, (P.prod P) {g : Ω | (stopMap2 (step n k) f, g) ∈ H k} ∂(P.prod P)) =
        ∫⁻ f : Ω, Set.indicator (A n k) (fun g => ENNReal.ofReal (vInd (z + X g (step n k : ℝ)))) f ∂(P.prod P) := fun k => by
      have hsec : ∀ f ∈ A n k, (P.prod P) {g : Ω | (stopMap2 (step n k) f, g) ∈ H k} =
          ENNReal.ofReal (vInd (z + X f (step n k : ℝ))) := fun f hfAk => by
        have hmemV : z + X f (step n k : ℝ) ∈ V := hρ_sub (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact (hfAk.2.2 _ ⟨(hstep_pos n k).le, le_rfl⟩).trans_lt (by linarith))
        have hset : {g : Ω | (stopMap2 (step n k) f, g) ∈ H k} = Ev (z + X f (step n k : ℝ)) := by
          ext g; simp [H, X_stopMap2_of_le (step n k) f le_rfl, hmemV]
        rw [hset, show vInd (z + X f (step n k : ℝ)) = v (z + X f (step n k : ℝ)) from
          Set.indicator_of_mem hmemV _, show v (z + X f (step n k : ℝ)) = (P.prod P).real (Ev (z + X f (step n k : ℝ))) from rfl,
          Measure.real, ENNReal.ofReal_toReal (measure_ne_top (P.prod P) _)]
      rw [setLIntegral_congr_fun (hAm n k) hsec, lintegral_indicator (hAm n k)]
    simp_rw [hterm] at hsm
    have hts := lintegral_tsum (μ := P.prod P)
      (f := fun k f => Set.indicator (A n k) (fun g => ENNReal.ofReal (vInd (z + X g (step n k : ℝ)))) f)
      (fun k => ((ENNReal.measurable_ofReal.comp (hv_meas.comp (measurable_const.add (measurable_X_eval _)))).indicator (hAm n k)).aemeasurable)
    rw [← hts] at hsm
    have hofReal : ∀ f : Ω, fn_enn n f = ENNReal.ofReal (gn n f) := fun f =>
      (ENNReal.ofReal_toReal (lt_of_le_of_lt (hfn_le1 n f) ENNReal.one_lt_top).ne).symm
    have hlin : μ (Ev z ∩ ⋃ k : ℕ, A n k) = ∫⁻ f : Ω, ENNReal.ofReal (gn n f) ∂μ := by
      rw [hsm]; congr 1; ext f; exact hofReal f
    rw [Measure.real, hlin, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun f => (hgn_bd n f).1) (hgn_meas n).aestronglyMeasurable]
  -- Eventual membership in `A n (⌈2^n τ f⌉₊ - 1)` for a.e. `f`
  have hae_ev : ∀ᵐ f ∂μ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let k : ℕ := ⌈(2 : ℝ) ^ n * τ f⌉₊ - 1
      f ∈ A n k ∧ τ f ≤ (step n k : ℝ) ∧ (step n k : ℝ) < τ f + 1 / (2 : ℝ) ^ n := by
    filter_upwards [hae_τ] with f ⟨hτ_pos, hτ_norm, hlt_before⟩
    have hopen : IsOpen ((fun s => ‖X f s‖) ⁻¹' Set.Iio ((r + ρ) / 2)) :=
      isOpen_Iio.preimage (continuous_norm.comp (continuous_X f))
    obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hopen (τ f) (by simp only [Set.mem_preimage, Set.mem_Iio, hτ_norm]; linarith)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
    refine ⟨N₀, fun n hn => ?_⟩
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hinv_lt : 1 / (2 : ℝ) ^ n < δ := by
      have h1 : (1 : ℝ) / δ < (2 : ℝ) ^ n := by
        have hlt : (N₀ : ℝ) < (2 : ℝ) ^ n := by
          have : N₀ < 2 ^ n := lt_of_le_of_lt hn (Nat.lt_two_pow_self)
          exact_mod_cast this
        linarith
      rw [div_lt_iff₀ h2n_pos]
      rwa [div_lt_iff₀ hδ, mul_comm] at h1
    set m : ℕ := ⌈(2 : ℝ) ^ n * τ f⌉₊
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos h2n_pos hτ_pos)).ne'
    set k : ℕ := m - 1
    have hk1 : k + 1 = m := Nat.sub_add_cancel hm_pos
    have hk_lt : (k : ℝ) < (2 : ℝ) ^ n * τ f := (Nat.lt_ceil.mp (by omega : k < m))
    have hle_m : (2 : ℝ) ^ n * τ f ≤ (m : ℝ) := Nat.le_ceil _
    have hkd_lt : (k : ℝ) / (2 : ℝ) ^ n < τ f := (div_lt_iff₀ h2n_pos).mpr (by linarith)
    have hτ_le_step : τ f ≤ (step n k : ℝ) := by
      rw [hstep_coe, hk1, le_div_iff₀ h2n_pos]; linarith
    have hstep_lt : (step n k : ℝ) < τ f + 1 / (2 : ℝ) ^ n := by
      rw [hstep_coe, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, add_div]
      linarith
    refine ⟨⟨?_, ?_, ?_⟩, hτ_le_step, hstep_lt⟩
    · intro s hs; exact hlt_before s ⟨hs.1, hs.2.trans_lt hkd_lt⟩
    · exact ⟨τ f, ⟨hτ_pos.le, hτ_le_step⟩, hτ_norm.ge⟩
    · intro s hs
      by_cases hslt : s < τ f
      · exact (hlt_before s ⟨hs.1, hslt⟩).le.trans (by linarith)
      · push Not at hslt
        have hdist : dist s (τ f) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hslt)]
          linarith [hs.2]
        exact (hbδ hdist).le
  -- Measure of `Ev z ∩ ⋃ k, A n k` tends to `v z`, and `∫ gn n → ∫ vInd (z + X f (τ f))`
  have hae_gn_tend : ∀ᵐ f ∂μ, Tendsto (fun n => gn n f) atTop (𝓝 (vInd (z + X f (τ f)))) := by
    filter_upwards [hae_τ, hae_ev] with f ⟨_, hτ_norm, _⟩ ⟨N₀, hN₀⟩
    have hmem_ball : z + X f (τ f) ∈ Metric.ball z ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hτ_norm]; exact hrρ
    have hvInd_cont : ContinuousAt vInd (z + X f (τ f)) := by
      have hev : vInd =ᶠ[𝓝 (z + X f (τ f))] v := by
        filter_upwards [hV.mem_nhds (hρ_sub hmem_ball)] with w hw using Set.indicator_of_mem hw v
      exact (hv_cont.continuousAt (hV.mem_nhds (hρ_sub hmem_ball))).congr hev.symm
    let tseq : ℕ → ℝ := fun n => (step n (⌈(2 : ℝ) ^ n * τ f⌉₊ - 1) : ℝ)
    have htseq_tend : Tendsto tseq atTop (𝓝 (τ f)) := by
      have hhalf : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      have hup : Tendsto (fun n : ℕ => τ f + 1 / (2 : ℝ) ^ n) atTop (𝓝 (τ f)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := τ f)).add hhalf
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn using (hN₀ n hn).2.1
      · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn using (hN₀ n hn).2.2.le
    have hcomp_tend : Tendsto (fun n => vInd (z + X f (tseq n))) atTop (𝓝 (vInd (z + X f (τ f)))) :=
      hvInd_cont.tendsto.comp (tendsto_const_nhds.add ((continuous_X f).continuousAt.tendsto.comp htseq_tend))
    refine hcomp_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    exact (hgn_at n _ f (hN₀ n hn).1).symm
  have hXτ_am : AEMeasurable (fun f : Ω => X f (τ f)) μ := by
    classical
    let Xn : ℕ → Ω → ℂ := fun n f =>
      if h : ∃ k : ℕ, f ∈ A n k then X f (step n (Classical.choose h) : ℝ) else 0
    have hXn_meas : ∀ n, Measurable (Xn n) := fun n => by
      let Xn_fin : ℕ → Ω → ℂ := fun N f =>
        ∑ k ∈ Finset.range N, Set.indicator (A n k) (fun g => X g (step n k : ℝ)) f
      have hfin_m : ∀ N, Measurable (Xn_fin N) := fun N =>
        Finset.measurable_sum _ fun k _ => (measurable_X_eval _).indicator (hAm n k)
      refine measurable_of_tendsto_metrizable hfin_m (tendsto_pi_nhds.mpr fun f => ?_)
      by_cases hex : ∃ k : ℕ, f ∈ A n k
      · set k₀ := Classical.choose hex
        have hk₀ : f ∈ A n k₀ := Classical.choose_spec hex
        have hval : Xn n f = X f (step n k₀ : ℝ) := dif_pos hex
        rw [hval]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop k₀] with N hN
        dsimp only [Xn_fin]
        rw [Finset.sum_eq_single k₀]
        · exact (Set.indicator_of_mem hk₀ (fun g => X g (step n k₀ : ℝ))).symm
        · intro j _ hjk
          exact Set.indicator_of_notMem (Set.disjoint_right.mp (hAdisj n hjk) hk₀) _
        · intro hnot; exact absurd (Finset.mem_range.mpr hN) hnot
      · have hval : Xn n f = 0 := dif_neg hex
        rw [hval]
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N => ?_)
        dsimp only [Xn_fin]
        push Not at hex
        simp [Set.indicator_of_notMem (hex _)]
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hXn_meas n).aemeasurable) ?_
    filter_upwards [hae_ev] with f ⟨N₀, hN₀⟩
    let tseq : ℕ → ℝ := fun n => (step n (⌈(2 : ℝ) ^ n * τ f⌉₊ - 1) : ℝ)
    have htseq_tend : Tendsto tseq atTop (𝓝 (τ f)) := by
      have hhalf : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      have hup : Tendsto (fun n : ℕ => τ f + 1 / (2 : ℝ) ^ n) atTop (𝓝 (τ f)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := τ f)).add hhalf
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn using (hN₀ n hn).2.1
      · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn using (hN₀ n hn).2.2.le
    refine ((continuous_X f).continuousAt.tendsto.comp htseq_tend).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hk_mem := (hN₀ n hn).1
    have hex : ∃ k : ℕ, f ∈ A n k := ⟨_, hk_mem⟩
    have huniq : Classical.choose hex = ⌈(2 : ℝ) ^ n * τ f⌉₊ - 1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hAdisj n hne) (Classical.choose_spec hex) hk_mem
    dsimp only [Xn, tseq, Function.comp_apply]
    simp only [hex, ↓reduceDIte, huniq]
  have hRHS_tend : Tendsto (fun n => ∫ f : Ω, gn n f ∂μ) atTop
      (𝓝 (∫ f : Ω, vInd (z + X f (τ f)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hgn_meas n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Filter.Eventually.of_forall fun f => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgn_bd n f).1]; exact (hgn_bd n f).2)
      hae_gn_tend
  have hLHS_tend : Tendsto (fun n => μ.real (Ev z ∩ ⋃ k : ℕ, A n k)) atTop (𝓝 (v z)) := by
    have hrew : ∀ n, μ.real (Ev z ∩ ⋃ k : ℕ, A n k) =
        ∫ f : Ω, Set.indicator (Ev z ∩ ⋃ k : ℕ, A n k) (fun _ => (1 : ℝ)) f ∂μ := fun n => by
      rw [integral_indicator (hEvz_m.inter (MeasurableSet.iUnion (hAm n))), setIntegral_const, smul_eq_mul, mul_one]
    have hrew0 : v z = ∫ f : Ω, Set.indicator (Ev z) (fun _ => (1 : ℝ)) f ∂μ := by
      rw [integral_indicator hEvz_m, setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [hrew]; rw [hrew0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (measurable_const.indicator (hEvz_m.inter (MeasurableSet.iUnion (hAm n)))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => Filter.Eventually.of_forall fun f => by
        by_cases h : f ∈ Ev z ∩ ⋃ k : ℕ, A n k <;> simp [h])
      ?_
    filter_upwards [hae_ev] with f ⟨N₀, hN₀⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hmem : f ∈ ⋃ k : ℕ, A n k := Set.mem_iUnion.mpr ⟨_, (hN₀ n hn).1⟩
    by_cases hf : f ∈ Ev z <;> simp [hf, hmem]
  have hv_int_eq : v z = ∫ f : Ω, vInd (z + X f (τ f)) ∂μ := by
    simp_rw [hsm_n] at hLHS_tend
    exact tendsto_nhds_unique hLHS_tend hRHS_tend
  -- Rotational invariance: for every `θ`, `v z = ∫ f, vInd (z + exp(iθ) * X f (τ f)) ∂μ`
  have hrot_eq : ∀ θ : ℝ, v z =
      ∫ f : Ω, vInd (z + Complex.exp ((θ : ℂ) * Complex.I) * X f (τ f)) ∂μ := by
    intro θ
    have hτ_rot : ∀ f : Ω, τ (rotMap2 θ f) = τ f := fun f => by
      dsimp only [τ]
      congr 1; ext t
      simp only [Set.mem_ofPred_eq, X_rotMap2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hmp := measurePreserving_rotMap2 hpre θ
    have hF_aesm : AEStronglyMeasurable (fun g : Ω => vInd (z + X g (τ g))) (μ.map (rotMap2 θ)) := by
      rw [hmp.map_eq]
      exact (hv_meas.comp_aemeasurable (aemeasurable_const.add hXτ_am)).aestronglyMeasurable
    have hint := integral_map (measurable_rotMap2 θ).aemeasurable hF_aesm
    rw [hmp.map_eq] at hint
    rw [hv_int_eq, hint]
    congr 1; ext f
    rw [hτ_rot f, X_rotMap2]
  -- Average over `θ ∈ (-π, π)` via Fubini and `2π`-periodicity
  let ν : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)
  have : IsFiniteMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hprod_int : Integrable
      (Function.uncurry fun (θ : ℝ) (f : Ω) => vInd (z + Complex.exp ((θ : ℂ) * Complex.I) * X f (τ f)))
      (ν.prod μ) := by
    have hcomp_am : AEMeasurable
        (fun p : ℝ × Ω => z + Complex.exp ((p.1 : ℂ) * Complex.I) * X p.2 (τ p.2)) (ν.prod μ) := by
      have hm1 : Measurable (fun p : ℝ × Ω => Complex.exp ((p.1 : ℂ) * Complex.I)) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const))).measurable.comp measurable_fst
      have hm2 : AEMeasurable (fun p : ℝ × Ω => X p.2 (τ p.2)) (ν.prod μ) :=
        hXτ_am.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact aemeasurable_const.add (hm1.aemeasurable.mul hm2)
    refine Integrable.of_bound (hv_meas.comp_aemeasurable hcomp_am).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (hv_bd _).1]; exact (hv_bd _).2
  have hswap := MeasureTheory.integral_integral_swap hprod_int
  have hLHS_avg : (∫ θ : ℝ, (∫ f : Ω, vInd (z + Complex.exp ((θ : ℂ) * Complex.I) * X f (τ f)) ∂μ) ∂ν) =
      2 * Real.pi * v z := by
    have hcon : (fun θ : ℝ => ∫ f : Ω, vInd (z + Complex.exp ((θ : ℂ) * Complex.I) * X f (τ f)) ∂μ) =
        fun _ => v z := funext fun θ => (hrot_eq θ).symm
    rw [hcon, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hinner_const : ∀ᵐ f ∂μ,
      (∫ θ : ℝ, vInd (z + Complex.exp ((θ : ℂ) * Complex.I) * X f (τ f)) ∂ν) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        v (z + (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * Complex.I) ∂volume := by
    filter_upwards [hae_τ] with f ⟨_, hτ_norm, _⟩
    set α : ℝ := Complex.arg (X f (τ f))
    have hpolar : X f (τ f) = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (X f (τ f))
      rw [hτ_norm] at h; exact h.symm
    let g : ℝ → ℝ := fun θ => vInd (z + (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * Complex.I)
    have hrew : ∀ θ : ℝ,
        vInd (z + Complex.exp ((θ : ℂ) * Complex.I) * X f (τ f)) = g (θ + α) := fun θ => by
      dsimp only [g]
      congr 1
      rw [hpolar, ← mul_assoc, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)) (r : ℂ), mul_assoc,
        ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    simp_rw [hrew]
    dsimp only [ν]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hg_per : Function.Periodic g (2 * Real.pi) := fun θ => by
      simp only [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hshift : (∫ θ in (-Real.pi)..Real.pi, g (θ + α)) = ∫ θ in (-Real.pi)..Real.pi, g θ := by
      rw [intervalIntegral.integral_comp_add_right]
      have hlen1 : -Real.pi + α + 2 * Real.pi = Real.pi + α := by ring
      have hlen2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      calc (∫ x in (-Real.pi + α)..(Real.pi + α), g x)
          = ∫ x in (-Real.pi + α)..((-Real.pi + α) + 2 * Real.pi), g x := by rw [hlen1]
        _ = ∫ x in (-Real.pi)..(-Real.pi + 2 * Real.pi), g x :=
            hg_per.intervalIntegral_add_eq (-Real.pi + α) (-Real.pi)
        _ = ∫ x in (-Real.pi)..Real.pi, g x := by rw [hlen2]
    rw [hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hmem : z + (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * Complex.I ∈ V := by
      apply hρ_sub
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z + (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * Complex.I - z =
          (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hrρ
    exact Set.indicator_of_mem hmem v
  have hRHS_avg : (∫ f : Ω, (∫ θ : ℝ, vInd (z + Complex.exp ((θ : ℂ) * Complex.I) * X f (τ f)) ∂ν) ∂μ) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        v (z + (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * Complex.I) ∂volume := by
    rw [integral_congr_ae hinner_const, integral_const, smul_eq_mul]
    have : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [this, one_mul]
  rw [hLHS_avg, hRHS_avg] at hswap
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  change v z = _
  rw [← hswap]; field_simp [h2pi]

/-- Any local exit probability is `C^2` and harmonic (`v_xx + v_yy = 0`) on `V`! -/
lemma exitProb_contDiff_harmonic_of_local {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {V : Set ℂ} (hV : IsOpen V) (Ev : ℂ → Set Ω)
    (hEv_meas : MeasurableSet {p : ℂ × Ω | p.1 ∈ V ∧ p.2 ∈ Ev p.1})
    (hloc : ∀ z ∈ V, ∀ r > 0, Metric.ball z r ⊆ V → ∀ t₀ : ℝ≥0, ∀ f : Ω,
      (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), z + X f s ∈ Metric.ball z r) →
      (f ∈ Ev z ↔ shiftMap2 t₀ f ∈ Ev (z + X f t₀)))
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    let v : ℝ × ℝ → ℝ := fun p => (P.prod P).real (Ev ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
    ContDiffAt ℝ 2 v (z₀.re, z₀.im) ∧
    deriv (fun x => deriv (fun x' => v (x', z₀.im)) x) z₀.re +
      deriv (fun y => deriv (fun y' => v (z₀.re, y')) y) z₀.im = 0 := by
  intro v
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  set R_p : ℝ := R / 2
  have hRp : 0 < R_p := by positivity
  let toC : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hdist_le : ∀ p q : ℝ × ℝ, dist (toC p) (toC q) ≤ 2 * dist p q := fun p q => by
    rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hre : (toC p - toC q).re = p.1 - q.1 := by simp [toC]
    have him : (toC p - toC q).im = p.2 - q.2 := by simp [toC]
    calc ‖toC p - toC q‖ ≤ |(toC p - toC q).re| + |(toC p - toC q).im| :=
          complex_norm_le_abs_re_add_abs_im _
      _ = |p.1 - q.1| + |p.2 - q.2| := by rw [hre, him]
      _ ≤ max |p.1 - q.1| |p.2 - q.2| + max |p.1 - q.1| |p.2 - q.2| := by
          exact add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |p.1 - q.1| |p.2 - q.2| := by ring
  have htoC_z₀ : toC (z₀.re, z₀.im) = z₀ := Complex.re_add_im z₀
  have hmap_ball : Set.MapsTo toC (Metric.ball (z₀.re, z₀.im) R_p) (Metric.ball z₀ R) := fun p hp => by
    rw [Metric.mem_ball]
    calc dist (toC p) z₀ = dist (toC p) (toC (z₀.re, z₀.im)) := by rw [htoC_z₀]
      _ ≤ 2 * dist p (z₀.re, z₀.im) := hdist_le p (z₀.re, z₀.im)
      _ < 2 * R_p := by linarith [Metric.mem_ball.mp hp]
      _ = R := by dsimp [R_p]; ring
  have hv_cont : ContinuousOn v (Metric.ball (z₀.re, z₀.im) R_p) := by
    have hc1 := (exitProb_continuousOn_of_local hB.toIsPreBrownianReal hV Ev hEv_meas hloc).mono hball
    have hc2 : Continuous toC := by unfold toC; fun_prop
    exact hc1.comp hc2.continuousOn hmap_ball
  refine contDiff_harmonic_of_circular_mvp hRp hv_cont fun p hp r hr hrp => ?_
  have hz_mem : toC p ∈ Metric.ball z₀ R := hmap_ball hp
  have hrR : r < R - dist (toC p) z₀ := by
    have hd1 : dist (toC p) z₀ ≤ 2 * dist p (z₀.re, z₀.im) := by
      conv_lhs => rw [← htoC_z₀]
      exact hdist_le p (z₀.re, z₀.im)
    have hd2 : dist p (z₀.re, z₀.im) < R_p := Metric.mem_ball.mp hp
    dsimp [R_p] at hrp hd2
    linarith
  have hmvp := exitProb_circular_mvp_of_local hB hV Ev hEv_meas hloc hR hball hz_mem hr hrR
  convert hmvp using 2
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  dsimp only [v, toC]; congr 2; push_cast; ring

set_option maxHeartbeats 800000 in
/-- Multi-scale geometric barrier decay: hitting a scale-`8^k * r₀` exterior target ball at each of `M`
concentric scales kills `Ev z` with uniform probability `≥ c₀`, yielding `μ.real (Ev z) ≤ (1 - c₀)^M`. -/
lemma exitProb_scale_decay {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
      ∀ (M : ℕ) (q : ℂ) (r₀ : ℝ), 0 < r₀ →
        ∀ (w : ℕ → ℂ), (∀ k < M, dist (w k) q ≤ 3 * (8 ^ k * r₀)) →
        ∀ (Ev : ℂ → Set Ω),
          MeasurableSet {p : ℂ × Ω | p.1 ∈ Metric.ball q (8 ^ M * r₀) ∧ p.2 ∈ Ev p.1} →
          (∀ k < M, ∀ z ∈ Metric.ball q (8 ^ k * r₀), ∀ f : Ω,
            ‖z + X f ((8 ^ k * r₀) ^ 2) - w k‖ < (8 ^ k * r₀) / 4 →
            (∀ s ∈ Set.Icc (0 : ℝ) ((8 ^ k * r₀) ^ 2), dist (z + X f s) q < 7 * (8 ^ k * r₀)) →
            f ∉ Ev z) →
          (∀ z ∈ Metric.ball q (8 ^ M * r₀), ∀ t₀ : ℝ≥0, ∀ f : Ω,
            (∀ s ∈ Set.Icc (0 : ℝ) (t₀ : ℝ), dist (z + X f s) q < 8 ^ M * r₀) →
            f ∈ Ev z → shiftMap2 t₀ f ∈ Ev (z + X f t₀)) →
          ∀ z ∈ Metric.ball q r₀, (P.prod P).real (Ev z) ≤ (1 - c₀) ^ M := by
  let μ := P.prod P
  have hpre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  obtain ⟨c₁, hc₁_pos, htube⟩ := prob_tube_hit_ball hpre
  set c₀ : ℝ := min c₁ (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc₁_pos (by norm_num)
  have hc₀_lt1 : c₀ < 1 := (min_le_right c₁ (1 / 2)).trans_lt (by norm_num)
  refine ⟨c₀, hc₀_pos, hc₀_lt1, ?_⟩
  intro M
  induction M with
  | zero =>
    intro q r₀ _ _ _ _ _ _ _ z _
    rw [pow_zero]; exact probReal_le_one
  | succ M ih =>
    intro q r₀ hr₀ w hw Ev hEv_meas hkill hrenew z hz
    -- Specialize IH to `(q, 8 * r₀, fun k => w (k + 1), Ev)`
    have h8_eq : ∀ k : ℕ, (8 : ℝ) ^ k * (8 * r₀) = (8 : ℝ) ^ (k + 1) * r₀ := fun k => by ring
    have hIH : ∀ z' ∈ Metric.ball q (8 * r₀), μ.real (Ev z') ≤ (1 - c₀) ^ M := by
      refine ih q (8 * r₀) (by positivity) (fun k => w (k + 1)) ?_ Ev ?_ ?_ ?_
      · intro k hk; rw [h8_eq]; exact hw (k + 1) (Nat.succ_lt_succ hk)
      · convert hEv_meas using 2; ext ⟨p1, p2⟩; rw [h8_eq]
      · intro k hk z' hz' f hf1 hf2
        rw [h8_eq] at hz' hf1 hf2
        exact hkill (k + 1) (Nat.succ_lt_succ hk) z' hz' f hf1 hf2
      · intro z' hz' t₀ f hf1 hf2
        rw [h8_eq] at hz' hf1
        exact hrenew z' hz' t₀ f hf1 hf2
    have hM1_ge : 8 * r₀ ≤ (8 : ℝ) ^ (M + 1) * r₀ := by
      have h1 : (8 : ℝ) ^ 1 ≤ (8 : ℝ) ^ (M + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le M))
      rw [pow_one] at h1; nlinarith
    have hz_big : z ∈ Metric.ball q ((8 : ℝ) ^ (M + 1) * r₀) :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (by linarith))
    have hEvz_m : MeasurableSet (Ev z) := by
      have h := hEv_meas.preimage (measurable_const.prodMk measurable_id : Measurable (fun f : Ω => (z, f)))
      have heq : (fun f : Ω => (z, f)) ⁻¹' {p : ℂ × Ω | p.1 ∈ Metric.ball q (8 ^ (M + 1) * r₀) ∧ p.2 ∈ Ev p.1} = Ev z := by
        ext f
        simp only [Set.mem_preimage, Set.mem_setOf_eq, hz_big, true_and]
      rwa [heq] at h
    -- Killing event at scale `r₀`: reach `ball (w 0) (r₀ / 4)` at time `r₀^2` inside `‖X‖ < 6 * r₀`
    set t_hit : ℝ≥0 := (r₀ ^ 2).toNNReal
    have ht_coe : (t_hit : ℝ) = r₀ ^ 2 := Real.coe_toNNReal _ (sq_nonneg r₀)
    have ht_ne : t_hit ≠ 0 := by
      intro h0
      have h1 : (t_hit : ℝ) = 0 := by simp [h0]
      nlinarith
    set Kill : Set Ω :=
      {f : Ω | ‖X f (r₀ ^ 2) - (w 0 - z)‖ < r₀ / 4 ∧ ∀ s ∈ Set.Icc (0 : ℝ) (r₀ ^ 2), ‖X f s‖ < 6 * r₀}
    have hKill_m : MeasurableSet Kill := by
      have h2 : MeasurableSet {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (r₀ ^ 2), ‖X f s‖ < 6 * r₀} := by
        have heq : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) (r₀ ^ 2), ‖X f s‖ < 6 * r₀} =
            ({f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) (r₀ ^ 2), 6 * r₀ ≤ ‖X f s‖})ᶜ := by
          ext f; simp [not_exists, not_le]
        rw [heq]; exact (measurableSet_exists_Icc_norm_ge (sq_pos_of_pos hr₀)).compl
      exact (measurableSet_lt ((measurable_X_eval _).sub measurable_const).norm measurable_const).inter h2
    have hKill_lb : ENNReal.ofReal c₀ ≤ μ Kill := by
      set v₀ : ℂ := (w 0 - z) / (r₀ : ℂ)
      have hv₀ : ‖v₀‖ ≤ 4 := by
        dsimp only [v₀]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀, div_le_iff₀ hr₀]
        have h1 : dist (w 0) q ≤ 3 * r₀ := by simpa using hw 0 (Nat.zero_lt_succ M)
        have h2 : dist q z < r₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hz
        have h3 : ‖w 0 - z‖ ≤ dist (w 0) q + dist q z := by
          rw [← dist_eq_norm]; exact dist_triangle _ _ _
        linarith
      have hmp := measurePreserving_scaleMap2 hpre ht_ne
      set T0 : Set Ω := {g : Ω | ‖X g 1 - v₀‖ < 1 / 4 ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖X g u‖ < 6}
      have hT0_m : MeasurableSet T0 := by
        have h2 : MeasurableSet {g : Ω | ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖X g u‖ < 6} := by
          have heq : {g : Ω | ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖X g u‖ < 6} =
              ({g : Ω | ∃ u ∈ Set.Icc (0 : ℝ) 1, 6 ≤ ‖X g u‖})ᶜ := by
            ext g; simp [not_exists, not_le]
          rw [heq]; exact (measurableSet_exists_Icc_norm_ge zero_lt_one).compl
        exact (measurableSet_lt ((measurable_X_eval 1).sub measurable_const).norm measurable_const).inter h2
      have hpre_eq : scaleMap2 t_hit ⁻¹' T0 = Kill := by
        ext f
        simp only [T0, Kill, Set.mem_preimage, Set.mem_ofPred_eq]
        have hsqrt : Real.sqrt (t_hit : ℝ) = r₀ := by rw [ht_coe, Real.sqrt_sq hr₀.le]
        have hXsc : ∀ u : ℝ, 0 ≤ u → X (scaleMap2 t_hit f) u = (r₀ : ℂ)⁻¹ * X f (r₀ ^ 2 * u) := fun u hu => by
          rw [X_scaleMap2 t_hit f hu, hsqrt, ht_coe]
        constructor
        · rintro ⟨h1, h2⟩
          rw [hXsc 1 zero_le_one, mul_one] at h1
          have h1' : ‖X f (r₀ ^ 2) - (w 0 - z)‖ < r₀ / 4 := by
            have hfac : (r₀ : ℂ)⁻¹ * X f (r₀ ^ 2) - v₀ = (r₀ : ℂ)⁻¹ * (X f (r₀ ^ 2) - (w 0 - z)) := by
              dsimp only [v₀]; ring
            rw [hfac, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀,
              inv_mul_eq_div, div_lt_iff₀ hr₀] at h1
            linarith
          refine ⟨h1', fun s hs => ?_⟩
          have hu := h2 (s / r₀ ^ 2) ⟨div_nonneg hs.1 (sq_nonneg r₀), (div_le_one (sq_pos_of_pos hr₀)).mpr hs.2⟩
          rw [hXsc _ (div_nonneg hs.1 (sq_nonneg r₀)), mul_div_cancel₀ _ (sq_pos_of_pos hr₀).ne',
            norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀,
            inv_mul_eq_div, div_lt_iff₀ hr₀] at hu
          linarith
        · rintro ⟨h1, h2⟩
          constructor
          · rw [hXsc 1 zero_le_one, mul_one]
            have hfac : (r₀ : ℂ)⁻¹ * X f (r₀ ^ 2) - v₀ = (r₀ : ℂ)⁻¹ * (X f (r₀ ^ 2) - (w 0 - z)) := by
              dsimp only [v₀]; ring
            rw [hfac, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀,
              inv_mul_eq_div, div_lt_iff₀ hr₀]
            linarith
          · intro u hu
            rw [hXsc u hu.1, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀,
              inv_mul_eq_div, div_lt_iff₀ hr₀]
            have hsu : r₀ ^ 2 * u ∈ Set.Icc (0 : ℝ) (r₀ ^ 2) := ⟨mul_nonneg (sq_nonneg r₀) hu.1, by nlinarith [hu.2]⟩
            linarith [h2 _ hsu]
      calc ENNReal.ofReal c₀ ≤ ENNReal.ofReal c₁ := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ ≤ μ T0 := htube v₀ hv₀
        _ = μ (scaleMap2 t_hit ⁻¹' T0) := (hmp.measure_preimage hT0_m.nullMeasurableSet).symm
        _ = μ Kill := by rw [hpre_eq]
    have hKill_disj : Disjoint (Ev z) Kill := by
      rw [Set.disjoint_left]
      intro f hfEv hfK
      have h1 : ‖z + X f ((8 ^ 0 * r₀) ^ 2) - w 0‖ < (8 ^ 0 * r₀) / 4 := by
        simpa [show z + X f (r₀ ^ 2) - w 0 = X f (r₀ ^ 2) - (w 0 - z) by ring] using hfK.1
      have h2 : ∀ s ∈ Set.Icc (0 : ℝ) ((8 ^ 0 * r₀) ^ 2), dist (z + X f s) q < 7 * (8 ^ 0 * r₀) := by
        intro s hs
        simp only [pow_zero, one_mul] at hs ⊢
        have htri : dist (z + X f s) q ≤ ‖X f s‖ + dist z q := by
          rw [dist_eq_norm, dist_eq_norm, show z + X f s - q = X f s + (z - q) by ring]
          exact norm_add_le _ _
        linarith [hfK.2 s hs, Metric.mem_ball.mp hz]
      exact hkill 0 (Nat.zero_lt_succ M) z (by simpa using hz) f h1 h2 hfEv
    -- First exit time from `ball q (7 * r₀)` via `ae_hits_sphere`
    let τ : Ω → ℝ := fun f => sInf {t : ℝ | 0 ≤ t ∧ 7 * r₀ ≤ ‖(z - q) + X f t‖}
    have hzq_lt : ‖z - q‖ < 7 * r₀ := by
      have h1 : dist z q < r₀ := Metric.mem_ball.mp hz
      rw [← dist_eq_norm]; linarith
    have hae_hit : ∀ᵐ f ∂μ, X f 0 = 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ ‖(z - q) + X f t‖ = 7 * r₀ := by
      filter_upwards [ae_X_zero hpre, ae_hits_sphere hB (z - q) hzq_lt] with f h1 h2
      exact ⟨h1, h2⟩
    have hae_τ : ∀ᵐ f ∂μ, 0 < τ f ∧ ‖(z - q) + X f (τ f)‖ = 7 * r₀ ∧
        ∀ s ∈ Set.Ico 0 (τ f), ‖(z - q) + X f s‖ < 7 * r₀ := by
      filter_upwards [hae_hit] with f ⟨hX0, t₁, ht₁0, ht₁r⟩
      set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ 7 * r₀ ≤ ‖(z - q) + X f t‖}
      have hS_ne : S.Nonempty := ⟨t₁, ht₁0, ht₁r.ge⟩
      have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
      have hS_closed : IsClosed S :=
        isClosed_Ici.inter (isClosed_Ici.preimage (continuous_norm.comp (continuous_const.add (continuous_X f))))
      have hτ_mem : τ f ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hτ_pos : 0 < τ f := lt_of_le_of_ne hτ_mem.1 fun h0 => by
        have h1 := hτ_mem.2; rw [← h0, hX0, add_zero, ← dist_eq_norm] at h1
        linarith [Metric.mem_ball.mp hz]
      have hlt_before : ∀ s ∈ Set.Ico 0 (τ f), ‖(z - q) + X f s‖ < 7 * r₀ := fun s ⟨hs0, hst⟩ => by
        by_contra hge; push Not at hge
        exact not_le_of_gt hst (csInf_le hS_bdd ⟨hs0, hge⟩)
      have hτ_eq : ‖(z - q) + X f (τ f)‖ = 7 * r₀ := by
        apply le_antisymm _ hτ_mem.2
        by_contra hgt; push Not at hgt
        have hopen : IsOpen ((fun s => ‖(z - q) + X f s‖) ⁻¹' Set.Ioi (7 * r₀)) :=
          isOpen_Ioi.preimage (continuous_norm.comp (continuous_const.add (continuous_X f)))
        obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen (τ f) hgt
        set s' := max 0 (τ f - δ / 2)
        have hs'1 : s' < τ f := max_lt hτ_pos (by linarith)
        have hs'2 : s' ∈ Metric.ball (τ f) δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) (τ f - δ / 2)], by linarith⟩
        exact not_lt_of_ge (hlt_before s' ⟨le_max_left _ _, hs'1⟩).le (hb hs'2)
      exact ⟨hτ_pos, hτ_eq, hlt_before⟩
    -- Dyadic stopping partition `A n k` for exiting `ball q (7 * r₀)` inside `ball q (7.5 * r₀)`
    let step : ℕ → ℕ → ℝ≥0 := fun n k => (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)
    let A : ℕ → ℕ → Set Ω := fun n k =>
      {f : Ω | (∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ n), ‖(z - q) + X f s‖ < 7 * r₀) ∧
        (∃ s ∈ Set.Icc (0 : ℝ) (step n k : ℝ), 7 * r₀ ≤ ‖(z - q) + X f s‖) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (step n k : ℝ), ‖(z - q) + X f s‖ ≤ 15 / 2 * r₀)}
    have hstep_coe : ∀ n k, (step n k : ℝ) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := fun n k => by simp [step]
    have hstep_pos : ∀ n k, (0 : ℝ) < (step n k : ℝ) := fun n k => by rw [hstep_coe]; positivity
    have hAm : ∀ n k, MeasurableSet (A n k) := fun n k => by
      have h1 : MeasurableSet {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ n), ‖(z - q) + X f s‖ < 7 * r₀} := by
        by_cases hk : k = 0
        · subst hk
          simp only [Nat.cast_zero]
          have heq : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((0 : ℝ) / (2 : ℝ) ^ n), ‖(z - q) + X f s‖ < 7 * r₀} =
              {f : Ω | ‖(z - q) + X f 0‖ < 7 * r₀} := by ext f; simp
          rw [heq]; exact measurableSet_lt (measurable_const.add (measurable_X_eval 0)).norm measurable_const
        · have heq : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ n), ‖(z - q) + X f s‖ < 7 * r₀} =
              ({f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ n), 7 * r₀ ≤ ‖(z - q) + X f s‖})ᶜ := by
            ext f; simp [not_exists, not_le]
          rw [heq]; exact (measurableSet_exists_Icc_norm_add_ge (z - q) (by positivity)).compl
      exact h1.inter ((measurableSet_exists_Icc_norm_add_ge (z - q) (hstep_pos n k)).inter
        (measurableSet_forall_Icc_norm_add_le (z - q) (hstep_pos n k)))
    have hAstop : ∀ n k, stopMap2 (step n k) ⁻¹' A n k = A n k := fun n k => by
      ext f
      have hle_k : (k : ℝ) / (2 : ℝ) ^ n ≤ (step n k : ℝ) := by
        rw [hstep_coe]; gcongr; exact_mod_cast Nat.le_succ k
      simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
      refine and_congr ?_ (and_congr ?_ ?_)
      · exact forall_congr' fun s => imp_congr_right fun hs => by
          rw [X_stopMap2_of_le (step n k) f (hs.2.trans hle_k)]
      · exact exists_congr fun s => and_congr_right fun hs => by
          rw [X_stopMap2_of_le (step n k) f hs.2]
      · exact forall_congr' fun s => imp_congr_right fun hs => by
          rw [X_stopMap2_of_le (step n k) f hs.2]
    have hAdisj : ∀ n, Pairwise fun i j => Disjoint (A n i) (A n j) := fun n i j hij => by
      dsimp only
      rw [Set.disjoint_left]
      intro f hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rcases hi.2.1 with ⟨s, hs, hsr⟩
        have hs_le : s ≤ (j : ℝ) / (2 : ℝ) ^ n := hs.2.trans (by
          rw [hstep_coe]; gcongr; exact_mod_cast hlt)
        exact not_le_of_gt (hj.1 s ⟨hs.1, hs_le⟩) hsr
      · rcases hj.2.1 with ⟨s, hs, hsr⟩
        have hs_le : s ≤ (i : ℝ) / (2 : ℝ) ^ n := hs.2.trans (by
          rw [hstep_coe]; gcongr; exact_mod_cast hgt)
        exact not_le_of_gt (hi.1 s ⟨hs.1, hs_le⟩) hsr
    -- Bound `μ.real (Ev z ∩ ⋃ k, A n k) ≤ (1 - c₀)^(M + 1)` for every `n` via `B k = A n k \ Kill`
    have hbound_n : ∀ n : ℕ, μ.real (Ev z ∩ ⋃ k : ℕ, A n k) ≤ (1 - c₀) ^ (M + 1) := by
      intro n
      let B : ℕ → Set Ω := fun k => A n k \ Kill
      have hBm : ∀ k, MeasurableSet (B k) := fun k => (hAm n k).diff hKill_m
      have hBdisj : Pairwise fun i j => Disjoint (B i) (B j) := fun i j hij =>
        (hAdisj n hij).mono Set.sdiff_subset Set.sdiff_subset
      have hBstop : ∀ k, stopMap2 (step n k) ⁻¹' B k = B k := fun k => by
        by_cases hle : r₀ ^ 2 ≤ (step n k : ℝ)
        · have hKstop : stopMap2 (step n k) ⁻¹' Kill = Kill := by
            ext f
            simp only [Kill, Set.mem_preimage, Set.mem_ofPred_eq]
            rw [X_stopMap2_of_le (step n k) f hle]
            refine and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun hs => ?_
            rw [X_stopMap2_of_le (step n k) f (hs.2.trans hle)]
          simp only [B, Set.preimage_sdiff, hAstop n k, hKstop]
        · push Not at hle
          have hdisj_AK : Disjoint (A n k) Kill := by
            rw [Set.disjoint_left]
            intro g hgA hgK
            rcases hgA.2.1 with ⟨s, hs, hsr⟩
            have hs_hit : s ∈ Set.Icc (0 : ℝ) (r₀ ^ 2) := ⟨hs.1, hs.2.trans hle.le⟩
            have htri : ‖(z - q) + X g s‖ ≤ dist z q + ‖X g s‖ := by
              rw [dist_eq_norm]; exact norm_add_le _ _
            linarith [hgK.2 s hs_hit, Metric.mem_ball.mp hz]
          have hBeq : B k = A n k := hdisj_AK.sdiff_eq_left
          rw [hBeq, hAstop n k]
      let H : ℕ → Set (Ω × Ω) := fun k =>
        {p : Ω × Ω | z + X p.1 (step n k : ℝ) ∈ Metric.ball q (8 ^ (M + 1) * r₀) ∧
          p.2 ∈ Ev (z + X p.1 (step n k : ℝ))}
      have hHm : ∀ k, MeasurableSet (H k) := fun k => by
        have hcomp : H k = (fun p : Ω × Ω => (z + X p.1 (step n k : ℝ), p.2)) ⁻¹'
            {p : ℂ × Ω | p.1 ∈ Metric.ball q (8 ^ (M + 1) * r₀) ∧ p.2 ∈ Ev p.1} := rfl
        rw [hcomp]
        exact hEv_meas.preimage ((measurable_const.add ((measurable_X_eval (step n k : ℝ)).comp measurable_fst)).prodMk measurable_snd)
      have hsub : Ev z ∩ ⋃ k : ℕ, A n k ⊆
          ⋃ k : ℕ, B k ∩ {f : Ω | (stopMap2 (step n k) f, shiftMap2 (step n k) f) ∈ H k} := by
        rintro f ⟨hfEv, hfU⟩
        rcases Set.mem_iUnion.mp hfU with ⟨k, hfAk⟩
        have hfBk : f ∈ B k := ⟨hfAk, Set.disjoint_left.mp hKill_disj hfEv⟩
        refine Set.mem_iUnion.mpr ⟨k, hfBk, ?_⟩
        simp only [H, Set.mem_ofPred_eq, X_stopMap2_of_le (step n k) f le_rfl]
        have hstay : ∀ s ∈ Set.Icc (0 : ℝ) (step n k : ℝ), dist (z + X f s) q < (8 : ℝ) ^ (M + 1) * r₀ := fun s hs => by
          have hd : dist (z + X f s) q = ‖(z - q) + X f s‖ := by
            rw [dist_eq_norm]; congr 1; ring
          rw [hd]; linarith [hfAk.2.2 s hs, hM1_ge]
        exact ⟨Metric.mem_ball.mpr (hstay _ ⟨(hstep_pos n k).le, le_rfl⟩),
          hrenew z hz_big (step n k) f hstay hfEv⟩
      have hsm := strongMarkov_nat_stop hpre (step n) B hBm hBstop hBdisj H hHm
      have hterm_ub : ∀ k : ℕ,
          (∫⁻ f in B k, μ {g : Ω | (stopMap2 (step n k) f, g) ∈ H k} ∂μ) ≤
          ENNReal.ofReal ((1 - c₀) ^ M) * μ (B k) := fun k => by
        calc (∫⁻ f in B k, μ {g : Ω | (stopMap2 (step n k) f, g) ∈ H k} ∂μ)
            ≤ ∫⁻ _ in B k, ENNReal.ofReal ((1 - c₀) ^ M) ∂μ := by
              refine setLIntegral_mono' (hBm k) fun f hfBk => ?_
              have hdist8 : dist (z + X f (step n k : ℝ)) q < 8 * r₀ := by
                have hd : dist (z + X f (step n k : ℝ)) q = ‖(z - q) + X f (step n k : ℝ)‖ := by
                  rw [dist_eq_norm]; congr 1; ring
                rw [hd]; linarith [hfBk.1.2.2 _ ⟨(hstep_pos n k).le, le_rfl⟩]
              have hmem_big : z + X f (step n k : ℝ) ∈ Metric.ball q ((8 : ℝ) ^ (M + 1) * r₀) :=
                Metric.mem_ball.mpr (hdist8.trans_le hM1_ge)
              have hset : {g : Ω | (stopMap2 (step n k) f, g) ∈ H k} = Ev (z + X f (step n k : ℝ)) := by
                ext g
                simp only [H, Set.mem_ofPred_eq, X_stopMap2_of_le (step n k) f le_rfl, hmem_big, true_and]
              rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
              exact ENNReal.ofReal_le_ofReal (hIH _ (Metric.mem_ball.mpr hdist8))
          _ = ENNReal.ofReal ((1 - c₀) ^ M) * μ (B k) := setLIntegral_const _ _
      have hKill_compl : μ Killᶜ ≤ ENNReal.ofReal (1 - c₀) := by
        rw [measure_compl hKill_m (measure_ne_top μ _), measure_univ]
        have h1 : ENNReal.ofReal (1 - c₀) + ENNReal.ofReal c₀ = 1 := by
          rw [← ENNReal.ofReal_add (by linarith) hc₀_pos.le, sub_add_cancel, ENNReal.ofReal_one]
        exact tsub_le_iff_right.mpr (by rw [← h1]; exact add_le_add le_rfl hKill_lb)
      have hU_sub : (⋃ k : ℕ, B k) ⊆ Killᶜ :=
        Set.iUnion_subset fun k => fun f hf => hf.2
      have hle_enn : μ (Ev z ∩ ⋃ k : ℕ, A n k) ≤ ENNReal.ofReal ((1 - c₀) ^ (M + 1)) := by
        calc μ (Ev z ∩ ⋃ k : ℕ, A n k)
            ≤ μ (⋃ k : ℕ, B k ∩ {f : Ω | (stopMap2 (step n k) f, shiftMap2 (step n k) f) ∈ H k}) :=
              measure_mono hsub
          _ = ∑' k : ℕ, ∫⁻ f in B k, μ {g : Ω | (stopMap2 (step n k) f, g) ∈ H k} ∂μ := hsm
          _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 - c₀) ^ M) * μ (B k) := tsum_le_tsum hterm_ub
          _ = ENNReal.ofReal ((1 - c₀) ^ M) * ∑' k : ℕ, μ (B k) := ENNReal.tsum_mul_left
          _ = ENNReal.ofReal ((1 - c₀) ^ M) * μ (⋃ k : ℕ, B k) := by rw [measure_iUnion hBdisj hBm]
          _ ≤ ENNReal.ofReal ((1 - c₀) ^ M) * μ Killᶜ := mul_le_mul_of_nonneg_left (measure_mono hU_sub) zero_le
          _ ≤ ENNReal.ofReal ((1 - c₀) ^ M) * ENNReal.ofReal (1 - c₀) := mul_le_mul_of_nonneg_left hKill_compl zero_le
          _ = ENNReal.ofReal ((1 - c₀) ^ (M + 1)) := by
              rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith) M), pow_succ]
      exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg (by linarith) (M + 1)) hle_enn
    -- Pass `n → ∞` by DCT
    have hae_ev : ∀ᵐ f ∂μ, ∃ N₀ : ℕ, ∀ n ≥ N₀, f ∈ ⋃ k : ℕ, A n k := by
      filter_upwards [hae_τ] with f ⟨hτ_pos, hτ_norm, hlt_before⟩
      have hopen : IsOpen ((fun s => ‖(z - q) + X f s‖) ⁻¹' Set.Iio (15 / 2 * r₀)) :=
        isOpen_Iio.preimage (continuous_norm.comp (continuous_const.add (continuous_X f)))
      obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hopen (τ f)
        (by simp only [Set.mem_preimage, Set.mem_Iio, hτ_norm]; linarith)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
      refine ⟨N₀, fun n hn => ?_⟩
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hinv_lt : 1 / (2 : ℝ) ^ n < δ := by
        have h1 : (1 : ℝ) / δ < (2 : ℝ) ^ n := by
          have hlt : (N₀ : ℝ) < (2 : ℝ) ^ n := by
            have : N₀ < 2 ^ n := lt_of_le_of_lt hn Nat.lt_two_pow_self
            exact_mod_cast this
          linarith
        rw [div_lt_iff₀ h2n_pos]; rwa [div_lt_iff₀ hδ, mul_comm] at h1
      set m : ℕ := ⌈(2 : ℝ) ^ n * τ f⌉₊
      have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos h2n_pos hτ_pos)).ne'
      set k : ℕ := m - 1
      have hk1 : k + 1 = m := Nat.sub_add_cancel hm_pos
      have hk_lt : (k : ℝ) < (2 : ℝ) ^ n * τ f := Nat.lt_ceil.mp (by omega : k < m)
      have hle_m : (2 : ℝ) ^ n * τ f ≤ (m : ℝ) := Nat.le_ceil _
      have hkd_lt : (k : ℝ) / (2 : ℝ) ^ n < τ f := (div_lt_iff₀ h2n_pos).mpr (by linarith)
      have hτ_le_step : τ f ≤ (step n k : ℝ) := by rw [hstep_coe, hk1, le_div_iff₀ h2n_pos]; linarith
      have hstep_lt : (step n k : ℝ) < τ f + 1 / (2 : ℝ) ^ n := by
        rw [hstep_coe, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, add_div]; linarith
      refine Set.mem_iUnion.mpr ⟨k, ?_, ?_, ?_⟩
      · intro s hs; exact hlt_before s ⟨hs.1, hs.2.trans_lt hkd_lt⟩
      · exact ⟨τ f, ⟨hτ_pos.le, hτ_le_step⟩, hτ_norm.ge⟩
      · intro s hs
        by_cases hslt : s < τ f
        · exact (hlt_before s ⟨hs.1, hslt⟩).le.trans (by linarith)
        · push Not at hslt
          have hdist : dist s (τ f) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hslt)]; linarith [hs.2]
          exact (hbδ hdist).le
    have htend : Tendsto (fun n => μ.real (Ev z ∩ ⋃ k : ℕ, A n k)) atTop (𝓝 (μ.real (Ev z))) := by
      have hrew : ∀ n, μ.real (Ev z ∩ ⋃ k : ℕ, A n k) =
          ∫ f : Ω, Set.indicator (Ev z ∩ ⋃ k : ℕ, A n k) (fun _ => (1 : ℝ)) f ∂μ := fun n => by
        rw [integral_indicator (hEvz_m.inter (MeasurableSet.iUnion (hAm n))), setIntegral_const, smul_eq_mul, mul_one]
      have hrew0 : μ.real (Ev z) = ∫ f : Ω, Set.indicator (Ev z) (fun _ => (1 : ℝ)) f ∂μ := by
        rw [integral_indicator hEvz_m, setIntegral_const, smul_eq_mul, mul_one]
      simp_rw [hrew]; rw [hrew0]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (measurable_const.indicator (hEvz_m.inter (MeasurableSet.iUnion (hAm n)))).aestronglyMeasurable)
        (integrable_const 1)
        (fun n => Filter.Eventually.of_forall fun f => by
          by_cases h : f ∈ Ev z ∩ ⋃ k : ℕ, A n k <;> simp [h])
        ?_
      filter_upwards [hae_ev] with f ⟨N₀, hN₀⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      by_cases hf : f ∈ Ev z <;> simp [hf, hN₀ n hn]
    exact le_of_tendsto htend (Filter.Eventually.of_forall hbound_n)

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsExitHarmonic
