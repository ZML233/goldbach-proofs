import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Mathlib.MeasureTheory.Constructions.Cylinders

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsRotationalTube

open MeasureTheory ProbabilityTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open scoped ENNReal NNReal Real

noncomputable section

/-! ### Basic pathwise properties and `ae_hits_sphere` -/

lemma ae_X_zero {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂(P.prod P), X f 0 = 0 := by
  have h0 := hB.eval_zero_ae_eq_zero
  have hf1 : ∀ᵐ f ∂(P.prod P), f.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae h0
  have hf2 : ∀ᵐ f ∂(P.prod P), f.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae h0
  filter_upwards [hf1, hf2] with f h1 h2
  simp [X, h1, h2]

lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  nlinarith only [hsq, norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

lemma le_on_Icc_of_rat {g : ℝ → ℝ} (hg : Continuous g) {a b C : ℝ} (hab : a < b)
    (hrat : ∀ q : ℚ, a ≤ (q : ℝ) → (q : ℝ) ≤ b → g q ≤ C) :
    ∀ t ∈ Set.Icc a b, g t ≤ C := by
  intro t ⟨hta, htb⟩
  by_contra hgt
  push Not at hgt
  have hopen : IsOpen (g ⁻¹' Set.Ioi C) := isOpen_Ioi.preimage hg
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t hgt
  by_cases hlt : t < b
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (lt_add_of_pos_right t hδ))
    have hq_mem : (q : ℝ) ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : (q : ℝ) < t + δ := hq2.trans_le (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have h1 : C < g q := hball hq_mem
    have h2 : g q ≤ C := hrat q (hta.trans hq1.le) (hq2.le.trans (min_le_left _ _))
    linarith
  · have htb_eq : t = b := le_antisymm htb (le_of_not_gt hlt)
    subst htb_eq
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hab (sub_lt_self t hδ))
    have hq_mem : (q : ℝ) ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : t - δ < (q : ℝ) := (le_max_right _ _).trans_lt hq1
      exact ⟨by linarith, by linarith⟩
    have h1 : C < g q := hball hq_mem
    have h2 : g q ≤ C := hrat q ((le_max_left _ _).trans_lt hq1).le hq2.le
    linarith

lemma measure_iInter_steps {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (h : ℝ≥0)
    (E : ℕ → Set Ω) (hEm : ∀ i, MeasurableSet (E i))
    (hEstop : ∀ i, stopMap2 h ⁻¹' E i = E i) :
    ∀ k : ℕ, (P.prod P) (⋂ i ∈ Finset.range k, shiftMap2 ((i : ℝ≥0) * h) ⁻¹' E i) =
      ∏ i ∈ Finset.range k, (P.prod P) (E i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (⋂ i ∈ Finset.range (k + 1), shiftMap2 ((i : ℝ≥0) * h) ⁻¹' E i) =
        (⋂ i ∈ Finset.range k, shiftMap2 ((i : ℝ≥0) * h) ⁻¹' E i) ∩
          shiftMap2 ((k : ℝ≥0) * h) ⁻¹' E k := by
      ext g
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hg; exact ⟨fun i hi => hg i (Nat.lt_succ_of_lt hi), hg k (Nat.lt_succ_self k)⟩
      · rintro ⟨hg1, hg2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hg1 i hlt
        · exact hg2
    set A := ⋂ i ∈ Finset.range k, shiftMap2 ((i : ℝ≥0) * h) ⁻¹' E i
    have hAm : MeasurableSet A :=
      MeasurableSet.biInter (Set.to_countable _) fun i _ =>
        (hEm i).preimage (measurable_shiftMap2 _)
    have hAstop : stopMap2 ((k : ℝ≥0) * h) ⁻¹' A = A := by
      ext g
      simp only [A, Set.mem_preimage, Set.mem_iInter, Finset.mem_range]
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      have hcomm : stopMap2 h (shiftMap2 ((i : ℝ≥0) * h) (stopMap2 ((k : ℝ≥0) * h) g)) =
          stopMap2 h (shiftMap2 ((i : ℝ≥0) * h) g) := by
        have h1d : ∀ x : F, stopMap h (shiftMap ((i : ℝ≥0) * h) (stopMap ((k : ℝ≥0) * h) x)) =
            stopMap h (shiftMap ((i : ℝ≥0) * h) x) := fun x => by
          ext t
          simp only [stopMap, shiftMap, ContinuousMap.coe_mk]
          have hle1 : (i : ℝ≥0) * h + min t h ≤ (k : ℝ≥0) * h := by
            have hik : ((i + 1 : ℕ) : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast hi
            calc (i : ℝ≥0) * h + min t h ≤ (i : ℝ≥0) * h + h := add_le_add_right (min_le_right t h) _
              _ = ((i + 1 : ℕ) : ℝ≥0) * h := by push_cast; ring
              _ ≤ (k : ℝ≥0) * h := mul_le_mul_left hik h
          have hle2 : (i : ℝ≥0) * h ≤ (k : ℝ≥0) * h :=
            mul_le_mul_left (by exact_mod_cast hi.le) h
          rw [min_eq_left hle1, min_eq_left hle2]
        exact Prod.ext (h1d g.1) (h1d g.2)
      have hmem : ∀ z : Ω, z ∈ E i ↔ stopMap2 h z ∈ E i := fun z => by
        rw [← Set.mem_preimage (f := stopMap2 h), hEstop i]
      rw [hmem (shiftMap2 ((i : ℝ≥0) * h) (stopMap2 ((k : ℝ≥0) * h) g)),
        hmem (shiftMap2 ((i : ℝ≥0) * h) g), hcomm]
    rw [hsplit, ← hAstop, measure_stop_inter_shift hB ((k : ℝ≥0) * h) hAm (hEm k),
      hAstop, ih, Finset.prod_range_succ]

/-- Almost surely, planar Brownian motion started at `a` (`‖a‖ < R`) hits `Metric.sphere 0 R`. -/
theorem ae_hits_sphere {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (a : ℂ) {R : ℝ} (hR : ‖a‖ < R) :
    ∀ᵐ f ∂(P.prod P), ∃ t : ℝ, 0 ≤ t ∧ ‖a + X f t‖ = R := by
  have hpre : IsPreBrownianReal (fun t (x : F) => x t) P := hB.toIsPreBrownianReal
  set M : ℝ := 2 * (R + ‖a‖) + 1
  set A : Set Ω := {g : Ω | ‖X g 1‖ < M}
  have hAm : MeasurableSet A := measurableSet_lt (measurable_X_eval 1).norm measurable_const
  have hAstop : stopMap2 1 ⁻¹' A = A := by
    ext g
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [X_stopMap2_of_le 1 g (by norm_num)]
  have hAc_pos : 0 < (P.prod P) Aᶜ := by
    have hsub : ({ω : F | M ≤ ω 1} ×ˢ Set.univ) ⊆ Aᶜ := by
      rintro ⟨f1, f2⟩ ⟨hf1, _⟩ hlt
      simp only [A, Set.mem_ofPred_eq] at hlt
      have hre : (X (f1, f2) 1).re = f1 1 := by simp [X]
      have h1 : f1 1 ≤ ‖X (f1, f2) 1‖ := by
        rw [← hre]
        exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
      linarith [show M ≤ f1 1 from hf1]
    have h1d : 0 < P {ω : F | M ≤ ω 1} := by
      have hlaw := hpre.hasLaw_eval (1 : ℝ≥0)
      have hpre_eq : {ω : F | M ≤ ω 1} = (fun ω : F => ω 1) ⁻¹' Set.Ici M := rfl
      rw [hpre_eq, ← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Ici,
        hlaw.map_eq]
      rw [pos_iff_ne_zero]
      intro h0
      have hv0 := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0
      rw [Real.volume_Ici] at hv0
      exact ENNReal.top_ne_zero hv0
    have hprod_pos : 0 < (P.prod P) ({ω : F | M ≤ ω 1} ×ˢ Set.univ) := by
      rw [Measure.prod_prod, measure_univ, mul_one]; exact h1d
    exact hprod_pos.trans_le (measure_mono hsub)
  have hA_lt1 : (P.prod P) A < 1 := by
    have hsum : (P.prod P) A + (P.prod P) Aᶜ = 1 := by
      rw [measure_add_measure_compl hAm, measure_univ]
    by_contra hge
    push Not at hge
    have h1 : (P.prod P) A = 1 := le_antisymm prob_le_one hge
    rw [h1] at hsum
    have : (P.prod P) Aᶜ = 0 :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm)
    exact hAc_pos.ne' this
  have hInter0 : (P.prod P) (⋂ i : ℕ, shiftMap2 (i : ℝ≥0) ⁻¹' A) = 0 := by
    have hle : ∀ k : ℕ, (P.prod P) (⋂ i : ℕ, shiftMap2 (i : ℝ≥0) ⁻¹' A) ≤ ((P.prod P) A) ^ k := by
      intro k
      calc (P.prod P) (⋂ i : ℕ, shiftMap2 (i : ℝ≥0) ⁻¹' A)
          ≤ (P.prod P) (⋂ i ∈ Finset.range k, shiftMap2 ((i : ℝ≥0) * 1) ⁻¹' A) := by
            refine measure_mono fun g hg => ?_
            simp only [Set.mem_iInter, Finset.mem_range, mul_one] at hg ⊢
            intro i _; exact hg i
        _ = ∏ _i ∈ Finset.range k, (P.prod P) A :=
            measure_iInter_steps hpre 1 (fun _ => A) (fun _ => hAm) (fun _ => hAstop) k
        _ = ((P.prod P) A) ^ k := by simp
    have hlim : Tendsto (fun k : ℕ => ((P.prod P) A) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hA_lt1
    exact le_antisymm (ge_of_tendsto' hlim hle) zero_le
  have hae_ex : ∀ᵐ f ∂(P.prod P), ∃ i : ℕ, M ≤ ‖X f ((i : ℝ) + 1) - X f (i : ℝ)‖ := by
    rw [ae_iff]
    refine measure_mono_null (fun f hf => ?_) hInter0
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at hf
    simp only [Set.mem_iInter, Set.mem_preimage, A, Set.mem_ofPred_eq]
    intro i
    rw [X_shiftMap2 (i : ℝ≥0) f (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using hf i
  filter_upwards [ae_X_zero hpre, hae_ex] with f hX0 ⟨i, hi⟩
  have hge : R ≤ ‖a + X f (i : ℝ)‖ ∨ R ≤ ‖a + X f ((i : ℝ) + 1)‖ := by
    by_contra hboth
    push Not at hboth
    have htri : ‖X f ((i : ℝ) + 1) - X f (i : ℝ)‖ ≤
        ‖a + X f ((i : ℝ) + 1)‖ + ‖a + X f (i : ℝ)‖ := by
      have heq : X f ((i : ℝ) + 1) - X f (i : ℝ) =
          (a + X f ((i : ℝ) + 1)) - (a + X f (i : ℝ)) := by ring
      rw [heq]
      exact norm_sub_le _ _
    dsimp only [M] at hi
    linarith [norm_nonneg a]
  have hreach : ∃ T : ℝ, 0 ≤ T ∧ R ≤ ‖a + X f T‖ := by
    rcases hge with h1 | h2
    · exact ⟨(i : ℝ), Nat.cast_nonneg i, h1⟩
    · exact ⟨(i : ℝ) + 1, by positivity, h2⟩
  rcases hreach with ⟨T, hT0, hTR⟩
  have hcont : ContinuousOn (fun t : ℝ => ‖a + X f t‖) (Set.Icc 0 T) :=
    (continuous_const.add (continuous_X f)).norm.continuousOn
  have hR_mem : R ∈ Set.Icc (‖a + X f 0‖) (‖a + X f T‖) := by
    rw [hX0, add_zero]
    exact ⟨hR.le, hTR⟩
  obtain ⟨t, ht, htR⟩ := intermediate_value_Icc hT0 hcont hR_mem
  exact ⟨t, ht.1, htR⟩

/-! ### Rotational invariance of planar Brownian motion -/

def rot2D (θ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun p => (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

private def rot2DLinearEquiv (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  { toFun := rot2D θ
    invFun := rot2D (-θ)
    map_add' := fun p q => by ext <;> dsimp [rot2D] <;> ring
    map_smul' := fun c p => by ext <;> dsimp [rot2D] <;> ring
    left_inv := fun p => by
      ext <;> dsimp [rot2D]
      · rw [Real.cos_neg, Real.sin_neg]
        have hc := Real.cos_sq_add_sin_sq θ
        calc Real.cos θ * (Real.cos θ * p.1 - Real.sin θ * p.2) -
            -Real.sin θ * (Real.sin θ * p.1 + Real.cos θ * p.2)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p.1 := by ring
          _ = p.1 := by rw [hc, one_mul]
      · rw [Real.cos_neg, Real.sin_neg]
        have hc := Real.cos_sq_add_sin_sq θ
        calc -Real.sin θ * (Real.cos θ * p.1 - Real.sin θ * p.2) +
            Real.cos θ * (Real.sin θ * p.1 + Real.cos θ * p.2)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p.2 := by ring
          _ = p.2 := by rw [hc, one_mul]
    right_inv := fun p => by
      ext <;> dsimp [rot2D]
      · rw [Real.cos_neg, Real.sin_neg]
        have hc := Real.cos_sq_add_sin_sq θ
        calc Real.cos θ * (Real.cos θ * p.1 - -Real.sin θ * p.2) -
            Real.sin θ * (-Real.sin θ * p.1 + Real.cos θ * p.2)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p.1 := by ring
          _ = p.1 := by rw [hc, one_mul]
      · rw [Real.cos_neg, Real.sin_neg]
        have hc := Real.cos_sq_add_sin_sq θ
        calc Real.sin θ * (Real.cos θ * p.1 - -Real.sin θ * p.2) +
            Real.cos θ * (-Real.sin θ * p.1 + Real.cos θ * p.2)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p.2 := by ring
          _ = p.2 := by rw [hc, one_mul] }

private lemma det_rot2DLinearEquiv (θ : ℝ) :
    LinearMap.det (rot2DLinearEquiv θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by
    simp [b, LinearEquiv.finTwoArrow, Pi.basisFun_apply]
  have hb1 : b 1 = (0, 1) := by
    simp [b, LinearEquiv.finTwoArrow, Pi.basisFun_apply]
  have hrepr : ∀ p : ℝ × ℝ, b.repr p 0 = p.1 ∧ b.repr p 1 = p.2 := fun p => by
    simp [b, LinearEquiv.finTwoArrow]
  have h00 : LinearMap.toMatrix b b (rot2DLinearEquiv θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 0 0 = Real.cos θ := by
    rw [LinearMap.toMatrix_apply, hb0]
    simpa [rot2DLinearEquiv, rot2D] using (hrepr (rot2D θ (1, 0))).1
  have h10 : LinearMap.toMatrix b b (rot2DLinearEquiv θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 1 0 = Real.sin θ := by
    rw [LinearMap.toMatrix_apply, hb0]
    simpa [rot2DLinearEquiv, rot2D] using (hrepr (rot2D θ (1, 0))).2
  have h01 : LinearMap.toMatrix b b (rot2DLinearEquiv θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 0 1 = -Real.sin θ := by
    rw [LinearMap.toMatrix_apply, hb1]
    simpa [rot2DLinearEquiv, rot2D] using (hrepr (rot2D θ (0, 1))).1
  have h11 : LinearMap.toMatrix b b (rot2DLinearEquiv θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 1 1 = Real.cos θ := by
    rw [LinearMap.toMatrix_apply, hb1]
    simpa [rot2DLinearEquiv, rot2D] using (hrepr (rot2D θ (0, 1))).2
  rw [h00, h10, h01, h11]
  have hc := Real.cos_sq_add_sin_sq θ
  linarith

private lemma measurePreserving_rot2D_volume (θ : ℝ) :
    MeasurePreserving (rot2D θ) (volume : Measure (ℝ × ℝ)) volume := by
  have hm : Measurable (rot2D θ) := by unfold rot2D; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  have h := Measure.addHaar_preimage_linearEquiv (volume : Measure (ℝ × ℝ)) (rot2DLinearEquiv θ) s
  have hsym : ((rot2DLinearEquiv θ).symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      (rot2DLinearEquiv (-θ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
    ext <;> rfl
  rw [hsym, det_rot2DLinearEquiv (-θ)] at h
  simpa [rot2DLinearEquiv] using h

private lemma measurePreserving_rot2D_gaussian (θ : ℝ) (v : ℝ≥0) :
    MeasurePreserving (rot2D θ) ((gaussianReal 0 v).prod (gaussianReal 0 v))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  have hm : Measurable (rot2D θ) := by unfold rot2D; fun_prop
  refine ⟨hm, ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp only [gaussianReal_zero_var]
    rw [Measure.dirac_prod_dirac, Measure.map_dirac' hm]
    congr 1
    simp [rot2D]
  · have hdens : (gaussianReal 0 v).prod (gaussianReal 0 v) =
        (volume : Measure (ℝ × ℝ)).withDensity (fun p => gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2) := by
      rw [gaussianReal_of_var_ne_zero 0 hv,
        prod_withDensity (measurable_gaussianPDF 0 v) (measurable_gaussianPDF 0 v),
        ← Measure.volume_eq_prod]
    have hinv : ∀ p : ℝ × ℝ,
        gaussianPDF 0 v (rot2D θ p).1 * gaussianPDF 0 v (rot2D θ p).2 =
        gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2 := by
      intro p
      unfold gaussianPDF
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      apply congrArg ENNReal.ofReal
      simp only [gaussianPDFReal_def, sub_zero, rot2D]
      have hsq : (Real.cos θ * p.1 - Real.sin θ * p.2) ^ 2 +
          (Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
        have hc := Real.cos_sq_add_sin_sq θ
        calc (Real.cos θ * p.1 - Real.sin θ * p.2) ^ 2 +
              (Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
          _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hc, one_mul]
      have hexp : Real.exp (-(Real.cos θ * p.1 - Real.sin θ * p.2) ^ 2 / (2 * (v : ℝ))) *
          Real.exp (-(Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2 / (2 * (v : ℝ))) =
          Real.exp (-p.1 ^ 2 / (2 * (v : ℝ))) * Real.exp (-p.2 ^ 2 / (2 * (v : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have : -((Real.cos θ * p.1 - Real.sin θ * p.2) ^ 2) / (2 * (v : ℝ)) +
            -((Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2) / (2 * (v : ℝ)) =
            -((Real.cos θ * p.1 - Real.sin θ * p.2) ^ 2 +
              (Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2) / (2 * (v : ℝ)) := by ring
        rw [this, hsq]; ring
      calc (√(2 * π * ↑v))⁻¹ * rexp (-(Real.cos θ * p.1 - Real.sin θ * p.2) ^ 2 / (2 * ↑v)) *
            ((√(2 * π * ↑v))⁻¹ * rexp (-(Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2 / (2 * ↑v)))
          = ((√(2 * π * ↑v))⁻¹ * (√(2 * π * ↑v))⁻¹) *
              (rexp (-(Real.cos θ * p.1 - Real.sin θ * p.2) ^ 2 / (2 * ↑v)) *
               rexp (-(Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2 / (2 * ↑v))) := by ring
        _ = ((√(2 * π * ↑v))⁻¹ * (√(2 * π * ↑v))⁻¹) *
              (rexp (-p.1 ^ 2 / (2 * ↑v)) * rexp (-p.2 ^ 2 / (2 * ↑v))) := by rw [hexp]
        _ = _ := by ring
    ext s hs
    rw [Measure.map_apply hm hs, hdens, withDensity_apply _ (hs.preimage hm), withDensity_apply _ hs]
    have hmp := measurePreserving_rot2D_volume θ
    have hm_pdf : Measurable (fun p : ℝ × ℝ => gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2) :=
      ((measurable_gaussianPDF 0 v).comp measurable_fst).mul
        ((measurable_gaussianPDF 0 v).comp measurable_snd)
    rw [← lintegral_indicator (hs.preimage hm), ← lintegral_indicator hs]
    have heq : (fun p : ℝ × ℝ => Set.indicator (rot2D θ ⁻¹' s)
        (fun q => gaussianPDF 0 v q.1 * gaussianPDF 0 v q.2) p) =
        (fun q : ℝ × ℝ => Set.indicator s
        (fun r => gaussianPDF 0 v r.1 * gaussianPDF 0 v r.2) q) ∘ rot2D θ := by
      ext p
      by_cases hp : rot2D θ p ∈ s
      · simp [hp, hinv p]
      · simp [hp]
    rw [heq]
    exact hmp.lintegral_comp (hm_pdf.indicator hs)

def rotMap2 (θ : ℝ) (f : Ω) : Ω :=
  (⟨fun t => Real.cos θ * f.1 t - Real.sin θ * f.2 t, by fun_prop⟩,
   ⟨fun t => Real.sin θ * f.1 t + Real.cos θ * f.2 t, by fun_prop⟩)

lemma measurable_rotMap2 (θ : ℝ) : Measurable (rotMap2 θ) := by
  have hm1 : Measurable (fun f : Ω => (rotMap2 θ f).1) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (((ContinuousMap.measurable_eval t).comp measurable_fst).const_mul _).sub
      (((ContinuousMap.measurable_eval t).comp measurable_snd).const_mul _)
  have hm2 : Measurable (fun f : Ω => (rotMap2 θ f).2) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (((ContinuousMap.measurable_eval t).comp measurable_fst).const_mul _).add
      (((ContinuousMap.measurable_eval t).comp measurable_snd).const_mul _)
  exact hm1.prodMk hm2

lemma X_rotMap2 (θ : ℝ) (f : Ω) (t : ℝ) :
    X (rotMap2 θ f) t = Complex.exp ((θ : ℂ) * Complex.I) * X f t := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I]
    simp [X, rotMap2]
  · rw [Complex.exp_ofReal_mul_I]
    simp [X, rotMap2]; ring

lemma rotMap2_stopMap2 (θ : ℝ) (t₀ : ℝ≥0) (f : Ω) :
    rotMap2 θ (stopMap2 t₀ f) = stopMap2 t₀ (rotMap2 θ f) := by
  apply Prod.ext <;> ext t <;> simp [rotMap2, stopMap2, stopMap]

lemma rotMap2_shiftMap2 (θ : ℝ) (t₀ : ℝ≥0) (f : Ω) :
    rotMap2 θ (shiftMap2 t₀ f) = shiftMap2 t₀ (rotMap2 θ f) := by
  apply Prod.ext <;> ext t <;> simp [rotMap2, shiftMap2, shiftMap] <;> ring

private lemma map_eval2_rotMap2 {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (θ : ℝ) :
    ∀ (n : ℕ) (t : Fin n → ℝ≥0), Monotone t →
      (P.prod P).map (fun f : Ω => fun i : Fin n => (f.1 (t i), f.2 (t i))) =
      ((P.prod P).map (rotMap2 θ)).map (fun f : Ω => fun i : Fin n => (f.1 (t i), f.2 (t i))) := by
  intro n
  induction n with
  | zero =>
    intro t _
    have hm : Measurable (fun f : Ω => fun i : Fin 0 => (f.1 (t i), f.2 (t i))) :=
      Measurable.of_eval fun i => Fin.elim0 i
    have : IsProbabilityMeasure ((P.prod P).map (rotMap2 θ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_rotMap2 θ).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((P.prod P).map (fun f : Ω => fun i : Fin 0 => (f.1 (t i), f.2 (t i)))) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (((P.prod P).map (rotMap2 θ)).map
        (fun f : Ω => fun i : Fin 0 => (f.1 (t i), f.2 (t i)))) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    ext s _
    by_cases hne : s.Nonempty
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun x => by
        rcases hne with ⟨y, hy⟩
        have : x = y := funext fun i => i.elim0
        rwa [this]
      rw [huniv, measure_univ, measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]
  | succ n ih =>
    intro t ht
    cases n with
    | zero =>
      let e0 : (Fin 1 → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)
      have hm_ev : Measurable (fun f : Ω => (f.1 (t 0), f.2 (t 0))) :=
        ((ContinuousMap.measurable_eval (t 0)).comp measurable_fst).prodMk
          ((ContinuousMap.measurable_eval (t 0)).comp measurable_snd)
      have hlaw0 : (P.prod P).map (fun f : Ω => (f.1 (t 0), f.2 (t 0))) =
          (gaussianReal 0 (t 0)).prod (gaussianReal 0 (t 0)) := by
        rw [show (fun f : Ω => (f.1 (t 0), f.2 (t 0))) =
            Prod.map (fun x : F => x (t 0)) (fun x : F => x (t 0)) from rfl,
          ← Measure.map_prod_map P P (ContinuousMap.measurable_eval (t 0))
            (ContinuousMap.measurable_eval (t 0)), (hB.hasLaw_eval (t 0)).map_eq]
      have hcomp : (fun f : Ω => fun i : Fin 1 => (f.1 (t i), f.2 (t i))) =
          e0.symm ∘ (fun f : Ω => (f.1 (t 0), f.2 (t 0))) := by
        ext f i <;> fin_cases i <;> rfl
      rw [hcomp, ← Measure.map_map e0.symm.measurable hm_ev,
        ← Measure.map_map e0.symm.measurable hm_ev, Measure.map_map hm_ev (measurable_rotMap2 θ)]
      congr 1
      have hrot : (fun f : Ω => (f.1 (t 0), f.2 (t 0))) ∘ rotMap2 θ =
          rot2D θ ∘ (fun f : Ω => (f.1 (t 0), f.2 (t 0))) := by
        ext f <;> rfl
      rw [hrot, ← Measure.map_map (measurePreserving_rot2D_gaussian θ (t 0)).measurable hm_ev,
        hlaw0, (measurePreserving_rot2D_gaussian θ (t 0)).map_eq]
    | succ k =>
      let t' : Fin (k + 1) → ℝ≥0 := fun i => t i.castSucc
      have ht' : Monotone t' := fun i j hij => ht (Fin.castSucc_le_castSucc_iff.mpr hij)
      set tPrev : ℝ≥0 := t (Fin.last k).castSucc
      set tLast : ℝ≥0 := t (Fin.last (k + 1))
      have hle : tPrev ≤ tLast := ht (Fin.le_last _)
      have hle_i : ∀ i : Fin (k + 1), t' i ≤ tPrev := fun i =>
        ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
      let ev' : Ω → (Fin (k + 1) → ℝ × ℝ) := fun f i => (f.1 (t' i), f.2 (t' i))
      have hm_ev' : Measurable ev' := Measurable.of_eval fun i =>
        ((ContinuousMap.measurable_eval (t' i)).comp measurable_fst).prodMk
          ((ContinuousMap.measurable_eval (t' i)).comp measurable_snd)
      let inc : Ω → ℝ × ℝ := fun g => (g.1 (tLast - tPrev), g.2 (tLast - tPrev))
      have hm_inc : Measurable inc :=
        ((ContinuousMap.measurable_eval _).comp measurable_fst).prodMk
          ((ContinuousMap.measurable_eval _).comp measurable_snd)
      let combine : (Fin (k + 1) → ℝ × ℝ) × (ℝ × ℝ) → (Fin (k + 2) → ℝ × ℝ) := fun p =>
        Fin.snoc p.1 (p.1 (Fin.last k) + p.2)
      have hm_comb : Measurable combine := by
        refine Measurable.of_eval fun i => ?_
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [combine, Fin.snoc_last]
          exact ((measurable_pi_apply (Fin.last k)).comp measurable_fst).add measurable_snd
        · simp only [combine, Fin.snoc_castSucc]
          exact (measurable_pi_apply j).comp measurable_fst
      have hfac : (fun f : Ω => fun i : Fin (k + 2) => (f.1 (t i), f.2 (t i))) =
          combine ∘ (Prod.map ev' inc) ∘ (fun f : Ω => (stopMap2 tPrev f, shiftMap2 tPrev f)) := by
        funext f i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · apply Prod.ext
          · simp only [Function.comp_apply, Prod.map_apply, combine, Fin.snoc_last, ev', inc,
              Prod.fst_add, stopMap2, Prod.map_fst, stopMap, shiftMap2, shiftMap, ContinuousMap.coe_mk, t']
            rw [min_eq_left le_rfl, add_tsub_cancel_of_le hle]; ring
          · simp only [Function.comp_apply, Prod.map_apply, combine, Fin.snoc_last, ev', inc,
              Prod.snd_add, stopMap2, Prod.map_snd, stopMap, shiftMap2, shiftMap, ContinuousMap.coe_mk, t']
            rw [min_eq_left le_rfl, add_tsub_cancel_of_le hle]; ring
        · apply Prod.ext
          · simp only [Function.comp_apply, Prod.map_apply, combine, Fin.snoc_castSucc, ev',
              stopMap2, Prod.map_fst, stopMap, ContinuousMap.coe_mk, t']
            rw [min_eq_left (hle_i j)]
          · simp only [Function.comp_apply, Prod.map_apply, combine, Fin.snoc_castSucc, ev',
              stopMap2, Prod.map_snd, stopMap, ContinuousMap.coe_mk, t']
            rw [min_eq_left (hle_i j)]
      have hpair_meas : Measurable (fun f : Ω => (stopMap2 tPrev f, shiftMap2 tPrev f)) :=
        (measurable_stopMap2 tPrev).prodMk (measurable_shiftMap2 tPrev)
      have hcomm_pair : (fun f : Ω => (stopMap2 tPrev f, shiftMap2 tPrev f)) ∘ rotMap2 θ =
          Prod.map (rotMap2 θ) (rotMap2 θ) ∘ (fun f : Ω => (stopMap2 tPrev f, shiftMap2 tPrev f)) := by
        funext f
        exact Prod.ext (rotMap2_stopMap2 θ tPrev f).symm (rotMap2_shiftMap2 θ tPrev f).symm
      have hlaw_inc : (P.prod P).map inc =
          (gaussianReal 0 (tLast - tPrev)).prod (gaussianReal 0 (tLast - tPrev)) := by
        rw [show inc = Prod.map (fun x : F => x (tLast - tPrev)) (fun x : F => x (tLast - tPrev)) from rfl,
          ← Measure.map_prod_map P P (ContinuousMap.measurable_eval _) (ContinuousMap.measurable_eval _),
          (hB.hasLaw_eval (tLast - tPrev)).map_eq]
      have hrot_inc : ((P.prod P).map (rotMap2 θ)).map inc = (P.prod P).map inc := by
        rw [Measure.map_map hm_inc (measurable_rotMap2 θ)]
        have hcomp_i : inc ∘ rotMap2 θ = rot2D θ ∘ inc := by ext f <;> rfl
        rw [hcomp_i, ← Measure.map_map (measurePreserving_rot2D_gaussian θ (tLast - tPrev)).measurable hm_inc,
          hlaw_inc, (measurePreserving_rot2D_gaussian θ (tLast - tPrev)).map_eq]
      have hrot_ev' : (((P.prod P).map (stopMap2 tPrev)).map (rotMap2 θ)).map ev' =
          ((P.prod P).map (stopMap2 tPrev)).map ev' := by
        have hstop_ev' : ev' ∘ stopMap2 tPrev = ev' := by
          ext f i <;> simp [ev', stopMap2, stopMap, min_eq_left (hle_i i)]
        rw [Measure.map_map (measurable_rotMap2 θ) (measurable_stopMap2 tPrev),
          Measure.map_map hm_ev' ((measurable_rotMap2 θ).comp (measurable_stopMap2 tPrev)),
          Measure.map_map hm_ev' (measurable_stopMap2 tPrev)]
        have h1 : (ev' ∘ rotMap2 θ ∘ stopMap2 tPrev) = ev' ∘ rotMap2 θ := by
          ext f i <;> simp [ev', rotMap2, stopMap2, stopMap, min_eq_left (hle_i i)]
        rw [h1, hstop_ev', ← Measure.map_map hm_ev' (measurable_rotMap2 θ)]
        exact (ih t' ht').symm
      have : IsProbabilityMeasure ((P.prod P).map (stopMap2 tPrev)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_stopMap2 tPrev).aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure (((P.prod P).map (stopMap2 tPrev)).map (rotMap2 θ)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_rotMap2 θ).aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure ((P.prod P).map (rotMap2 θ)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_rotMap2 θ).aemeasurable).mpr inferInstance
      rw [hfac,
        ← Measure.map_map hm_comb ((hm_ev'.prodMap hm_inc).comp hpair_meas),
        ← Measure.map_map hm_comb ((hm_ev'.prodMap hm_inc).comp hpair_meas),
        Measure.map_map ((hm_ev'.prodMap hm_inc).comp hpair_meas) (measurable_rotMap2 θ)]
      congr 1
      rw [Function.comp_assoc, hcomm_pair, ← Function.comp_assoc,
        ← Measure.map_map (hm_ev'.prodMap hm_inc) hpair_meas,
        ← Measure.map_map ((hm_ev'.prodMap hm_inc).comp ((measurable_rotMap2 θ).prodMap (measurable_rotMap2 θ))) hpair_meas,
        map_stopMap2_shiftMap2 hB tPrev,
        ← Measure.map_map (hm_ev'.prodMap hm_inc) ((measurable_rotMap2 θ).prodMap (measurable_rotMap2 θ)),
        ← Measure.map_prod_map _ _ (measurable_rotMap2 θ) (measurable_rotMap2 θ),
        ← Measure.map_prod_map _ _ hm_ev' hm_inc,
        ← Measure.map_prod_map _ _ hm_ev' hm_inc,
        hrot_ev', hrot_inc]

lemma measurePreserving_rotMap2 {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (θ : ℝ) :
    MeasurePreserving (rotMap2 θ) (P.prod P) (P.prod P) := by
  refine ⟨measurable_rotMap2 θ, ?_⟩
  let e : Ω → (ℝ≥0 → ℝ × ℝ) := fun f t => (f.1 t, f.2 t)
  have he_meas : Measurable e :=
    Measurable.of_eval fun t =>
      ((ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
        ((ContinuousMap.measurable_eval t).comp measurable_snd)
  have hms_eq : (inferInstance : MeasurableSpace Ω) =
      MeasurableSpace.comap e MeasurableSpace.pi := by
    change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace F) ⊔
        MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace F) = _
    rw [measurableSpace_F_eq_comap]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, e]
    apply le_antisymm
    · refine sup_le (iSup_le fun t => ?_) (iSup_le fun t => ?_)
      · refine le_iSup_of_le t ?_
        have : (fun x : Ω => x.1 t) = Prod.fst ∘ (fun f : Ω => (f.1 t, f.2 t)) := rfl
        rw [this, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_fst.comap_le
      · refine le_iSup_of_le t ?_
        have : (fun x : Ω => x.2 t) = Prod.snd ∘ (fun f : Ω => (f.1 t, f.2 t)) := rfl
        rw [this, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_snd.comap_le
    · refine iSup_le fun t => ?_
      change MeasurableSpace.comap (fun f : Ω => (f.1 t, f.2 t))
          (MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance) ≤ _
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      exact sup_le (le_sup_of_le_left (le_iSup_of_le t le_rfl))
        (le_sup_of_le_right (le_iSup_of_le t le_rfl))
  have : IsProbabilityMeasure ((P.prod P).map (rotMap2 θ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_rotMap2 θ).aemeasurable).mpr inferInstance
  have hmap_eq : ((P.prod P).map (rotMap2 θ)).map e = (P.prod P).map e := by
    refine ext_of_generate_finite (measurableCylinders (fun _ : ℝ≥0 => ℝ × ℝ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) (by simp)
    rw [mem_measurableCylinders] at hs
    rcases hs with ⟨I, S, hSm, rfl⟩
    have hcard : I.card = I.card := rfl
    let ord : Fin I.card ↪o ℝ≥0 := I.orderEmbOfFin hcard
    have him : Finset.univ.image ord = I := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact Finset.orderEmbOfFin_mem I hcard i
      · rw [Finset.card_image_of_injective _ ord.injective, Finset.card_fin]
    let eqv : Fin I.card ≃ I :=
      Equiv.ofBijective (fun i : Fin I.card => (⟨ord i, Finset.orderEmbOfFin_mem I hcard i⟩ : I))
        ⟨fun i j hij => ord.injective (congrArg Subtype.val hij), fun ⟨x, hx⟩ => by
          have hmem : x ∈ Finset.univ.image ord := by rwa [him]
          rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
          exact ⟨i, rfl⟩⟩
    let equivI : (Fin I.card → ℝ × ℝ) ≃ᵐ (I → ℝ × ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) eqv
    have hcomp_cyl : cylinder I S = (equivI ∘ (fun g : ℝ≥0 → ℝ × ℝ => fun i : Fin I.card => g (ord i))) ⁻¹' S := by
      ext g
      simp only [cylinder, Set.mem_preimage, Function.comp_apply]
      have heq_fn : equivI (fun i : Fin I.card => g (ord i)) = I.restrict g := by
        funext ⟨x, hx⟩
        have hmem : x ∈ Finset.univ.image ord := by rwa [him]
        rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
        have heqv_i : eqv i = ⟨ord i, hx⟩ := rfl
        rw [← heqv_i]
        exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ × ℝ) eqv (fun j => g (ord j)) i
      rw [heq_fn]
    have hm_ord : Measurable (fun g : ℝ≥0 → ℝ × ℝ => fun i : Fin I.card => g (ord i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (ord i)
    rw [hcomp_cyl,
      ← Measure.map_apply (equivI.measurable.comp hm_ord) hSm,
      ← Measure.map_apply (equivI.measurable.comp hm_ord) hSm,
      Measure.map_map (equivI.measurable.comp hm_ord) he_meas,
      Measure.map_map (equivI.measurable.comp hm_ord) he_meas,
      Function.comp_assoc,
      ← Measure.map_map equivI.measurable (hm_ord.comp he_meas),
      ← Measure.map_map equivI.measurable (hm_ord.comp he_meas)]
    congr 2
    exact (map_eval2_rotMap2 hB θ I.card (fun i => ord i) ord.monotone).symm
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap e MeasurableSpace.pi] s := hms_eq ▸ hs
  rcases hs' with ⟨t, ht, rfl⟩
  rw [← Measure.map_apply he_meas ht, ← Measure.map_apply he_meas ht, hmap_eq]

/-! ### Small-time supremum bound and uniform tube hitting probability -/

lemma measurableSet_forall_Icc_norm_le {t r : ℝ} (ht : 0 < t) :
    MeasurableSet {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖X f s‖ ≤ r} := by
  have heq : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖X f s‖ ≤ r} =
      ⋂ q : ℚ, ⋂ (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t), {f : Ω | ‖X f (q : ℝ)‖ ≤ r} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hf q hq; exact hf q hq
    · intro hf s hs
      exact le_on_Icc_of_rat (continuous_norm.comp (continuous_X f)) ht (fun q h0 h1 => hf q ⟨h0, h1⟩) s hs
  rw [heq]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_X_eval q).norm measurable_const

lemma measurableSet_exists_Icc_norm_ge {t r : ℝ} (ht : 0 < t) :
    MeasurableSet {f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) t, r ≤ ‖X f s‖} := by
  have heq : {f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) t, r ≤ ‖X f s‖} =
      ⋂ n : ℕ, ({f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖X f s‖ ≤ r - 1 / ((n : ℝ) + 1)})ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_le]
    constructor
    · rintro ⟨s, hs, hsr⟩ n
      exact ⟨s, hs, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    · intro h
      have hcomp : IsCompact ((fun s => ‖X f s‖) '' Set.Icc (0 : ℝ) t) :=
        isCompact_Icc.image (continuous_norm.comp (continuous_X f))
      have hne : ((fun s => ‖X f s‖) '' Set.Icc (0 : ℝ) t).Nonempty := ⟨‖X f 0‖, 0, ⟨le_rfl, ht.le⟩, rfl⟩
      obtain ⟨y, ⟨s, hs, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
      refine ⟨s, hs, ?_⟩
      by_contra hlt; push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨s', hs', hs'gt⟩ := h n
      have hle : ‖X f s'‖ ≤ ‖X f s‖ := hmax ⟨s', hs', rfl⟩
      linarith
  rw [heq]
  exact MeasurableSet.iInter fun n => (measurableSet_forall_Icc_norm_le ht).compl

lemma prob_sup_norm_ge_le {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t : ℝ≥0} (ht : t ≠ 0) {r : ℝ} (hr : 0 < r) :
    (P.prod P) {f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) (t : ℝ), r ≤ ‖X f s‖} ≤
      ENNReal.ofReal (4 * Real.sqrt (t : ℝ) / r) * ∫⁻ ω, dyadicSum ω ∂P := by
  have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hmp := measurePreserving_scaleMap2 hB ht
  set A : Set Ω := {g : Ω | ∃ u ∈ Set.Icc (0 : ℝ) 1, r / Real.sqrt (t : ℝ) ≤ ‖X g u‖}
  have hAm : MeasurableSet A := measurableSet_exists_Icc_norm_ge (by norm_num)
  have hpre : {f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) (t : ℝ), r ≤ ‖X f s‖} = scaleMap2 t ⁻¹' A := by
    ext f
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, ⟨hs0, hst⟩, hsr⟩
      refine ⟨s / (t : ℝ), ⟨div_nonneg hs0 ht_pos.le, (div_le_one ht_pos).mpr hst⟩, ?_⟩
      rw [X_scaleMap2 t f (div_nonneg hs0 ht_pos.le), mul_div_cancel₀ _ ht_pos.ne', norm_mul,
        ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hsr (Real.sqrt_nonneg _)
    · rintro ⟨u, ⟨hu0, hu1⟩, hur⟩
      refine ⟨(t : ℝ) * u, ⟨mul_nonneg ht_pos.le hu0, by nlinarith⟩, ?_⟩
      rw [X_scaleMap2 t f hu0, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div] at hur
      exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr ht_pos)).mp hur
  rw [hpre, hmp.measure_preimage hAm.nullMeasurableSet]
  set c : ℝ := r / (2 * Real.sqrt (t : ℝ))
  have hc_pos : 0 < c := by positivity
  have hae : ∀ᵐ g ∂(P.prod P), g ∈ A →
      g ∈ ({ω : F | ENNReal.ofReal c ≤ dyadicSum ω} ×ˢ Set.univ) ∪
          (Set.univ ×ˢ {ω : F | ENNReal.ofReal c ≤ dyadicSum ω}) := by
    have h0 := hB.eval_zero_ae_eq_zero
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
      Measure.quasiMeasurePreserving_snd.ae h0] with g hg1 hg2 ⟨u, hu, hur⟩
    have hnorm := complex_norm_le_abs_re_add_abs_im (X g u)
    have hre : (X g u).re = g.1 u.toNNReal := by simp [X]
    have him : (X g u).im = g.2 u.toNNReal := by simp [X]
    rw [hre, him] at hnorm
    have hor : c ≤ |g.1 u.toNNReal| ∨ c ≤ |g.2 u.toNNReal| := by
      dsimp only [c]
      by_contra hboth; push Not at hboth
      have : r / (2 * Real.sqrt (t : ℝ)) + r / (2 * Real.sqrt (t : ℝ)) = r / Real.sqrt (t : ℝ) := by ring
      linarith
    rcases hor with h1 | h2
    · left
      refine ⟨?_, trivial⟩
      calc ENNReal.ofReal c ≤ ENNReal.ofReal |g.1 u.toNNReal| := ENNReal.ofReal_le_ofReal h1
        _ = ‖g.1 u.toNNReal‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
        _ ≤ dyadicSum g.1 := enorm_le_dyadicSum g.1 hg1 u hu
    · right
      refine ⟨trivial, ?_⟩
      calc ENNReal.ofReal c ≤ ENNReal.ofReal |g.2 u.toNNReal| := ENNReal.ofReal_le_ofReal h2
        _ = ‖g.2 u.toNNReal‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
        _ ≤ dyadicSum g.2 := enorm_le_dyadicSum g.2 hg2 u hu
  have h1d : P {ω : F | ENNReal.ofReal c ≤ dyadicSum ω} ≤
      ENNReal.ofReal (2 * Real.sqrt (t : ℝ) / r) * ∫⁻ ω, dyadicSum ω ∂P := by
    have hmark := mul_meas_ge_le_lintegral₀ (μ := P) measurable_dyadicSum.aemeasurable (ENNReal.ofReal c)
    have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hdiv : P {ω : F | ENNReal.ofReal c ≤ dyadicSum ω} ≤
        (∫⁻ ω, dyadicSum ω ∂P) / ENNReal.ofReal c := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hmark
    refine hdiv.trans_eq ?_
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hc_pos]
    congr 2; dsimp only [c]; field_simp
  calc (P.prod P) A
      ≤ (P.prod P) (({ω : F | ENNReal.ofReal c ≤ dyadicSum ω} ×ˢ Set.univ) ∪
          (Set.univ ×ˢ {ω : F | ENNReal.ofReal c ≤ dyadicSum ω})) := measure_mono_ae hae
    _ ≤ (P.prod P) ({ω : F | ENNReal.ofReal c ≤ dyadicSum ω} ×ˢ Set.univ) +
          (P.prod P) (Set.univ ×ˢ {ω : F | ENNReal.ofReal c ≤ dyadicSum ω}) := measure_union_le _ _
    _ = P {ω : F | ENNReal.ofReal c ≤ dyadicSum ω} + P {ω : F | ENNReal.ofReal c ≤ dyadicSum ω} := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (t : ℝ) / r) * ∫⁻ ω, dyadicSum ω ∂P +
          ENNReal.ofReal (2 * Real.sqrt (t : ℝ) / r) * ∫⁻ ω, dyadicSum ω ∂P := add_le_add h1d h1d
    _ = ENNReal.ofReal (4 * Real.sqrt (t : ℝ) / r) * ∫⁻ ω, dyadicSum ω ∂P := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring

private def StepEndLin (M : ℕ) (v : ℂ) : Set Ω :=
  {g : Ω | |(X g (1 / (M : ℝ))).re - v.re| ≤ 1 / (32 * (M : ℝ)) ∧
    |(X g (1 / (M : ℝ))).im - v.im| ≤ 1 / (32 * (M : ℝ))}

private def StepOscLin (M : ℕ) : Set Ω :=
  {g : Ω | ∀ u ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ)), ‖X g u‖ ≤ 1 / 8}

private lemma gaussianReal_Icc_lower_lin {M : ℕ} (hM : 20 ≤ M) {a : ℝ} (ha : |a| ≤ 4 / (M : ℝ)) :
    let h : ℝ≥0 := (M : ℝ≥0)⁻¹
    let ε : ℝ := 1 / (32 * (M : ℝ))
    let c₁ : ℝ := (16 * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)
    ENNReal.ofReal (c₁ / Real.sqrt (M : ℝ)) ≤
      gaussianReal 0 h (Set.Icc (a - ε) (a + ε)) := by
  intro h ε c₁
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hh_ne : h ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hh_coe : (h : ℝ) = (M : ℝ)⁻¹ := by simp [h]
  rw [gaussianReal_apply 0 hh_ne]
  have hpdf_lb : ∀ x ∈ Set.Icc (a - ε) (a + ε),
      ENNReal.ofReal (Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)) ≤
        gaussianPDF 0 h x := by
    intro x ⟨hx1, hx2⟩
    unfold gaussianPDF
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal_def, hh_coe]
    have hsqrt : (Real.sqrt (2 * Real.pi * (M : ℝ)⁻¹))⁻¹ =
        Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv, mul_comm]
    rw [hsqrt]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hx_abs : |x| ≤ 5 / (M : ℝ) := by
      have ha' := abs_le.mp ha
      rw [abs_le]
      dsimp only [ε] at hx1 hx2
      have h32 : 1 / (32 * (M : ℝ)) ≤ 1 / (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hMpos]; linarith
      have h5 : 4 / (M : ℝ) + 1 / (M : ℝ) = 5 / (M : ℝ) := by ring
      constructor <;> linarith
    have hx_sq : x ^ 2 ≤ (5 / (M : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have hM20 : (20 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hbound : x ^ 2 / (2 * (M : ℝ)⁻¹) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (5 / (M : ℝ)) ^ 2 = 25 / ((M : ℝ) ^ 2) := by ring
      have h2 : 25 / ((M : ℝ) ^ 2) ≤ 4 / (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hMpos]; nlinarith only [hM20, hMpos]
      have h3 : 2 * (2 * (M : ℝ)⁻¹) = 4 / (M : ℝ) := by field_simp; ring
      linarith
    have hneg : -((x - 0) ^ 2) / (2 * (M : ℝ)⁻¹) = -(x ^ 2 / (2 * (M : ℝ)⁻¹)) := by ring
    linarith
  calc ENNReal.ofReal (c₁ / Real.sqrt (M : ℝ))
      = ENNReal.ofReal (Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)) *
          ENNReal.ofReal ((a + ε) - (a - ε)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [c₁, ε]
        have hsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
        have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
        rw [Real.sq_sqrt hMpos.le]; ring
    _ = ENNReal.ofReal (Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)) *
          volume (Set.Icc (a - ε) (a + ε)) := by rw [Real.volume_Icc]
    _ = ∫⁻ _ in Set.Icc (a - ε) (a + ε),
          ENNReal.ofReal (Real.sqrt (M : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)) ∂volume := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Set.Icc (a - ε) (a + ε), gaussianPDF 0 h x ∂volume :=
        setLIntegral_mono' measurableSet_Icc hpdf_lb

/-- Uniform positive probability for planar BM on `[0, 1]` to reach `ball v (1/4)` while staying
inside `ball 0 6`, uniformly over all `‖v‖ ≤ 4`. -/
lemma prob_tube_hit_ball {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v : ℂ, ‖v‖ ≤ 4 →
      ENNReal.ofReal c₀ ≤
        (P.prod P) {f : Ω | ‖X f 1 - v‖ < 1 / 4 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖X f t‖ < 6} := by
  set K₄ : ℝ≥0∞ := ∫⁻ ω, (dyadicSum ω) ^ 4 ∂P
  have hK₄_lt : K₄ < ⊤ := lintegral_dyadicSum_pow4_lt_top hB
  set c₁ : ℝ := (16 * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)
  have hc₁_pos : 0 < c₁ := by positivity
  set C_osc : ℝ := (2 * (16 : ℝ≥0∞) ^ 4 * K₄).toReal
  have hC_osc_nn : 0 ≤ C_osc := ENNReal.toReal_nonneg
  have hC_osc_ne_top : 2 * (16 : ℝ≥0∞) ^ 4 * K₄ ≠ ⊤ := (ENNReal.mul_lt_top (by norm_num) hK₄_lt).ne
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * C_osc / (c₁ ^ 2))
  set M : ℕ := max 20 M₀
  have hM20 : 20 ≤ M := le_max_left 20 M₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set p_step : ℝ := c₁ ^ 2 / (M : ℝ) - C_osc / ((M : ℝ) ^ 2)
  have hp_step_pos : 0 < p_step := by
    have hM_gt : 2 * C_osc / (c₁ ^ 2) < (M : ℝ) := hM₀.trans_le (by exact_mod_cast le_max_right 20 M₀)
    rw [div_lt_iff₀ (sq_pos_of_pos hc₁_pos)] at hM_gt
    have hlt : C_osc / ((M : ℝ) ^ 2) < c₁ ^ 2 / (M : ℝ) := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hM_pos) hM_pos]
      nlinarith only [hM_gt, hC_osc_nn, hM_pos, sq_pos_of_pos hc₁_pos]
    dsimp only [p_step]; linarith
  refine ⟨p_step ^ M, pow_pos hp_step_pos M, fun v hv => ?_⟩
  set h : ℝ≥0 := (M : ℝ≥0)⁻¹
  have hh_ne : h ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hh_coe : (h : ℝ) = 1 / (M : ℝ) := by simp [h, one_div]
  set w : ℂ := v / (M : ℂ)
  set E₀ : Set Ω := StepEndLin M w ∩ StepOscLin M
  have hE₀_meas : MeasurableSet E₀ := by
    have hm1 : Measurable (fun g : Ω => |(X g (1 / (M : ℝ))).re - w.re|) :=
      continuous_abs.measurable.comp ((Complex.continuous_re.measurable.comp (measurable_X_eval _)).sub measurable_const)
    have hm2 : Measurable (fun g : Ω => |(X g (1 / (M : ℝ))).im - w.im|) :=
      continuous_abs.measurable.comp ((Complex.continuous_im.measurable.comp (measurable_X_eval _)).sub measurable_const)
    exact ((measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)).inter
      (measurableSet_forall_Icc_norm_le (by positivity))
  have hE₀_stop : stopMap2 h ⁻¹' E₀ = E₀ := by
    ext g
    simp only [E₀, StepEndLin, StepOscLin, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [X_stopMap2_of_le h g (by rw [hh_coe])]
    refine and_congr_right fun _ => forall_congr' fun u => imp_congr_right fun hu => ?_
    rw [X_stopMap2_of_le h g (by rw [hh_coe]; exact hu.2)]
  -- Lower bound on `StepEndLin M w`
  have hEnd_lb : ENNReal.ofReal (c₁ ^ 2 / (M : ℝ)) ≤ (P.prod P) (StepEndLin M w) := by
    set ε : ℝ := 1 / (32 * (M : ℝ))
    have hh_to : (1 / (M : ℝ)).toNNReal = h := by
      apply NNReal.eq; rw [Real.coe_toNNReal _ (by positivity)]; simp [h]
    have hprod : StepEndLin M w =
        ((fun x : F => x h) ⁻¹' Set.Icc (w.re - ε) (w.re + ε)) ×ˢ
        ((fun x : F => x h) ⁻¹' Set.Icc (w.im - ε) (w.im + ε)) := by
      ext ⟨f1, f2⟩
      simp only [StepEndLin, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_Icc, X,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add, hh_to, abs_le]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [hprod, Measure.prod_prod]
    have hlaw : P.map (fun x : F => x h) = gaussianReal 0 h := (hB.hasLaw_eval h).map_eq
    have h1 : P ((fun x : F => x h) ⁻¹' Set.Icc (w.re - ε) (w.re + ε)) =
        gaussianReal 0 h (Set.Icc (w.re - ε) (w.re + ε)) := by
      rw [← Measure.map_apply (ContinuousMap.measurable_eval h) measurableSet_Icc, hlaw]
    have h2 : P ((fun x : F => x h) ⁻¹' Set.Icc (w.im - ε) (w.im + ε)) =
        gaussianReal 0 h (Set.Icc (w.im - ε) (w.im + ε)) := by
      rw [← Measure.map_apply (ContinuousMap.measurable_eval h) measurableSet_Icc, hlaw]
    rw [h1, h2]
    have hw_norm : ‖w‖ ≤ 4 / (M : ℝ) := by
      dsimp only [w]; rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hv hM_pos.le
    have hlb1 := gaussianReal_Icc_lower_lin hM20 ((Complex.abs_re_le_norm w).trans hw_norm)
    have hlb2 := gaussianReal_Icc_lower_lin hM20 ((Complex.abs_im_le_norm w).trans hw_norm)
    calc ENNReal.ofReal (c₁ ^ 2 / (M : ℝ))
        = ENNReal.ofReal (c₁ / Real.sqrt (M : ℝ)) * ENNReal.ofReal (c₁ / Real.sqrt (M : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt hM_pos.le]
      _ ≤ _ := mul_le_mul' hlb1 hlb2
  -- Upper bound on `(StepOscLin M)ᶜ` via 4th-moment `dyadicSum`
  have hOsc_ub : (P.prod P) (StepOscLin M)ᶜ ≤ ENNReal.ofReal (C_osc / ((M : ℝ) ^ 2)) := by
    have hmp := measurePreserving_scaleMap2 hB hh_ne
    set t : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (M : ℝ) / 16)
    set S : Set Ω := ({ω : F | t ≤ dyadicSum ω} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {ω : F | t ≤ dyadicSum ω})
    have hSm : MeasurableSet S :=
      ((measurableSet_le measurable_const measurable_dyadicSum).prod MeasurableSet.univ).union
        (MeasurableSet.univ.prod (measurableSet_le measurable_const measurable_dyadicSum))
    have hae_sub : ∀ᵐ f ∂(P.prod P), f ∈ (StepOscLin M)ᶜ → scaleMap2 h f ∈ S := by
      have h0 := hB.eval_zero_ae_eq_zero
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
        Measure.quasiMeasurePreserving_snd.ae h0] with f hf1 hf2 hfnot
      simp only [StepOscLin, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hfnot
      rcases hfnot with ⟨u, ⟨hu0, huM⟩, hugt⟩
      set s : ℝ := (M : ℝ) * u
      have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hM_pos.le hu0, by
        dsimp only [s]; exact (le_div_iff₀' hM_pos).mp huM⟩
      have hXsc : ‖X (scaleMap2 h f) s‖ = Real.sqrt (M : ℝ) * ‖X f u‖ := by
        rw [X_scaleMap2 h f hs.1, hh_coe, show (1 / (M : ℝ)) * s = u by dsimp [s]; field_simp,
          norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), one_div, Real.sqrt_inv, inv_inv]
      have hgt : Real.sqrt (M : ℝ) / 8 < ‖X (scaleMap2 h f) s‖ := by
        rw [hXsc]; nlinarith [Real.sqrt_pos.mpr hM_pos]
      have hre_im := hgt.trans_le (complex_norm_le_abs_re_add_abs_im (X (scaleMap2 h f) s))
      have h01 : (scaleMap2 h f).1 0 = 0 := by simp [scaleMap2, scaleMap, hf1]
      have h02 : (scaleMap2 h f).2 0 = 0 := by simp [scaleMap2, scaleMap, hf2]
      have hre_eq : (X (scaleMap2 h f) s).re = (scaleMap2 h f).1 s.toNNReal := by simp [X]
      have him_eq : (X (scaleMap2 h f) s).im = (scaleMap2 h f).2 s.toNNReal := by simp [X]
      rw [hre_eq, him_eq] at hre_im
      have hor : Real.sqrt (M : ℝ) / 16 ≤ |(scaleMap2 h f).1 s.toNNReal| ∨
          Real.sqrt (M : ℝ) / 16 ≤ |(scaleMap2 h f).2 s.toNNReal| := by
        by_contra hboth; push Not at hboth; linarith
      rcases hor with h1 | h2
      · left
        refine ⟨?_, trivial⟩
        calc t ≤ ENNReal.ofReal |(scaleMap2 h f).1 s.toNNReal| := ENNReal.ofReal_le_ofReal h1
          _ = ‖(scaleMap2 h f).1 s.toNNReal‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
          _ ≤ dyadicSum (scaleMap2 h f).1 := enorm_le_dyadicSum _ h01 s hs
      · right
        refine ⟨trivial, ?_⟩
        calc t ≤ ENNReal.ofReal |(scaleMap2 h f).2 s.toNNReal| := ENNReal.ofReal_le_ofReal h2
          _ = ‖(scaleMap2 h f).2 s.toNNReal‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
          _ ≤ dyadicSum (scaleMap2 h f).2 := enorm_le_dyadicSum _ h02 s hs
    have hle_S : (P.prod P) (StepOscLin M)ᶜ ≤ (P.prod P) S := by
      have h1 : (P.prod P) (StepOscLin M)ᶜ ≤ (P.prod P) (scaleMap2 h ⁻¹' S) := measure_mono_ae hae_sub
      rwa [hmp.measure_preimage hSm.nullMeasurableSet] at h1
    have ht4 : t ^ 4 = ((M : ℝ≥0∞) ^ 2) / (16 : ℝ≥0∞) ^ 4 := by
      dsimp only [t]
      rw [← ENNReal.ofReal_pow (by positivity)]
      have h4 : (Real.sqrt (M : ℝ) / 16) ^ 4 = (M : ℝ) ^ 2 / (16 : ℝ) ^ 4 := by
        rw [div_pow]
        have : (Real.sqrt (M : ℝ)) ^ 4 = (M : ℝ) ^ 2 := by
          calc (Real.sqrt (M : ℝ)) ^ 4 = ((Real.sqrt (M : ℝ)) ^ 2) ^ 2 := by ring
            _ = (M : ℝ) ^ 2 := by rw [Real.sq_sqrt hM_pos.le]
        rw [this]
      rw [h4, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hM_pos.le,
        ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have h1d : P {ω : F | t ≤ dyadicSum ω} ≤ (16 : ℝ≥0∞) ^ 4 * K₄ / ((M : ℝ≥0∞) ^ 2) := by
      have hsub : {ω : F | t ≤ dyadicSum ω} ⊆ {ω : F | t ^ 4 ≤ (dyadicSum ω) ^ 4} :=
        fun ω (hω : t ≤ dyadicSum ω) => show t ^ 4 ≤ (dyadicSum ω) ^ 4 from pow_le_pow_left' hω 4
      have hmark := mul_meas_ge_le_lintegral₀ (μ := P) (measurable_dyadicSum.pow_const 4).aemeasurable (t ^ 4)
      have ht4_ne0 : t ^ 4 ≠ 0 := by
        rw [ht4]; exact ENNReal.div_ne_zero.mpr ⟨pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)), by norm_num⟩
      have ht4_ne_top : t ^ 4 ≠ ⊤ := by
        rw [ht4]; exact ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top M)) (by norm_num)
      have hdiv : P {ω : F | t ^ 4 ≤ (dyadicSum ω) ^ 4} ≤ K₄ / (t ^ 4) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl ht4_ne0) (Or.inl ht4_ne_top), mul_comm]; exact hmark
      refine (measure_mono hsub).trans (hdiv.trans ?_)
      rw [ht4, ENNReal.div_eq_inv_mul, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      ring_nf; exact le_rfl
    calc (P.prod P) (StepOscLin M)ᶜ
        ≤ (P.prod P) S := hle_S
      _ ≤ P {ω : F | t ≤ dyadicSum ω} + P {ω : F | t ≤ dyadicSum ω} := by
          refine (measure_union_le _ _).trans_eq ?_
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
      _ ≤ (16 : ℝ≥0∞) ^ 4 * K₄ / ((M : ℝ≥0∞) ^ 2) + (16 : ℝ≥0∞) ^ 4 * K₄ / ((M : ℝ≥0∞) ^ 2) := by
          exact add_le_add h1d h1d
      _ = ENNReal.ofReal (C_osc / ((M : ℝ) ^ 2)) := by
          rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hM_pos), ENNReal.ofReal_toReal hC_osc_ne_top,
            ENNReal.ofReal_pow hM_pos.le, ENNReal.ofReal_natCast,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
          ring
  have hE₀_lb : ENNReal.ofReal p_step ≤ (P.prod P) E₀ := by
    have hcov : StepEndLin M w ⊆ E₀ ∪ (StepOscLin M)ᶜ := fun g hg => by
      by_cases ho : g ∈ StepOscLin M
      · exact Or.inl ⟨hg, ho⟩
      · exact Or.inr ho
    have hle : (P.prod P) (StepEndLin M w) ≤ (P.prod P) E₀ + (P.prod P) (StepOscLin M)ᶜ :=
      (measure_mono hcov).trans (measure_union_le _ _)
    have hsum : ENNReal.ofReal p_step + ENNReal.ofReal (C_osc / ((M : ℝ) ^ 2)) ≤
        (P.prod P) E₀ + ENNReal.ofReal (C_osc / ((M : ℝ) ^ 2)) := by
      rw [← ENNReal.ofReal_add hp_step_pos.le (by positivity)]
      have heq : p_step + C_osc / ((M : ℝ) ^ 2) = c₁ ^ 2 / (M : ℝ) := by dsimp [p_step]; ring
      rw [heq]
      exact hEnd_lb.trans (hle.trans (add_le_add le_rfl hOsc_ub))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum
  set Big : Set Ω := ⋂ j ∈ Finset.range M, shiftMap2 ((j : ℝ≥0) * h) ⁻¹' E₀
  have hBig_lb : ENNReal.ofReal (p_step ^ M) ≤ (P.prod P) Big := by
    rw [measure_iInter_steps hB h (fun _ => E₀) (fun _ => hE₀_meas) (fun _ => hE₀_stop) M,
      Finset.prod_const, Finset.card_range, ENNReal.ofReal_pow hp_step_pos.le]
    exact pow_le_pow_left' hE₀_lb M
  have hae_Big : ∀ᵐ g ∂(P.prod P), g ∈ Big →
      ‖X g 1 - v‖ < 1 / 4 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖X g t‖ < 6 := by
    filter_upwards [ae_X_zero hB] with g hX0 hBig
    have hgrid : ∀ k ≤ M,
        |(X g ((k : ℝ) / (M : ℝ)) - (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v).re| ≤ (k : ℝ) / (32 * (M : ℝ)) ∧
        |(X g ((k : ℝ) / (M : ℝ)) - (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v).im| ≤ (k : ℝ) / (32 * (M : ℝ)) := by
      intro k hk
      induction k with
      | zero => simp [hX0]
      | succ k ih =>
        have hklt : k < M := Nat.lt_of_succ_le hk
        obtain ⟨ih1, ih2⟩ := ih hklt.le
        have hmem := (Set.mem_iInter.mp (Set.mem_iInter.mp hBig k) (Finset.mem_range.mpr hklt)).1
        have hstep : X (shiftMap2 ((k : ℝ≥0) * h) g) (1 / (M : ℝ)) =
            X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ)) := by
          rw [X_shiftMap2 ((k : ℝ≥0) * h) g (by positivity)]
          have h1 : (((k : ℝ≥0) * h : ℝ≥0) : ℝ) = (k : ℝ) / (M : ℝ) := by simp [h, div_eq_mul_inv]
          have h2 : (k : ℝ) / (M : ℝ) + 1 / (M : ℝ) = ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by push_cast; ring
          rw [h1, h2]
        rw [StepEndLin, Set.mem_ofPred_eq, hstep] at hmem
        have hsplit : X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - ((((k + 1 : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * v =
            (X g ((k : ℝ) / (M : ℝ)) - (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v) +
            ((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - w) := by
          dsimp only [w]; push_cast; field_simp [hM_pos.ne']; ring
        have hre_w : ((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - w).re =
            (X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))).re - w.re := Complex.sub_re _ _
        have him_w : ((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - w).im =
            (X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))).im - w.im := Complex.sub_im _ _
        constructor
        · rw [hsplit, Complex.add_re]
          calc _ ≤ |(X g ((k : ℝ) / (M : ℝ)) - (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v).re| +
              |((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - w).re| := abs_add_le _ _
            _ ≤ (k : ℝ) / (32 * (M : ℝ)) + 1 / (32 * (M : ℝ)) := by
                rw [hre_w]; exact add_le_add ih1 hmem.1
            _ = ((k + 1 : ℕ) : ℝ) / (32 * (M : ℝ)) := by push_cast; ring
        · rw [hsplit, Complex.add_im]
          calc _ ≤ |(X g ((k : ℝ) / (M : ℝ)) - (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v).im| +
              |((X g (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - X g ((k : ℝ) / (M : ℝ))) - w).im| := abs_add_le _ _
            _ ≤ (k : ℝ) / (32 * (M : ℝ)) + 1 / (32 * (M : ℝ)) := by
                rw [him_w]; exact add_le_add ih2 hmem.2
            _ = ((k + 1 : ℕ) : ℝ) / (32 * (M : ℝ)) := by push_cast; ring
    constructor
    · obtain ⟨h1, h2⟩ := hgrid M le_rfl
      rw [div_self hM_pos.ne', Complex.ofReal_one, one_mul] at h1 h2
      have hdiv : (M : ℝ) / (32 * (M : ℝ)) = 1 / 32 := by field_simp [hM_pos.ne']
      rw [hdiv] at h1 h2
      linarith [complex_norm_le_abs_re_add_abs_im (X g 1 - v)]
    · intro t ⟨ht0, ht1⟩
      set k : ℕ := min (M - 1) ⌊(M : ℝ) * t⌋₊
      have hklt : k < M := by omega
      have hkt1 : (k : ℝ) / (M : ℝ) ≤ t := by
        rw [div_le_iff₀ hM_pos]
        have : (k : ℝ) ≤ (⌊(M : ℝ) * t⌋₊ : ℝ) := by exact_mod_cast min_le_right (M - 1) _
        linarith [Nat.floor_le (mul_nonneg hM_pos.le ht0)]
      have hkt2 : t - (k : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
        by_cases hfl : ⌊(M : ℝ) * t⌋₊ < M - 1
        · have hk_eq : k = ⌊(M : ℝ) * t⌋₊ := Nat.min_eq_right (by omega)
          rw [hk_eq]
          have hlt := Nat.lt_floor_add_one ((M : ℝ) * t)
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hM_pos]; linarith
        · have hk_eq : k = M - 1 := Nat.min_eq_left (by omega)
          have hk1 : 1 + (k : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : 1 + k = M)
          rw [sub_le_iff_le_add, ← add_div, hk1, div_self hM_pos.ne']; exact ht1
      have hosc := (Set.mem_iInter.mp (Set.mem_iInter.mp hBig k) (Finset.mem_range.mpr hklt)).2
        (t - (k : ℝ) / (M : ℝ)) ⟨by linarith, hkt2⟩
      rw [X_shiftMap2 ((k : ℝ≥0) * h) g (by linarith)] at hosc
      have hkh : (((k : ℝ≥0) * h : ℝ≥0) : ℝ) = (k : ℝ) / (M : ℝ) := by simp [h, div_eq_mul_inv]
      rw [hkh, add_sub_cancel] at hosc
      obtain ⟨h1, h2⟩ := hgrid k hklt.le
      have hkm : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hklt.le)
      have hdiv : (k : ℝ) / (32 * (M : ℝ)) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hklt.le
        linarith
      have hgk : ‖X g ((k : ℝ) / (M : ℝ)) - (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v‖ ≤ 1 / 16 := by
        linarith [complex_norm_le_abs_re_add_abs_im (X g ((k : ℝ) / (M : ℝ)) - (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v)]
      have hv_sc : ‖(((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v‖ ≤ 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [norm_nonneg v]
      have htri1 : ‖X g ((k : ℝ) / (M : ℝ))‖ ≤ 4 + 1 / 16 := by
        calc ‖X g ((k : ℝ) / (M : ℝ))‖
            = ‖(X g ((k : ℝ) / (M : ℝ)) - (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v) +
                (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v‖ := by ring_nf
          _ ≤ ‖X g ((k : ℝ) / (M : ℝ)) - (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v‖ +
                ‖(((k : ℝ) / (M : ℝ) : ℝ) : ℂ) * v‖ := norm_add_le _ _
          _ ≤ 1 / 16 + 4 := add_le_add hgk hv_sc
          _ = 4 + 1 / 16 := by ring
      have htri2 : ‖X g t‖ ≤ ‖X g t - X g ((k : ℝ) / (M : ℝ))‖ + ‖X g ((k : ℝ) / (M : ℝ))‖ := by
        calc ‖X g t‖ = ‖(X g t - X g ((k : ℝ) / (M : ℝ))) + X g ((k : ℝ) / (M : ℝ))‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
  exact hBig_lb.trans (measure_mono_ae hae_Big)

/-! ### General countable discrete-time Strong Markov identity -/

lemma strongMarkov_single {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (t₀ : ℝ≥0)
    {A : Set Ω} (hAm : MeasurableSet A) (hAstop : stopMap2 t₀ ⁻¹' A = A)
    {H : Set (Ω × Ω)} (hHm : MeasurableSet H) :
    (P.prod P) (A ∩ {f : Ω | (stopMap2 t₀ f, shiftMap2 t₀ f) ∈ H}) =
      ∫⁻ f in A, (P.prod P) {g : Ω | (stopMap2 t₀ f, g) ∈ H} ∂(P.prod P) := by
  let μ := P.prod P
  let Φ : Ω → Ω × Ω := fun f => (stopMap2 t₀ f, shiftMap2 t₀ f)
  have hmΦ : Measurable Φ := (measurable_stopMap2 t₀).prodMk (measurable_shiftMap2 t₀)
  have hpre : A ∩ {f : Ω | (stopMap2 t₀ f, shiftMap2 t₀ f) ∈ H} = Φ ⁻¹' ((A ×ˢ Set.univ) ∩ H) := by
    ext f
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Φ, Set.mem_prod,
      Set.mem_univ, and_true]
    have hmem : stopMap2 t₀ f ∈ A ↔ f ∈ A := by
      rw [← Set.mem_preimage (f := stopMap2 t₀), hAstop]
    rw [hmem]
  have : IsProbabilityMeasure (μ.map (stopMap2 t₀)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stopMap2 t₀).aemeasurable).mpr inferInstance
  have hmS : MeasurableSet ((A ×ˢ Set.univ) ∩ H) := (hAm.prod MeasurableSet.univ).inter hHm
  rw [hpre, ← Measure.map_apply hmΦ hmS, map_stopMap2_shiftMap2 hB t₀, Measure.prod_apply hmS]
  have hsec : ∀ x : Ω, (P.prod P) (Prod.mk x ⁻¹' ((A ×ˢ Set.univ) ∩ H)) =
      Set.indicator A (fun y : Ω => (P.prod P) {g : Ω | (y, g) ∈ H}) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      congr 1; ext g; simp [hx]
    · rw [Set.indicator_of_notMem hx]
      have hemp : Prod.mk x ⁻¹' ((A ×ˢ Set.univ) ∩ H) = ∅ := by
        ext g
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, _⟩; exact hx h1
      rw [hemp, measure_empty]
  change (∫⁻ x, (P.prod P) (Prod.mk x ⁻¹' ((A ×ˢ Set.univ) ∩ H)) ∂(μ.map (stopMap2 t₀))) = _
  simp_rw [hsec]
  have hm_ind : Measurable (Set.indicator A (fun y : Ω => μ {g : Ω | (y, g) ∈ H})) :=
    (measurable_measure_prodMk_left hHm).indicator hAm
  rw [lintegral_map hm_ind (measurable_stopMap2 t₀)]
  rw [← lintegral_indicator hAm]
  congr 1; ext f
  by_cases hf : f ∈ A
  · have hfs : stopMap2 t₀ f ∈ A := by rwa [← Set.mem_preimage (f := stopMap2 t₀), hAstop]
    rw [Set.indicator_of_mem hfs, Set.indicator_of_mem hf]
  · have hfs : stopMap2 t₀ f ∉ A := by rwa [← Set.mem_preimage (f := stopMap2 t₀), hAstop]
    rw [Set.indicator_of_notMem hfs, Set.indicator_of_notMem hf]

lemma strongMarkov_nat_stop {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (t : ℕ → ℝ≥0) (A : ℕ → Set Ω)
    (hAm : ∀ k, MeasurableSet (A k))
    (hAstop : ∀ k, stopMap2 (t k) ⁻¹' A k = A k)
    (hAdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (H : ℕ → Set (Ω × Ω)) (hHm : ∀ k, MeasurableSet (H k)) :
    (P.prod P) (⋃ k : ℕ, A k ∩ {f : Ω | (stopMap2 (t k) f, shiftMap2 (t k) f) ∈ H k}) =
      ∑' k : ℕ, ∫⁻ f in A k, (P.prod P) {g : Ω | (stopMap2 (t k) f, g) ∈ H k} ∂(P.prod P) := by
  have hdisj : Pairwise fun i j =>
      Disjoint (A i ∩ {f : Ω | (stopMap2 (t i) f, shiftMap2 (t i) f) ∈ H i})
               (A j ∩ {f : Ω | (stopMap2 (t j) f, shiftMap2 (t j) f) ∈ H j}) := fun i j hij =>
    (hAdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ k, MeasurableSet (A k ∩ {f : Ω | (stopMap2 (t k) f, shiftMap2 (t k) f) ∈ H k}) :=
    fun k => (hAm k).inter ((hHm k).preimage ((measurable_stopMap2 (t k)).prodMk (measurable_shiftMap2 (t k))))
  rw [measure_iUnion hdisj hmeas]
  congr 1; ext k
  exact strongMarkov_single hB (t k) (hAm k) (hAstop k) (hHm k)


lemma measurableSet_forall_Icc_norm_add_le (a : ℂ) {t r : ℝ} (ht : 0 < t) :
    MeasurableSet {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖a + X f s‖ ≤ r} := by
  have heq : {f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖a + X f s‖ ≤ r} =
      ⋂ q : ℚ, ⋂ (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t), {f : Ω | ‖a + X f (q : ℝ)‖ ≤ r} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hf q hq; exact hf q hq
    · intro hf s hs
      exact le_on_Icc_of_rat (continuous_norm.comp (continuous_const.add (continuous_X f)))
        ht (fun q h0 h1 => hf q ⟨h0, h1⟩) s hs
  rw [heq]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_const.add (measurable_X_eval q)).norm measurable_const

lemma measurableSet_exists_Icc_norm_add_ge (a : ℂ) {t r : ℝ} (ht : 0 < t) :
    MeasurableSet {f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) t, r ≤ ‖a + X f s‖} := by
  have heq : {f : Ω | ∃ s ∈ Set.Icc (0 : ℝ) t, r ≤ ‖a + X f s‖} =
      ⋂ n : ℕ, ({f : Ω | ∀ s ∈ Set.Icc (0 : ℝ) t, ‖a + X f s‖ ≤ r - 1 / ((n : ℝ) + 1)})ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_le]
    constructor
    · rintro ⟨s, hs, hsr⟩ n
      exact ⟨s, hs, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    · intro h
      have hcomp : IsCompact ((fun s => ‖a + X f s‖) '' Set.Icc (0 : ℝ) t) :=
        isCompact_Icc.image (continuous_norm.comp (continuous_const.add (continuous_X f)))
      have hne : ((fun s => ‖a + X f s‖) '' Set.Icc (0 : ℝ) t).Nonempty :=
        ⟨‖a + X f 0‖, 0, ⟨le_rfl, ht.le⟩, rfl⟩
      obtain ⟨y, ⟨s, hs, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
      refine ⟨s, hs, ?_⟩
      by_contra hlt; push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨s', hs', hs'gt⟩ := h n
      have hle : ‖a + X f s'‖ ≤ ‖a + X f s‖ := hmax ⟨s', hs', rfl⟩
      linarith
  rw [heq]
  exact MeasurableSet.iInter fun n => (measurableSet_forall_Icc_norm_add_le a ht).compl

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsRotationalTube
