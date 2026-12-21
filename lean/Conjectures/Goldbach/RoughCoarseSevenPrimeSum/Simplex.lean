import Conjectures.Goldbach.RoughCoarseSevenPrimeSum.ChebCert

namespace RoughCoarseSeven

open MeasureTheory Finset
open scoped Classical

def stdSimplex (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ s}

lemma stdSimplex_compact (d : ℕ) (s : ℝ) : IsCompact (stdSimplex d s) := by
  have hsub : stdSimplex d s ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) s) := by
    intro u hu i _
    exact ⟨hu.1 i, (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2⟩
  have hclosed : IsClosed (stdSimplex d s) := by
    change IsClosed ({u : Fin d → ℝ | ∀ i, 0 ≤ u i} ∩ {u : Fin d → ℝ | (∑ i, u i) ≤ s})
    refine IsClosed.inter ?_ (isClosed_le (by fun_prop) continuous_const)
    have : {u : Fin d → ℝ | ∀ i, 0 ≤ u i} = ⋂ i : Fin d, {u | 0 ≤ u i} := by ext u; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma stdSimplex_measurable (d : ℕ) (s : ℝ) : MeasurableSet (stdSimplex d s) :=
  (stdSimplex_compact d s).isClosed.measurableSet

noncomputable def simplexIntegrand {d : ℕ} (f : ℝ → ℝ) (s : ℝ) (u : Fin d → ℝ) : ℝ :=
  (∏ i : Fin d, f (u i)) * f (s - ∑ i : Fin d, u i)

lemma simplexIntegrand_continuous {d : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    Continuous (simplexIntegrand (d := d) f s) := by
  unfold simplexIntegrand
  fun_prop

/-- Inductively compute the simplex integral of a continuous function via 1D convolution. -/
theorem setIntegral_stdSimplex_evalFact (d : ℕ) (cs : List ℤ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in stdSimplex d s, simplexIntegrand (evalFact 0 cs) s u =
      evalFact d (convPowList (d + 1) cs) s := by
  induction d generalizing s with
  | zero =>
    have hset : stdSimplex 0 s = Set.univ := by
      ext u; simp [stdSimplex, hs]
    rw [hset, Measure.restrict_univ]
    have hfn : simplexIntegrand (d := 0) (evalFact 0 cs) s = fun _ => evalFact 0 cs s := by
      ext u; simp [simplexIntegrand]
    rw [hfn, integral_const]
    have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))).toReal = 1 := by
      have : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ => Set.univ) := by ext; simp
      rw [this, volume_pi_pi]; simp
    simp [Measure.real, hvol, convPowList]
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let S : Set (ℝ × (Fin d → ℝ)) :=
      {p | p.1 ∈ Set.Icc (0 : ℝ) s ∧ p.2 ∈ stdSimplex d (s - p.1)}
    have hpre : e ⁻¹' S = stdSimplex (d + 1) s := by
      ext u
      simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_Icc, stdSimplex, e,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.succAbove_zero]
      constructor
      · rintro ⟨⟨h0, _⟩, h2, h3⟩
        refine ⟨fun i => Fin.cases h0 h2 i, ?_⟩
        rw [Fin.sum_univ_succ]
        have h3' : (∑ i : Fin d, u i.succ) ≤ s - u 0 := h3
        linarith
      · rintro ⟨h1, h2⟩
        have h0 : 0 ≤ u 0 := h1 0
        have hrest : ∀ i : Fin d, 0 ≤ u i.succ := fun i => h1 i.succ
        have hsum_nn : 0 ≤ ∑ i : Fin d, u i.succ := Finset.sum_nonneg fun i _ => hrest i
        have h2' : u 0 + ∑ i : Fin d, u i.succ ≤ s := by
          rw [← Fin.sum_univ_succ]; exact h2
        have hu0 : u 0 ≤ s := le_trans (le_add_of_nonneg_right hsum_nn) h2'
        exact ⟨⟨h0, hu0⟩, hrest,
          by change (∑ i : Fin d, u i.succ) ≤ s - u 0; linarith only [h2']⟩
    let G : ℝ × (Fin d → ℝ) → ℝ := fun p =>
      evalFact 0 cs p.1 * simplexIntegrand (evalFact 0 cs) (s - p.1) p.2
    have hGeq : (fun u : Fin (d + 1) → ℝ => G (e u)) =
        simplexIntegrand (evalFact 0 cs) s := by
      ext u
      change evalFact 0 cs (u 0) * ((∏ i : Fin d, evalFact 0 cs (u i.succ)) *
          evalFact 0 cs (s - u 0 - ∑ i : Fin d, u i.succ)) =
        (∏ i : Fin (d + 1), evalFact 0 cs (u i)) *
          evalFact 0 cs (s - ∑ i : Fin (d + 1), u i)
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, sub_sub]
      ring
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {p : ℝ × (Fin d → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ s} :=
        (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst continuous_const)
      have h2 : IsClosed {p : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ p.2 i} := by
        have : {p : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ p.2 i} = ⋂ i : Fin d, {p | 0 ≤ p.2 i} := by
          ext p; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
      have h3 : IsClosed {p : ℝ × (Fin d → ℝ) | (∑ i : Fin d, p.2 i) ≤ s - p.1} :=
        isClosed_le (by fun_prop) (continuous_const.sub continuous_fst)
      have hSeq : S = ({p | 0 ≤ p.1 ∧ p.1 ≤ s} ∩ {p | ∀ i, 0 ≤ p.2 i}) ∩
          {p | (∑ i, p.2 i) ≤ s - p.1} := by
        ext p; simp [S, stdSimplex, and_assoc]
      rw [hSeq]
      exact (h1.inter h2).inter h3
    have hS_meas : MeasurableSet S := hS_closed.measurableSet
    have hS_comp : IsCompact S := by
      have hsub : S ⊆ Set.Icc (0 : ℝ) s ×ˢ Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) s) := by
        intro p hp
        refine ⟨hp.1, fun i _ => ?_⟩
        exact ⟨hp.2.1 i, (Finset.single_le_sum (fun j _ => hp.2.1 j) (Finset.mem_univ i)).trans
          (by linarith [hp.1.1, hp.2.2])⟩
      exact (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset hS_closed hsub
    have hG_cont : Continuous G := by
      have hEF := evalFact_continuous 0 cs
      unfold G simplexIntegrand
      fun_prop
    have hG_int : Integrable (S.indicator G) (volume.prod volume) :=
      (hG_cont.continuousOn.integrableOn_compact hS_comp).integrable_indicator hS_meas
    calc
      ∫ u in stdSimplex (d + 1) s, simplexIntegrand (evalFact 0 cs) s u
          = ∫ u in e ⁻¹' S, G (e u) := by rw [hpre, hGeq]
      _ = ∫ p in S, G p ∂(volume.prod volume) :=
          hmp.setIntegral_preimage_emb e.measurableEmbedding G S
      _ = ∫ p, S.indicator G p ∂(volume.prod volume) := (integral_indicator hS_meas).symm
      _ = ∫ x, ∫ v, S.indicator G (x, v) := integral_prod _ hG_int
      _ = ∫ x in Set.Icc (0 : ℝ) s, ∫ v in stdSimplex d (s - x), G (x, v) := by
          rw [← integral_indicator measurableSet_Icc]
          congr 1; ext x
          by_cases hx : x ∈ Set.Icc (0 : ℝ) s
          · rw [Set.indicator_of_mem hx, ← integral_indicator (stdSimplex_measurable d (s - x))]
            congr 1; ext v
            by_cases hv : v ∈ stdSimplex d (s - x)
            · rw [Set.indicator_of_mem (show (x, v) ∈ S from ⟨hx, hv⟩), Set.indicator_of_mem hv]
            · rw [Set.indicator_of_notMem (show (x, v) ∉ S from fun h => hv h.2), Set.indicator_of_notMem hv]
          · rw [Set.indicator_of_notMem hx]
            have hz : (fun v => S.indicator G (x, v)) = fun _ => 0 := by
              ext v; exact Set.indicator_of_notMem (show (x, v) ∉ S from fun h => hx h.1) G
            rw [hz, integral_zero]
      _ = ∫ x in Set.Icc (0 : ℝ) s,
            evalFact 0 cs x * evalFact d (convPowList (d + 1) cs) (s - x) := by
          refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
          change ∫ v in stdSimplex d (s - x),
            evalFact 0 cs x * simplexIntegrand (evalFact 0 cs) (s - x) v = _
          rw [integral_const_mul, ih (sub_nonneg.mpr hx.2)]
      _ = ∫ x in (0 : ℝ)..s,
            evalFact 0 cs x * evalFact d (convPowList (d + 1) cs) (s - x) := by
          rw [intervalIntegral.integral_of_le hs, MeasureTheory.integral_Icc_eq_integral_Ioc]
      _ = evalFact (d + 1) (polyMul cs (convPowList (d + 1) cs)) s :=
          integral_evalFact_mul d cs (convPowList (d + 1) cs) s
      _ = evalFact (d + 1) (convPowList (d + 2) cs) s := rfl

def shiftedSimplex7 : Set (Fin 6 → ℝ) :=
  {t | (∀ i : Fin 6, (9 : ℝ) / 100 ≤ t i) ∧ (9 : ℝ) / 100 ≤ 1 - ∑ i : Fin 6, t i}

lemma shiftedSimplex7_compact : IsCompact shiftedSimplex7 := by
  have hsub : shiftedSimplex7 ⊆ Set.pi Set.univ (fun _ => Set.Icc ((9 : ℝ) / 100) 1) := by
    intro t ht i _
    refine ⟨ht.1 i, ?_⟩
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, t j :=
      Finset.sum_nonneg fun j _ => le_trans (by norm_num) (ht.1 j)
    have hsum : ∑ j : Fin 6, t j = t i + ∑ j ∈ Finset.univ.erase i, t j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    linarith [ht.2]
  have hclosed : IsClosed shiftedSimplex7 := by
    change IsClosed ({t : Fin 6 → ℝ | ∀ i, (9 : ℝ) / 100 ≤ t i} ∩
      {t : Fin 6 → ℝ | (9 : ℝ) / 100 ≤ 1 - ∑ i, t i})
    refine IsClosed.inter ?_ (isClosed_le continuous_const (by fun_prop))
    have : {t : Fin 6 → ℝ | ∀ i, (9 : ℝ) / 100 ≤ t i} = ⋂ i : Fin 6, {t | (9 : ℝ) / 100 ≤ t i} := by
      ext t; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

noncomputable def density7 (t : Fin 6 → ℝ) : ℝ :=
  (∏ i : Fin 6, 1 / t i) * (1 / (1 - ∑ i : Fin 6, t i))

lemma density7_continuousOn : ContinuousOn density7 shiftedSimplex7 := by
  unfold density7
  have hprod : ContinuousOn (fun t : Fin 6 → ℝ => ∏ i : Fin 6, 1 / t i) shiftedSimplex7 := by
    refine Finset.prod_induction (s := Finset.univ) (f := fun i : Fin 6 => fun t : Fin 6 → ℝ => 1 / t i)
      (p := fun F => ContinuousOn F shiftedSimplex7) (fun _ _ ha hb => ha.mul hb) continuousOn_const ?_
    intro i _
    exact continuousOn_const.div (continuous_apply i).continuousOn
      (fun t ht => by linarith [ht.1 i])
  refine hprod.mul ?_
  have hsum_cont : Continuous (fun t : Fin 6 → ℝ => 1 - ∑ i : Fin 6, t i) := by fun_prop
  exact continuousOn_const.div hsum_cont.continuousOn
    (fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9 / 100) ht.2))

lemma density7_measurable : Measurable density7 := by
  unfold density7
  fun_prop

lemma density7_integrableOn : IntegrableOn density7 shiftedSimplex7 volume :=
  density7_continuousOn.integrableOn_compact shiftedSimplex7_compact

/-- Shift by 9/100, scale by 37/100, and bound by the degree-11 polynomial certificate. -/
theorem setIntegral_shiftedSimplex7_le :
    ∫ t in shiftedSimplex7, density7 t ≤
      (37 / 100 : ℝ) ^ 6 * ((100 / (den : ℝ)) ^ 7 * evalFact 6 cs7 1) := by
  let a : ℝ := 9 / 100
  let L : ℝ := 37 / 100
  have hL : 0 < L := by norm_num [L]
  let φ : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun u i => a + L * u i
  have hmem_phi (u : Fin 6 → ℝ) (hu : u ∈ stdSimplex 6 1) : φ u ∈ shiftedSimplex7 := by
    refine ⟨fun i => by simp only [φ]; linarith [hu.1 i, hL], ?_⟩
    have hsum : ∑ i : Fin 6, φ u i = 6 * a + L * ∑ i : Fin 6, u i := by
      simp [φ, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    norm_num [a, L] at hu ⊢
    linarith [hu.2]
  have hcov : ∫ t in shiftedSimplex7, density7 t =
      L ^ 6 * ∫ u in stdSimplex 6 1, density7 (φ u) := by
    have hshift : ∫ t in shiftedSimplex7, density7 t =
        ∫ v in (fun v => v + (fun _ => a)) ⁻¹' shiftedSimplex7, density7 (v + (fun _ => a)) := by
      have hmp := measurePreserving_add_right (volume : Measure (Fin 6 → ℝ)) (fun _ => a)
      exact (hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (fun _ => a))
        density7 shiftedSimplex7).symm
    let S0 : Set (Fin 6 → ℝ) := (fun v => v + (fun _ => a)) ⁻¹' shiftedSimplex7
    let sc : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) := L • LinearMap.id
    have hdet : LinearMap.det sc = L ^ 6 := by
      simp [sc, LinearMap.det_smul, Fintype.card_fin]
    have hmap : Measure.map sc volume = ENNReal.ofReal ((L ^ 6)⁻¹) • volume := by
      rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; positivity),
        hdet, abs_inv, abs_of_pos (pow_pos hL 6)]
    have hpre : sc ⁻¹' S0 = stdSimplex 6 1 := by
      ext u
      simp only [Set.mem_preimage, S0, shiftedSimplex7, Set.mem_setOf_eq, sc,
        LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        stdSimplex]
      have hsum_eq : ∑ i : Fin 6, (L * u i + a) = L * (∑ i : Fin 6, u i) + 6 * a := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => nonneg_of_mul_nonneg_right
          (by have hi : a ≤ L * u i + a := h1 i; linarith only [hi]) hL, ?_⟩
        have ha : a = 9 / 100 := rfl
        have hLv : L = 37 / 100 := rfl
        rw [ha, hLv] at h2; linarith
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => by
          have := mul_nonneg hL.le (h1 i)
          change a ≤ L * u i + a
          linarith only [this], ?_⟩
        have ha : a = 9 / 100 := rfl
        have hLv : L = 37 / 100 := rfl
        rw [ha, hLv]; linarith
    have hsc_emb : MeasurableEmbedding sc := by
      let eq : (Fin 6 → ℝ) ≃ᵐ (Fin 6 → ℝ) :=
        { toFun := sc
          invFun := fun v => L⁻¹ • v
          left_inv := fun u => by ext i; change L⁻¹ * (L * u i) = u i; field_simp [hL.ne']
          right_inv := fun v => by ext i; change L * (L⁻¹ * v i) = v i; field_simp [hL.ne']
          measurable_toFun := sc.continuous_of_finiteDimensional.measurable
          measurable_invFun := measurable_id.const_smul L⁻¹ }
      exact eq.measurableEmbedding
    have hsmul : ∫ v in S0, density7 (v + (fun _ => a)) =
        L ^ 6 * ∫ u in stdSimplex 6 1, density7 (φ u) := by
      have hS0_meas : MeasurableSet S0 := by
        have : S0 = sc '' stdSimplex 6 1 := by
          ext v; constructor
          · intro hv
            have hsc_v : sc (L⁻¹ • v) = v := by ext i; change L * (L⁻¹ * v i) = v i; field_simp [hL.ne']
            refine ⟨L⁻¹ • v, ?_, hsc_v⟩
            have hmem : L⁻¹ • v ∈ sc ⁻¹' S0 := by
              rw [Set.mem_preimage, hsc_v]; exact hv
            rwa [hpre] at hmem
          · rintro ⟨u, hu, rfl⟩
            have hmem : u ∈ sc ⁻¹' S0 := hpre.symm ▸ hu
            exact hmem
        rw [this]
        exact hsc_emb.measurableSet_image.mpr (stdSimplex_measurable 6 1)
      have hf_meas : Measurable (fun v : Fin 6 → ℝ => density7 (v + (fun _ => a))) :=
        density7_measurable.comp (by fun_prop)
      have h1 : ∫ v in S0, density7 (v + (fun _ => a)) ∂(Measure.map sc volume) =
          ∫ u in sc ⁻¹' S0, density7 (sc u + (fun _ => a)) :=
        setIntegral_map hS0_meas hf_meas.aestronglyMeasurable
          sc.continuous_of_finiteDimensional.measurable.aemeasurable
      rw [hmap, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul, hpre] at h1
      have hfn : (fun u => density7 (sc u + (fun _ => a))) = fun u => density7 (φ u) := by
        ext u; congr 1; ext i; simp [sc, φ, add_comm]
      rw [hfn] at h1
      have hLp : L ^ 6 ≠ 0 := pow_ne_zero 6 hL.ne'
      calc
        ∫ v in S0, density7 (v + (fun _ => a))
            = L ^ 6 * ((L ^ 6)⁻¹ * ∫ v in S0, density7 (v + (fun _ => a))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hLp, one_mul]
        _ = L ^ 6 * ∫ u in stdSimplex 6 1, density7 (φ u) := by rw [h1]
    rw [hshift, hsmul]
  rw [hcov]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hL.le 6)
  have h1 : ∫ u in stdSimplex 6 1, density7 (φ u) ≤
      ∫ u in stdSimplex 6 1, simplexIntegrand polyQ 1 u := by
    have hcont1 : ContinuousOn (fun u => density7 (φ u)) (stdSimplex 6 1) := by
      refine density7_continuousOn.comp ?_ hmem_phi
      exact continuousOn_pi.mpr fun i => (continuous_const.add (continuous_const.mul (continuous_apply i))).continuousOn
    refine setIntegral_mono_on (hcont1.integrableOn_compact (stdSimplex_compact 6 1))
      ((simplexIntegrand_continuous polyQ_continuous 1).continuousOn.integrableOn_compact (stdSimplex_compact 6 1))
      (stdSimplex_measurable 6 1) fun u hu => ?_
    have hui_le : ∀ i : Fin 6, u i ≤ 1 := fun i =>
      (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2
    have hlast0 : 0 ≤ 1 - ∑ i : Fin 6, u i := sub_nonneg.mpr hu.2
    have hlast1 : 1 - ∑ i : Fin 6, u i ≤ 1 := by
      have : 0 ≤ ∑ i : Fin 6, u i := Finset.sum_nonneg fun i _ => hu.1 i
      linarith
    have hcoord (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 / (a + L * x) ≤ polyQ x := by
      have heq : 1 / (a + L * x) = 100 / (9 + 37 * x) := by
        dsimp only [a, L]
        have hpos : (9 : ℝ) + 37 * x ≠ 0 := by linarith
        field_simp [hpos]
      rw [heq]
      exact inv_le_polyQ hx0 hx1
    have hsum : 1 - ∑ i : Fin 6, φ u i = a + L * (1 - ∑ i : Fin 6, u i) := by
      simp only [φ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a, L]
      ring
    unfold density7 simplexIntegrand
    rw [hsum]
    have hpos_i (i : Fin 6) : 0 ≤ 1 / φ u i := by
      have h1 : 0 ≤ L * u i := mul_nonneg hL.le (hu.1 i)
      have h2 : (0 : ℝ) < a := by norm_num [a]
      exact div_nonneg zero_le_one (by dsimp [φ]; linarith)
    have hpos_last : 0 ≤ 1 / (a + L * (1 - ∑ i : Fin 6, u i)) := by
      have h1 : 0 ≤ L * (1 - ∑ i : Fin 6, u i) := mul_nonneg hL.le hlast0
      have h2 : (0 : ℝ) < a := by norm_num [a]
      exact div_nonneg zero_le_one (by linarith)
    have hp1 : (∏ i : Fin 6, 1 / φ u i) ≤ ∏ i : Fin 6, polyQ (u i) := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro i _; exact hpos_i i
      · intro i _; exact hcoord _ (hu.1 i) (hui_le i)
    exact mul_le_mul hp1 (hcoord _ hlast0 hlast1) hpos_last
      (Finset.prod_nonneg fun i _ => polyQ_nonneg (hu.1 i) (hui_le i))
  have h2 : ∫ u in stdSimplex 6 1, simplexIntegrand polyQ 1 u =
      (100 / (den : ℝ)) ^ 7 * evalFact 6 cs7 1 := by
    have hrw : simplexIntegrand (d := 6) polyQ 1 =
        fun u => (100 / (den : ℝ)) ^ 7 * simplexIntegrand (evalFact 0 bs) 1 u := by
      ext u
      simp only [simplexIntegrand, polyQ, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      ring
    rw [hrw, integral_const_mul, setIntegral_stdSimplex_evalFact 6 bs zero_le_one]
    rfl
  linarith [h1, h2]

def endpoints7 : Array ℕ := #[2880, 4960, 6250, 7424, 9280, 32000]
noncomputable def edge7 (g : ℕ) : ℝ := (endpoints7[g]?.getD 0 : ℝ) / 32000
noncomputable def band7 (g : ℕ) : Set ℝ := Set.Ico (edge7 g) (edge7 (g + 1))
def slots7 (v : List ℕ) : List ℕ :=
  ([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i)
def slot7 (v : List ℕ) (i : Fin 7) : ℕ := (slots7 v)[i.val]?.getD 0

def regionFun7 (g : Fin 7 → ℕ) : Set (Fin 6 → ℝ) :=
  {t | (∀ i : Fin 6, t i ∈ band7 (g i.castSucc)) ∧ 1 - ∑ i : Fin 6, t i ∈ band7 (g (Fin.last 6))}

noncomputable def mass7 (v : List ℕ) : ℝ := ∫ t in regionFun7 (slot7 v), density7 t

def compositions7 : List (List ℕ) :=
  (Nat.rec (motive := fun _ => ℕ → List (List ℕ))
    (fun t => if t = 0 then [[]] else [])
    (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
    5) 7

private lemma band7_eq_0 : band7 0 = Set.Ico (9 / 100 : ℝ) (31 / 200 : ℝ) := by
  simp only [band7, edge7, endpoints7]
  congr 1 <;> norm_num
private lemma band7_eq_1 : band7 1 = Set.Ico (31 / 200 : ℝ) (25 / 128 : ℝ) := by
  simp only [band7, edge7, endpoints7]
  congr 1 <;> norm_num
private lemma band7_eq_2 : band7 2 = Set.Ico (25 / 128 : ℝ) (29 / 125 : ℝ) := by
  simp only [band7, edge7, endpoints7]
  congr 1 <;> norm_num
private lemma band7_eq_3 : band7 3 = Set.Ico (29 / 125 : ℝ) (29 / 100 : ℝ) := by
  simp only [band7, edge7, endpoints7]
  congr 1 <;> norm_num
private lemma band7_eq_4 : band7 4 = Set.Ico (29 / 100 : ℝ) (1 : ℝ) := by
  simp only [band7, edge7, endpoints7]
  congr 1 <;> norm_num

private lemma band7_disjoint {a b : Fin 5} (hab : a ≠ b) : Disjoint (band7 a.val) (band7 b.val) := by
  have hdisj {p q r s : ℝ} (h : q ≤ r ∨ s ≤ p) : Disjoint (Set.Ico p q) (Set.Ico r s) := by
    rw [Set.disjoint_left]; intro x h1 h2; rcases h with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]
  fin_cases a <;> fin_cases b
  all_goals first | exact (hab rfl).elim |
    (change Disjoint (band7 _) (band7 _);
     simp only [band7_eq_0, band7_eq_1, band7_eq_2, band7_eq_3, band7_eq_4];
     apply hdisj; norm_num)

private lemma band7_exists {x : ℝ} (h0 : (9 : ℝ) / 100 ≤ x) (h1 : x < 1) :
    ∃ a : Fin 5, x ∈ band7 a.val := by
  by_cases c0 : x < 31 / 200
  · exact ⟨0, by rw [show (0 : Fin 5).val = 0 from rfl, band7_eq_0]; exact ⟨h0, c0⟩⟩
  by_cases c1 : x < 25 / 128
  · exact ⟨1, by rw [show (1 : Fin 5).val = 1 from rfl, band7_eq_1]; exact ⟨not_lt.mp c0, c1⟩⟩
  by_cases c2 : x < 29 / 125
  · exact ⟨2, by rw [show (2 : Fin 5).val = 2 from rfl, band7_eq_2]; exact ⟨not_lt.mp c1, c2⟩⟩
  by_cases c3 : x < 29 / 100
  · exact ⟨3, by rw [show (3 : Fin 5).val = 3 from rfl, band7_eq_3]; exact ⟨not_lt.mp c2, c3⟩⟩
  · exact ⟨4, by rw [show (4 : Fin 5).val = 4 from rfl, band7_eq_4]; exact ⟨not_lt.mp c3, h1⟩⟩

private lemma band7_subset {a : Fin 5} : band7 a.val ⊆ Set.Ico ((9 : ℝ) / 100) 1 := by
  intro x hx
  fin_cases a
  · simp only [Fin.isValue, Fin.val_zero, band7_eq_0, Set.mem_Ico] at hx; exact ⟨hx.1, by linarith [hx.2]⟩
  · simp only [Fin.isValue, Fin.val_one, band7_eq_1, Set.mem_Ico] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simp only [Fin.isValue, Fin.val_two, band7_eq_2, Set.mem_Ico] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simp only [Fin.isValue, Fin.reduceFinMk, band7_eq_3, Set.mem_Ico] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simp only [Fin.isValue, Fin.reduceFinMk, band7_eq_4, Set.mem_Ico] at hx; exact ⟨by linarith [hx.1], hx.2⟩

/-- Measure-preserving involution on the hyperplane coordinates swapping two slots of Fin 7. -/
private noncomputable def lift0 (t : Fin 6 → ℝ) (k : Fin 7) : ℝ :=
  if h : k.val < 6 then t ⟨k.val, h⟩ else -∑ r : Fin 6, t r

private noncomputable def bary1 (t : Fin 6 → ℝ) (k : Fin 7) : ℝ :=
  if h : k.val < 6 then t ⟨k.val, h⟩ else 1 - ∑ r : Fin 6, t r

private lemma lift0_castSucc (t : Fin 6 → ℝ) (m : Fin 6) : lift0 t m.castSucc = t m := by
  simp [lift0, m.isLt]

private lemma lift0_last (t : Fin 6 → ℝ) : lift0 t (Fin.last 6) = -∑ r : Fin 6, t r := by
  simp [lift0]

private lemma bary1_castSucc (t : Fin 6 → ℝ) (m : Fin 6) : bary1 t m.castSucc = t m := by
  simp [bary1, m.isLt]

private lemma bary1_last (t : Fin 6 → ℝ) : bary1 t (Fin.last 6) = 1 - ∑ r : Fin 6, t r := by
  simp [bary1]

private lemma sum_lift0 (t : Fin 6 → ℝ) : ∑ k : Fin 7, lift0 t k = 0 := by
  rw [Fin.sum_univ_castSucc, lift0_last]
  simp only [lift0_castSucc, add_neg_cancel]

private lemma sum_bary1 (t : Fin 6 → ℝ) : ∑ k : Fin 7, bary1 t k = 1 := by
  rw [Fin.sum_univ_castSucc, bary1_last]
  simp only [bary1_castSucc, add_sub_cancel]

private lemma lift0_proj_eq (w : Fin 7 → ℝ) (hw : ∑ k : Fin 7, w k = 0) :
    lift0 (fun k : Fin 6 => w k.castSucc) = w := by
  ext k
  rcases Fin.eq_castSucc_or_eq_last k with ⟨m, rfl⟩ | rfl
  · exact lift0_castSucc _ m
  · rw [lift0_last]; rw [Fin.sum_univ_castSucc] at hw; linarith

private noncomputable def swapLin (i j : Fin 7) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun t k := lift0 t ((Equiv.swap i j) k.castSucc)
  map_add' s t := by
    ext k
    simp only [Pi.add_apply]
    rcases Fin.eq_castSucc_or_eq_last ((Equiv.swap i j) k.castSucc) with ⟨m, hm⟩ | h
    · rw [hm, lift0_castSucc, lift0_castSucc, lift0_castSucc]; rfl
    · rw [h, lift0_last, lift0_last, lift0_last]
      simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c t := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rcases Fin.eq_castSucc_or_eq_last ((Equiv.swap i j) k.castSucc) with ⟨m, hm⟩ | h
    · rw [hm, lift0_castSucc, lift0_castSucc]; rfl
    · rw [h, lift0_last, lift0_last]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

private lemma swapLin_sq (i j : Fin 7) (t : Fin 6 → ℝ) :
    swapLin i j (swapLin i j t) = t := by
  have hsum : ∑ k : Fin 7, lift0 t ((Equiv.swap i j) k) = 0 := by
    rw [Equiv.sum_comp (Equiv.swap i j) (lift0 t)]; exact sum_lift0 t
  have hlift : lift0 (swapLin i j t) = fun k => lift0 t ((Equiv.swap i j) k) :=
    lift0_proj_eq (fun k => lift0 t ((Equiv.swap i j) k)) hsum
  ext k
  calc
    swapLin i j (swapLin i j t) k
        = lift0 (swapLin i j t) ((Equiv.swap i j) k.castSucc) := rfl
    _ = lift0 t ((Equiv.swap i j) ((Equiv.swap i j) k.castSucc)) := congrFun hlift _
    _ = lift0 t k.castSucc := by rw [Equiv.swap_apply_self]
    _ = t k := lift0_castSucc t k

private noncomputable def affineSwap (i j : Fin 7) (t : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun k => bary1 t ((Equiv.swap i j) k.castSucc)

private lemma bary1_affineSwap (i j : Fin 7) (t : Fin 6 → ℝ) :
    bary1 (affineSwap i j t) = fun k => bary1 t ((Equiv.swap i j) k) := by
  ext k
  rcases Fin.eq_castSucc_or_eq_last k with ⟨m, rfl⟩ | rfl
  · exact bary1_castSucc _ m
  · have hsum2 : ∑ r : Fin 7, bary1 t ((Equiv.swap i j) r) = 1 := by
      rw [Equiv.sum_comp]; exact sum_bary1 t
    rw [Fin.sum_univ_castSucc] at hsum2
    rw [bary1_last]
    have hcast : ∑ m : Fin 6, affineSwap i j t m =
        ∑ m : Fin 6, bary1 t ((Equiv.swap i j) m.castSucc) := rfl
    linarith

private lemma affineSwap_invol (i j : Fin 7) (t : Fin 6 → ℝ) :
    affineSwap i j (affineSwap i j t) = t := by
  ext k
  calc
    affineSwap i j (affineSwap i j t) k
        = bary1 (affineSwap i j t) ((Equiv.swap i j) k.castSucc) := rfl
    _ = bary1 t ((Equiv.swap i j) ((Equiv.swap i j) k.castSucc)) := congrFun (bary1_affineSwap i j t) _
    _ = bary1 t k.castSucc := by rw [Equiv.swap_apply_self]
    _ = t k := bary1_castSucc t k

private lemma affineSwap_eq_add (i j : Fin 7) (t : Fin 6 → ℝ) :
    affineSwap i j t = swapLin i j t + affineSwap i j 0 := by
  ext k
  simp only [affineSwap, swapLin, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rcases Fin.eq_castSucc_or_eq_last ((Equiv.swap i j) k.castSucc) with ⟨m, hm⟩ | h
  · rw [hm, bary1_castSucc, lift0_castSucc, bary1_castSucc]; simp
  · rw [h, bary1_last, lift0_last, bary1_last]; simp [sub_eq_add_neg, add_comm]

private lemma affineSwap_measurePreserving (i j : Fin 7) :
    MeasurePreserving (affineSwap i j) volume volume := by
  have heq : affineSwap i j = (fun v => v + affineSwap i j 0) ∘ swapLin i j := by
    ext t k; exact congrFun (affineSwap_eq_add i j t) k
  rw [heq]
  refine (measurePreserving_add_right volume (affineSwap i j 0)).comp ?_
  have hsq : (swapLin i j).comp (swapLin i j) = LinearMap.id :=
    LinearMap.ext (swapLin_sq i j)
  have hdet_sq : (LinearMap.det (swapLin i j)) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hsq, LinearMap.det_id]
  have habs : |LinearMap.det (swapLin i j)| = 1 := by
    nlinarith [sq_abs (LinearMap.det (swapLin i j)), abs_nonneg (LinearMap.det (swapLin i j))]
  have hnz : LinearMap.det (swapLin i j) ≠ 0 := by intro hz; rw [hz] at habs; norm_num at habs
  refine ⟨(swapLin i j).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hnz, abs_inv, habs]
  simp

private lemma affineSwap_density (i j : Fin 7) (t : Fin 6 → ℝ) :
    density7 (affineSwap i j t) = density7 t := by
  have hprod (u : Fin 6 → ℝ) : density7 u = ∏ k : Fin 7, 1 / bary1 u k := by
    rw [Fin.prod_univ_castSucc]
    simp only [density7, bary1_castSucc, bary1_last]
  rw [hprod, hprod, bary1_affineSwap]
  exact Equiv.prod_comp (Equiv.swap i j) (fun k => 1 / bary1 t k)

private lemma affineSwap_preimage_region (i j : Fin 7) (g : Fin 7 → ℕ) :
    affineSwap i j ⁻¹' regionFun7 g = regionFun7 (g ∘ Equiv.swap i j) := by
  have hreg (h : Fin 7 → ℕ) (u : Fin 6 → ℝ) : u ∈ regionFun7 h ↔ ∀ k : Fin 7, bary1 u k ∈ band7 (h k) := by
    constructor
    · intro hu k
      rcases Fin.eq_castSucc_or_eq_last k with ⟨m, rfl⟩ | rfl
      · rw [bary1_castSucc]; exact hu.1 m
      · rw [bary1_last]; exact hu.2
    · intro hu
      exact ⟨fun m => by simpa [bary1_castSucc] using hu m.castSucc,
        by have := hu (Fin.last 6); rwa [bary1_last] at this⟩
  ext u
  simp only [Set.mem_preimage, hreg, bary1_affineSwap, Function.comp_apply]
  constructor
  · intro h k
    have := h ((Equiv.swap i j) k)
    rwa [Equiv.swap_apply_self] at this
  · intro h k
    have := h ((Equiv.swap i j) k)
    rwa [Equiv.swap_apply_self] at this

private lemma regionFun7_measurable (h : Fin 7 → ℕ) : MeasurableSet (regionFun7 h) := by
  have h1 : MeasurableSet {t : Fin 6 → ℝ | ∀ i : Fin 6, t i ∈ band7 (h i.castSucc)} := by
    have : {t : Fin 6 → ℝ | ∀ i : Fin 6, t i ∈ band7 (h i.castSucc)} =
        ⋂ i : Fin 6, (fun t : Fin 6 → ℝ => t i) ⁻¹' band7 (h i.castSucc) := by ext t; simp
    rw [this]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico
  have h2 : MeasurableSet {t : Fin 6 → ℝ | 1 - ∑ i : Fin 6, t i ∈ band7 (h (Fin.last 6))} := by
    have hm : Measurable (fun t : Fin 6 → ℝ => 1 - ∑ i : Fin 6, t i) := by fun_prop
    exact hm measurableSet_Ico
  exact h1.inter h2

private lemma massFun_perm (g : Fin 7 → ℕ) (σ : Equiv.Perm (Fin 7)) :
    (∫ t in regionFun7 (g ∘ σ), density7 t) = ∫ t in regionFun7 g, density7 t := by
  induction σ using Equiv.Perm.swap_induction_on generalizing g with
  | one => rfl
  | swap_mul σ x y _ ih =>
    have hstep (h : Fin 7 → ℕ) :
        (∫ t in regionFun7 (h ∘ Equiv.swap x y), density7 t) = ∫ t in regionFun7 h, density7 t := by
      have hmp := affineSwap_measurePreserving x y
      have hcont : Continuous (affineSwap x y) := by
        have heq : affineSwap x y = (fun v => v + affineSwap x y 0) ∘ swapLin x y := by
          ext t k; exact congrFun (affineSwap_eq_add x y t) k
        rw [heq]
        exact (continuous_id.add continuous_const).comp (swapLin x y).continuous_of_finiteDimensional
      let eq : (Fin 6 → ℝ) ≃ᵐ (Fin 6 → ℝ) :=
        { toFun := affineSwap x y
          invFun := affineSwap x y
          left_inv := affineSwap_invol x y
          right_inv := affineSwap_invol x y
          measurable_toFun := hcont.measurable
          measurable_invFun := hcont.measurable }
      have hpre := affineSwap_preimage_region x y h
      have h1 : ∫ t in regionFun7 (h ∘ Equiv.swap x y), density7 t =
          ∫ t in affineSwap x y ⁻¹' regionFun7 h, density7 (affineSwap x y t) := by
        rw [hpre]
        exact setIntegral_congr_fun (regionFun7_measurable _) fun t _ => (affineSwap_density x y t).symm
      rw [h1]
      exact hmp.setIntegral_preimage_emb eq.measurableEmbedding density7 (regionFun7 h)
    have hcomp_eq : g ∘ ⇑(Equiv.swap x y * σ) = (g ∘ ⇑(Equiv.swap x y)) ∘ ⇑σ := funext fun _ => rfl
    rw [hcomp_eq, ih (g ∘ Equiv.swap x y), hstep g]

def occOfFun (g : Fin 7 → Fin 5) : List ℕ :=
  let c := (List.finRange 7).map g
  [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]

private lemma count_finRange_map (g : Fin 7 → Fin 5) (k : Fin 5) :
    ((List.finRange 7).map g).count k = (Finset.univ.filter fun i : Fin 7 => g i = k).card := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
  congr 1; ext i; simp [List.mem_filter, List.mem_finRange, Function.comp_apply, beq_iff_eq]

private lemma compositions7_spec (v : List ℕ) : v ∈ compositions7 ↔ v.length = 5 ∧ v.sum = 7 := by
  unfold compositions7
  have gen : ∀ w t : ℕ, ∀ u : List ℕ,
      u ∈ (Nat.rec (motive := fun _ => ℕ → List (List ℕ))
        (fun t => if t = 0 then [[]] else [])
        (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
        w) t ↔ u.length = w ∧ u.sum = t := by
    intro w
    induction w with
    | zero =>
      intro t u
      cases t with
      | zero => simp; rintro rfl; rfl
      | succ n => simp; intro hu; subst hu; simp
    | succ w ih =>
      intro t u
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨k, hk, xs, hxs, rfl⟩
        obtain ⟨hl, hs⟩ := (ih (t - k) xs).mp hxs
        simp only [List.length_cons, List.sum_cons]; omega
      · cases u with
        | nil => simp
        | cons k xs =>
          simp only [List.length_cons, List.sum_cons]
          rintro ⟨hl, hs⟩
          exact ⟨k, by omega, xs, (ih (t - k) xs).mpr ⟨by omega, by omega⟩, rfl⟩
  exact gen 5 7 v

private lemma list_len5 {α : Type*} {v : List α} (h : v.length = 5) :
    ∃ a b c d e : α, v = [a, b, c, d, e] := by
  match v, h with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

private lemma slot7_lt_five (v : List ℕ) (hv : v.length = 5 ∧ v.sum = 7) (i : Fin 7) :
    slot7 v i < 5 := by
  rcases hv with ⟨hlen, hsum⟩
  rcases list_len5 hlen with ⟨a, b, c, d, e, rfl⟩
  unfold slot7 slots7
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have hmem : ∀ x ∈ List.replicate e 4 ++ (List.replicate d 3 ++ (List.replicate c 2 ++
      (List.replicate b 1 ++ List.replicate a 0))), x < 5 := by
    intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hlen' : (List.replicate e 4 ++ (List.replicate d 3 ++ (List.replicate c 2 ++
      (List.replicate b 1 ++ List.replicate a 0)))).length = 7 := by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    simp [List.length_append, List.length_replicate]; omega
  have hlt : i.val < (List.replicate e 4 ++ (List.replicate d 3 ++ (List.replicate c 2 ++
      (List.replicate b 1 ++ List.replicate a 0)))).length := by omega
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  exact hmem _ (List.getElem_mem hlt)

private def slotFin7 (v : List ℕ) (hv : v.length = 5 ∧ v.sum = 7) (i : Fin 7) : Fin 5 :=
  ⟨slot7 v i, slot7_lt_five v hv i⟩

private lemma occOfFun_slotFin7 (v : List ℕ) (hv : v.length = 5 ∧ v.sum = 7) :
    occOfFun (slotFin7 v hv) = v := by
  rcases hv with ⟨hlen, hsum⟩
  rcases list_len5 hlen with ⟨a, b, c, d, e, rfl⟩
  have hs : a + b + c + d + e = 7 := by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; omega
  have hlist : (List.finRange 7).map (slot7 [a, b, c, d, e]) = slots7 [a, b, c, d, e] := by
    have hlen' : (slots7 [a, b, c, d, e]).length = 7 := by
      simp [slots7, List.length_append, List.length_replicate]; omega
    apply List.ext_getElem
    · simp [hlen']
    · intro i hi1 hi2
      simp [slot7, List.getElem?_eq_getElem hi2]
  have hcount_val (k : Fin 5) :
      ((List.finRange 7).map (slotFin7 [a, b, c, d, e] ⟨rfl, hsum⟩)).count k =
        (slots7 [a, b, c, d, e]).count k.val := by
    rw [← hlist, List.count_eq_countP, List.countP_map, List.count_eq_countP, List.countP_map]
    refine List.countP_congr fun i _ => ?_
    simp [slotFin7, Function.comp_apply, beq_iff_eq, Fin.ext_iff]
  unfold occOfFun
  simp_rw [hcount_val]
  have hrep (k : ℕ) : (slots7 [a, b, c, d, e]).count k =
      (if 4 = k then e else 0) + (if 3 = k then d else 0) +
      (if 2 = k then c else 0) + (if 1 = k then b else 0) + (if 0 = k then a else 0) := by
    simp only [slots7, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.count_append, List.count_replicate, beq_iff_eq]
    omega
  simp [hrep]

private lemma card_fibre_eq_getD (g : Fin 7 → Fin 5) (v : List ℕ) (hv : v.length = 5 ∧ v.sum = 7)
    (hocc : occOfFun g = v) (k : Fin 5) :
    (Finset.univ.filter fun i : Fin 7 => g i = k).card = v[k.val]?.getD 0 := by
  rw [← count_finRange_map]
  rcases list_len5 hv.1 with ⟨a, b, c, d, e, rfl⟩
  unfold occOfFun at hocc
  simp only [List.cons.injEq, and_true] at hocc
  fin_cases k <;> simp [hocc]

private lemma fiber_equiv_inj {f : Fin 7 → Fin 5} {g : Fin 7 → Fin 5}
    (e : ∀ k : Fin 5, {i : Fin 7 // f i = k} ≃ {j : Fin 7 // g j = k}) :
    Function.Injective (fun i : Fin 7 => (e (f i) ⟨i, rfl⟩).val) := by
  intro i j hij
  have hg : g (e (f i) ⟨i, rfl⟩).val = g (e (f j) ⟨j, rfl⟩).val := congrArg g hij
  rw [(e (f i) ⟨i, rfl⟩).property, (e (f j) ⟨j, rfl⟩).property] at hg
  have haux : ∀ (k₁ k₂ : Fin 5) (hk : k₁ = k₂) (a : {x // f x = k₁}) (b : {x // f x = k₂}),
      (e k₁ a).val = (e k₂ b).val → a.val = b.val := by
    rintro k _ rfl a b hab
    exact congrArg Subtype.val ((e k).injective (Subtype.ext hab))
  exact haux (f i) (f j) hg ⟨i, rfl⟩ ⟨j, rfl⟩ hij

private lemma exists_perm_of_same_occ (g : Fin 7 → Fin 5) (v : List ℕ)
    (hv : v.length = 5 ∧ v.sum = 7) (hocc : occOfFun g = v) :
    ∃ σ : Equiv.Perm (Fin 7), (fun i => (g (σ i)).val) = slot7 v := by
  have hcard (k : Fin 5) :
      Fintype.card {i : Fin 7 // slotFin7 v hv i = k} =
      Fintype.card {i : Fin 7 // g i = k} := by
    simp only [Fintype.card_subtype]
    rw [card_fibre_eq_getD (slotFin7 v hv) v hv (occOfFun_slotFin7 v hv) k,
        card_fibre_eq_getD g v hv hocc k]
  let eqv (k : Fin 5) := Fintype.equivOfCardEq (hcard k)
  let σfun : Fin 7 → Fin 7 := fun i => (eqv (slotFin7 v hv i) ⟨i, rfl⟩).val
  have hσ_g (i : Fin 7) : g (σfun i) = slotFin7 v hv i :=
    (eqv (slotFin7 v hv i) ⟨i, rfl⟩).property
  refine ⟨Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp (fiber_equiv_inj eqv)), ?_⟩
  ext i
  exact congrArg Fin.val (hσ_g i)

private lemma card_perm_comp_eq (g : Fin 7 → Fin 5) (v : List ℕ)
    (hv : v.length = 5 ∧ v.sum = 7) (hocc : occOfFun g = v) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 7) => g ∘ σ = slotFin7 v hv).card =
      (v.map Nat.factorial).prod := by
  let S (k : Fin 5) := {i : Fin 7 // slotFin7 v hv i = k}
  let T (k : Fin 5) := {i : Fin 7 // g i = k}
  have hScard (k : Fin 5) : Fintype.card (S k) = v[k.val]?.getD 0 := by
    simpa [S, Fintype.card_subtype] using
      card_fibre_eq_getD (slotFin7 v hv) v hv (occOfFun_slotFin7 v hv) k
  have hTcard (k : Fin 5) : Fintype.card (T k) = v[k.val]?.getD 0 := by
    simpa [T, Fintype.card_subtype] using card_fibre_eq_getD g v hv hocc k
  let E := ∀ k : Fin 5, S k ≃ T k
  let toPerm : E → {σ : Equiv.Perm (Fin 7) // g ∘ σ = slotFin7 v hv} := fun f =>
    let fn : Fin 7 → Fin 7 := fun i => (f (slotFin7 v hv i) ⟨i, rfl⟩).val
    ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp (fiber_equiv_inj f)),
      funext fun i => (f (slotFin7 v hv i) ⟨i, rfl⟩).property⟩
  let fromPerm : {σ : Equiv.Perm (Fin 7) // g ∘ σ = slotFin7 v hv} → E := fun σ k =>
    { toFun := fun i => ⟨σ.val i.val, by
        have := congrFun σ.property i.val
        simpa [Function.comp_apply, i.property] using this⟩
      invFun := fun j => ⟨σ.val.symm j.val, by
        have := congrFun σ.property (σ.val.symm j.val)
        simpa [Function.comp_apply, j.property] using this.symm⟩
      left_inv := fun i => Subtype.ext (σ.val.symm_apply_apply i.val)
      right_inv := fun j => Subtype.ext (σ.val.apply_symm_apply j.val) }
  have heq : {σ : Equiv.Perm (Fin 7) // g ∘ σ = slotFin7 v hv} ≃ E :=
    { toFun := fromPerm
      invFun := toPerm
      left_inv := fun _ => Subtype.ext (Equiv.ext fun _ => rfl)
      right_inv := fun f => funext fun k => Equiv.ext fun i => Subtype.ext (by
        change (f (slotFin7 v hv i.val) ⟨i.val, rfl⟩).val = (f k i).val
        rcases i with ⟨val, prop⟩
        cases prop; rfl) }
  rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_pi]
  have hfactor (k : Fin 5) : Fintype.card (S k ≃ T k) = (v[k.val]?.getD 0).factorial := by
    have eST : S k ≃ T k := Fintype.equivOfCardEq ((hScard k).trans (hTcard k).symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (S k)) eST.symm), Fintype.card_perm, hScard k]
  simp_rw [hfactor]
  rw [Fin.prod_univ_five]
  rcases list_len5 hv.1 with ⟨a, b, c, d, e, rfl⟩
  simp [mul_assoc]

private lemma card_occ_eq_multinomial (v : List ℕ) (hv : v ∈ compositions7) :
    ((Finset.univ.filter (fun g : Fin 7 → Fin 5 => occOfFun g = v)).card) *
      ((v.map Nat.factorial).prod) = Nat.factorial 7 := by
  have hv' : v.length = 5 ∧ v.sum = 7 := (compositions7_spec v).mp hv
  let tgt := Finset.univ.filter (fun g : Fin 7 → Fin 5 => occOfFun g = v)
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 7))),
      (slotFin7 v hv' ∘ σ) ∈ tgt := by
    intro σ _
    simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcnt (k : Fin 5) :
        ((List.finRange 7).map (slotFin7 v hv' ∘ σ)).count k =
          ((List.finRange 7).map (slotFin7 v hv')).count k := by
      rw [count_finRange_map, count_finRange_map]
      apply Finset.card_bij (fun i _ => σ i)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i _ j _ h; exact σ.injective h
      · intro j hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [Function.comp_apply] using hj
    have heq_occ : occOfFun (slotFin7 v hv' ∘ σ) = occOfFun (slotFin7 v hv') := by
      unfold occOfFun
      simp only [hcnt]
    exact heq_occ.trans (occOfFun_slotFin7 v hv')
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [hsum]
  have hfib (g : Fin 7 → Fin 5) (hg : g ∈ tgt) :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 7) => slotFin7 v hv' ∘ σ = g).card =
        (v.map Nat.factorial).prod := by
    have hocc := (Finset.mem_filter.mp hg).2
    have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin 7) => slotFin7 v hv' ∘ σ = g).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 7) => g ∘ σ = slotFin7 v hv').card := by
      apply Finset.card_bij (fun σ _ => σ.symm)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        ext i
        have := congrFun hσ (σ.symm i)
        simpa [Function.comp_apply] using congrArg Fin.val this.symm
      · intro a _ b _ h; exact Equiv.symm_bijective.injective h
      · intro σ hσ
        refine ⟨σ.symm, ?_, σ.symm_symm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        ext i
        have := congrFun hσ (σ.symm i)
        simpa [Function.comp_apply] using congrArg Fin.val this.symm
    rw [hbij, card_perm_comp_eq g v hv' hocc]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

theorem sum_compositions7_mass7 :
    ∑ v ∈ compositions7.toFinset, mass7 v / ((v.map Nat.factorial).prod : ℝ) =
      (∫ t in shiftedSimplex7, density7 t) / ((Nat.factorial 7 : ℕ) : ℝ) := by
  have hpart : shiftedSimplex7 = ⋃ g : Fin 7 → Fin 5, regionFun7 (fun i => (g i).val) := by
    ext t
    constructor
    · intro ht
      have hlt (i : Fin 6) : t i < 1 := by
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, t j :=
          Finset.sum_nonneg fun j _ => le_trans (by norm_num) (ht.1 j)
        have hsum := (Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)).symm
        linarith [ht.2]
      have hlast_lt : 1 - ∑ i : Fin 6, t i < 1 := by
        have hpos : 0 < ∑ i : Fin 6, t i :=
          Finset.sum_pos (fun i _ => lt_of_lt_of_le (by norm_num) (ht.1 i)) ⟨0, Finset.mem_univ 0⟩
        linarith
      choose f hf using fun i : Fin 6 => band7_exists (ht.1 i) (hlt i)
      obtain ⟨fl, hfl⟩ := band7_exists ht.2 hlast_lt
      let g : Fin 7 → Fin 5 := fun k => if h : k.val < 6 then f ⟨k.val, h⟩ else fl
      refine Set.mem_iUnion.mpr ⟨g, ⟨fun i => ?_, ?_⟩⟩
      · change t i ∈ band7 (g i.castSucc).val
        simp only [g, Fin.val_castSucc, i.isLt, dite_true]
        exact hf i
      · change 1 - ∑ i : Fin 6, t i ∈ band7 (g (Fin.last 6)).val
        simp only [g, Fin.val_last, lt_self_iff_false, dite_false]
        exact hfl
    · intro ht
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp ht
      exact ⟨fun i => (band7_subset (hg.1 i)).1, (band7_subset hg.2).1⟩
  have hdisj : Pairwise fun g₁ g₂ : Fin 7 → Fin 5 =>
      Disjoint (regionFun7 (fun i => (g₁ i).val)) (regionFun7 (fun i => (g₂ i).val)) := by
    intro g₁ g₂ hne
    rw [Set.disjoint_left]
    intro t h1 h2
    apply hne; funext i
    by_contra hi
    have hd := band7_disjoint hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨m, rfl⟩ | rfl
    · exact Set.disjoint_left.mp hd (h1.1 m) (h2.1 m)
    · exact Set.disjoint_left.mp hd h1.2 h2.2
  have hmeas (g : Fin 7 → Fin 5) : MeasurableSet (regionFun7 (fun i => (g i).val)) :=
    regionFun7_measurable (fun i => (g i).val)
  have hint_all : ∫ t in shiftedSimplex7, density7 t =
      ∑ g : Fin 7 → Fin 5, ∫ t in regionFun7 (fun i => (g i).val), density7 t := by
    have hsub (g : Fin 7 → Fin 5) : regionFun7 (fun i => (g i).val) ⊆ shiftedSimplex7 :=
      fun t ht => ⟨fun i => (band7_subset (ht.1 i)).1, (band7_subset ht.2).1⟩
    have hunion : shiftedSimplex7 = ⋃ g ∈ (Finset.univ : Finset (Fin 7 → Fin 5)),
        regionFun7 (fun i => (g i).val) := by simpa using hpart
    rw [hunion]
    exact MeasureTheory.integral_biUnion_finset Finset.univ
      (fun g _ => hmeas g)
      (fun g₁ _ g₂ _ hne => hdisj hne)
      (fun g _ => density7_integrableOn.mono_set (hsub g))
  have hmem_comp (g : Fin 7 → Fin 5) : occOfFun g ∈ compositions7.toFinset := by
    rw [List.mem_toFinset, compositions7_spec]
    refine ⟨rfl, ?_⟩
    unfold occOfFun
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have hsum_eq : ∀ l : List (Fin 5),
        l.count 0 + (l.count 1 + (l.count 2 + (l.count 3 + l.count 4))) = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        fin_cases x <;> simp [ih] <;> omega
    simpa using hsum_eq ((List.finRange 7).map g)
  have hfib : (∑ g : Fin 7 → Fin 5, ∫ t in regionFun7 (fun i => (g i).val), density7 t) =
      ∑ v ∈ compositions7.toFinset,
        ∑ g ∈ Finset.univ.filter (fun g : Fin 7 → Fin 5 => occOfFun g = v),
          ∫ t in regionFun7 (fun i => (g i).val), density7 t := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun g _ => hmem_comp g)]
  rw [hint_all, hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' : v.length = 5 ∧ v.sum = 7 := (compositions7_spec v).mp (List.mem_toFinset.mp hv)
  have hconst : ∑ g ∈ Finset.univ.filter (fun g : Fin 7 → Fin 5 => occOfFun g = v),
        ∫ t in regionFun7 (fun i => (g i).val), density7 t =
      ((Finset.univ.filter (fun g : Fin 7 → Fin 5 => occOfFun g = v)).card : ℝ) * mass7 v := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨σ, hσ⟩ := exists_perm_of_same_occ g v hv' (Finset.mem_filter.mp hg).2
    have := massFun_perm (fun i => (g i).val) σ
    change ∫ t in regionFun7 (fun i => (g (σ i)).val), density7 t = _ at this
    rw [hσ] at this
    exact this.symm
  rw [hconst]
  have hmult : ((Finset.univ.filter (fun g : Fin 7 → Fin 5 => occOfFun g = v)).card : ℝ) *
      ((v.map Nat.factorial).prod : ℝ) = ((Nat.factorial 7 : ℕ) : ℝ) := by
    exact_mod_cast card_occ_eq_multinomial v (List.mem_toFinset.mp hv)
  have hfprod : (0 : ℝ) < ((v.map Nat.factorial).prod : ℝ) := by
    apply Nat.cast_pos.mpr
    refine List.prod_pos fun a ha => ?_
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.factorial_pos n
  have h7pos : (0 : ℝ) < ((Nat.factorial 7 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 7)
  field_simp [hfprod.ne', h7pos.ne']
  rw [← hmult]; ring

theorem simplex_constant_le :
    (4 / 7 : ℝ) * ((678273257 / 100000000 : ℝ) / 2) *
      (∑ v ∈ compositions7.toFinset, mass7 v / ((v.map Nat.factorial).prod : ℝ)) ≤ 0.001562 := by
  rw [sum_compositions7_mass7]
  have h1 : (∫ t in shiftedSimplex7, density7 t) / ((Nat.factorial 7 : ℕ) : ℝ) ≤
      ((37 / 100 : ℝ) ^ 6 * ((100 / (den : ℝ)) ^ 7 * evalFact 6 cs7 1)) / ((Nat.factorial 7 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right setIntegral_shiftedSimplex7_le (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (4 / 7 : ℝ) * ((678273257 / 100000000 : ℝ) / 2) by norm_num)
  exact h2.trans cert_real_le

end RoughCoarseSeven
