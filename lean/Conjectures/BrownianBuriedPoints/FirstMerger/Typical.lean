import Conjectures.BrownianBuriedPoints.FirstMerger.Tip
import Conjectures.BrownianBuriedPoints.RootDichotomy

/-
SPDX-License-Identifier: Apache-2.0
Uses the community BrownianBuriedPoints modules under Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FirstMergerAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux DoubleApproachAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {f g : Ω} {s t a b u v w q d m r h : ℝ}

abbrev SampleSpace := Ω × ℝ × ℝ

def regular (f : Ω) (t : ℝ) :=
  0 < t ∧ blocked (revFull2 t.toNNReal f) ∧
    ∀ q : ℚ, t < (q:ℝ) → ∃ d m : ℝ, 0 < d ∧ 0 < m ∧ activeMark f q d m t

lemma regular.buried (h : regular f s) {q : ℚ} (hs : s < (q:ℝ)) :
    X f s ∈ KSet (T f q) := by
  obtain ⟨_,_,_,_,ha⟩ := h.2.2 q hs
  exact ha.2.1

lemma pull_sample [IsProbabilityMeasure μ] {φ : SampleSpace → Ω} (hφ : Measurable φ)
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S)
    (h : ∀ p ∈ S, MeasurePreserving (fun f => φ (f,p)) μ μ)
    {Q : Ω → Prop} (ha : ∀ᵐ f ∂μ, Q f) :
    ∀ᵐ z ∂μ.prod sample, z.2 ∈ S → Q (φ z) := by
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  have hme : MeasurableSet {z : SampleSpace | z.2 ∈ S → φ z ∉ N} := by
    simp only [imp_iff_not_or,ofPred_or]
    exact (hs.compl.preimage measurable_snd).union (hm.compl.preimage hφ)
  have ht : ∀ᵐ z ∂μ.prod sample, z.2 ∈ S → φ z ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae hme).mpr
    apply (Measure.ae_ae_comm (p := fun f p => p ∈ S → φ (f,p) ∉ N) hme).mpr
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ S
    · exact ((h p hp).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.mp hn)).mono fun _ hf _ => hf
    exact Eventually.of_forall fun _ h' => (hp h').elim
  filter_upwards [ht] with z hz hz'
  exact Classical.byContradiction fun h' => hz hz' (hN h')

lemma from_midpoint (ht : t ∈ Ioo (0:ℝ) q)
    (hb : RootAux.big (RootAux.centered (t/q) (scaleMap2 q.toNNReal f)) (1/2)) :
    ∃ d m : ℝ, 0 < d ∧ 0 < m ∧ activeMark f q d m t := by
  have hq := ht.1.trans ht.2
  have hs : t/q ∈ Ioo (0:ℝ) 1 := ⟨div_pos ht.1 hq,(div_lt_one hq).mpr ht.2⟩
  let g := scaleMap2 q.toNNReal f
  let C := DComp g 1 (X g (t/q))
  have h := RootAux.centered_big hs hb
  have hbnd : Bornology.IsBounded C := (isCompact_Icc.image (continuous_X g)).isBounded.subset
    ((connectedComponentIn_subset _ _).trans sdiff_subset)
  have hf : occMass g 1 C ≠ ∞ :=
    ((measure_mono (show {s | s ∈ Icc (0:ℝ) 1 ∧ X g s ∈ C} ⊆ Icc 0 1 from
      fun _ hi => hi.1)).trans_lt isCompact_Icc.measure_lt_top).ne
  have hd := diam_pos (Set.not_subsingleton_iff.mp h.2.1) hbnd
  have hm := ENNReal.toReal_pos h.2.2.ne' hf
  have ha : activeMark g 1 (diam C) (occMass g 1 C).toReal (t/q) :=
    ⟨Ioo_subset_Icc_self hs,h.1,le_rfl,le_rfl⟩
  have hk := Real.sqrt_pos.mpr hq
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  let e := Homeomorph.mulLeft₀ (Real.sqrt q : ℂ) hk'
  have he : Dilation g f q (Real.sqrt q) e := by
    refine ⟨hq,hk,?_,?_⟩
    · intro s hs'
      change _ = (Real.sqrt q : ℂ) * X (scaleMap2 q.toNNReal f) s
      rw [X_scaleMap2 _ _ hs',Real.coe_toNNReal _ hq.le,mul_inv_cancel_left₀ hk']
    intro x y
    change dist ((Real.sqrt q:ℂ)*x) ((Real.sqrt q:ℂ)*y) = _
    rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le,dist_eq_norm]
  have he' := he.heavy ha le_rfl le_rfl
  rw [mul_one,mul_div_cancel₀ _ hq.ne'] at he'
  exact ⟨_,_,mul_pos hk hd,mul_pos hq hm,he'⟩

variable {i : ℝ × ℝ → ℝ}

def reframing (i : ℝ × ℝ → ℝ) (q : ℝ) :=
  (fun p : Ω × ℝ => RootAux.centered p.2 p.1) ∘
    (fun z : SampleSpace => (scaleMap2 q.toNNReal z.1,i z.2/q))

lemma measurable_reframing (hi : Measurable i) (q : ℝ) : Measurable (reframing i q) :=
  RootAux.measurable_centered.comp (((measurable_scaleMap2 q.toNNReal).comp
    measurable_fst).prodMk ((hi.comp measurable_snd).div_const q))

lemma reframe_law (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (p : ℝ × ℝ) (hp : i p ∈ Ioo (0:ℝ) q) :
    MeasurePreserving (fun f => reframing i q (f,p)) (P.prod P) (P.prod P) := by
  have hq := hp.1.trans hp.2
  change MeasurePreserving (RootAux.centered (i p / q) ∘ scaleMap2 q.toNNReal) _ _
  exact (RootAux.centered_law hb (t := i p / q)
    ⟨div_pos hp.1 hq,(div_lt_one hq).mpr hp.2⟩).comp
    (measurePreserving_scaleMap2 hb (Real.toNNReal_pos.mpr hq).ne')


lemma sample_active (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : ∀ᵐ f ∂P.prod P, RootAux.big f (1/2)) (hi : Measurable i) (q : ℝ) :
    ∀ᵐ z ∂(P.prod P).prod sample, i z.2 ∈ Ioo (0:ℝ) q →
      ∃ d m : ℝ, 0 < d ∧ 0 < m ∧ activeMark z.1 q d m (i z.2) := by
  have h := pull_sample (Q := fun f => RootAux.big f (1/2)) (S := i ⁻¹' Ioo (0:ℝ) q)
    (measurable_reframing hi q) (measurableSet_Ioo.preimage hi)
    (reframe_law (q := q) (i := i) hb) ha
  exact h.mono fun z hz ht => from_midpoint (f := z.1) (q := q) (t := i z.2) ht (hz ht)

lemma sample_regular (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : ∀ᵐ f ∂P.prod P, RootAux.big f (1/2)) (hi : Measurable i)
    (hp : ∀ᵐ p ∂sample, 0 < i p) :
    ∀ᵐ z ∂(P.prod P).prod sample, regular z.1 (i z.2) := by
  let φ := fun z : SampleSpace => revFull2 (i z.2).toNNReal z.1
  have hφ : Measurable φ := by
    have hm : Measurable (fun z : SampleSpace => (i z.2).toNNReal) :=
      (hi.comp measurable_snd).real_toNNReal
    have h (g : SampleSpace → F) (hg : Measurable g) :
        Measurable (fun z => revFull (i z.2).toNNReal (g z)) := by
      rw [ContinuousMap.measurable_iff_eval]
      intro x
      change Measurable (fun z => g z (max x (i z.2).toNNReal) - g z ((i z.2).toNNReal - x))
      exact (continuous_eval.measurable.comp (hg.prodMk (measurable_const.max hm))).sub
        (continuous_eval.measurable.comp (hg.prodMk (hm.sub measurable_const)))
    exact (h _ (measurable_fst.comp measurable_fst)).prodMk
      (h _ (measurable_snd.comp measurable_fst))
  have hb := hB.toIsPreBrownianReal
  have hr := pull_sample hφ MeasurableSet.univ
    (fun p _ => measurePreserving_revFull2 hb (i p).toNNReal) (blocked_ae hB)
  filter_upwards [hr, Measure.quasiMeasurePreserving_snd.ae hp,
    ae_all_iff.mpr (fun q : ℚ => sample_active hb ha hi q)] with z hz hp' hm
  exact ⟨hp',hz (mem_univ _),fun q hq => hm q ⟨hp',hq⟩⟩

lemma typical (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : (P.prod P) sourceEvent = 1) :
    ∀ᵐ z ∂(P.prod P).prod sample, regular z.1 z.2.1 ∧ regular z.1 z.2.2 := by
  have ht : ∀ᵐ t ∂clockMeasure, 0 < t := by
    unfold clockMeasure
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.1
  have ha : ∀ᵐ f ∂P.prod P, RootAux.big f (1/2) := by
    have hr := (Conjectures.BrownianBuriedPoints.RootDichotomy P inferInstance hB).2
    exact (hr.resolve_left (show (P.prod P) sourceEvent ≠ 0 by rw [he]; norm_num)).2.1
      _ (by norm_num)
  exact (sample_regular hB ha measurable_fst (Measure.quasiMeasurePreserving_fst.ae ht)).and
    (sample_regular hB ha measurable_snd (Measure.quasiMeasurePreserving_snd.ae ht))

end
end Conjectures.BrownianBuriedPoints.FirstMergerAux
