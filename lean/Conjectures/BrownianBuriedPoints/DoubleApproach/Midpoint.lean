import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Conjectures.BrownianBuriedPoints.FiniteContact.Outer
import Conjectures.BrownianBuriedPoints.Splice.MeasureZero
import Conjectures.BrownianBuriedPoints.Excursions.PosLoop
import Conjectures.BrownianBuriedPoints.FiniteContact.Similarity
import Conjectures.BrownianBuriedPoints.MarkedClosure

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the scratch reductions for DoubleApproach and RootDichotomy,
using community BrownianBuriedPoints lemmas under Apache-2.0.
-/

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from the RootDichotomy scratch reductions and the Goldbach community
BrownianBuriedPoints modules under Apache-2.0.
-/

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
noncomputable section

def event : Set Ω := {f | ¬ IsTotallyDisconnected (KSet (T f 1))}
def big (f : Ω) (t : ℝ) := X f t ∈ KSet (T f 1) ∧
    ¬ (DComp f 1 (X f t)).Subsingleton ∧ 0 < occMass f 1 (DComp f 1 (X f t))

lemma map_buried (e : ℂ ≃ₜ ℂ) {A B : Set ℂ} (h : MapsTo e A B) :
    MapsTo e (KSet A) (KSet B) := by
  intro x hx
  apply SpliceAux.K_mono (mapsTo_iff_image_subset.mp h)
  refine ⟨mem_image_of_mem e hx.1, ?_⟩
  rintro ⟨y, hy, hf⟩
  have hy' : e.symm y ∈ Aᶜ := fun he => hy ⟨_, he, e.apply_symm_apply y⟩
  apply hx.2
  refine ⟨e.symm y, hy', ?_⟩
  have heq : e '' Aᶜ = (e '' A)ᶜ := e.toEquiv.image_compl A
  have hm : e x ∈ e '' frontier (connectedComponentIn Aᶜ (e.symm y)) := by
    rwa [e.image_frontier, e.image_connectedComponentIn hy', heq, e.apply_symm_apply]
  exact (e.injective.mem_set_image).mp hm

lemma map_event {f g : Ω} (e : ℂ ≃ₜ ℂ) (h : MapsTo e (T f 1) (T g 1))
    (hf : f ∈ event) : g ∈ event := by
  intro htd
  apply hf
  intro C hC hc x hx y hy
  apply e.injective
  exact htd (e '' C) (image_subset_iff.mpr fun _ hz => map_buried e h (hC hz))
    (hc.image _ e.continuous.continuousOn) (mem_image_of_mem e hx) (mem_image_of_mem e hy)

lemma recover (S : Set ℂ) {x : ℂ} (hx : x ∈ S) :
    closure (connectedComponentIn S x) ∩ S = connectedComponentIn S x := by
  have h := subset_inter (subset_closure (s := connectedComponentIn S x))
    (connectedComponentIn_subset S x)
  exact Subset.antisymm ((isPreconnected_connectedComponentIn.subset_closure h
    inter_subset_left).subset_connectedComponentIn (h (mem_connectedComponentIn hx))
      inter_subset_right) h

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

lemma transfer {f g : Ω} {a c u : ℝ} (hc : 0 < c) (hu : u ∈ I_unit)
    (hs : MapsTo (fun s => a + c*s) I_unit I_unit)
    (e : ℂ ≃ₜ ℂ) (he : ∀ s ∈ I_unit, X f (a + c*s) = e (X g s))
    (h : big g u) : big f (a + c*u) := by
  have hT : MapsTo e (T g 1) (T f 1) := by
    rintro _ ⟨s,ht,rfl⟩
    exact ⟨_,hs ht,he s ht⟩
  have hk := map_buried e hT
  have hd : MapsTo e (DComp g 1 (X g u)) (DComp f 1 (e (X g u))) :=
    fun _ h' => connectedComponentIn_mono _ (mapsTo_iff_image_subset.mp hk)
      (e.continuous.continuousOn.mapsTo_connectedComponentIn h.1 h')
  unfold big
  rw [he u hu]
  refine ⟨hk h.1, fun h' => h.2.1 (fun _ hx _ hy => e.injective (h' (hd hx) (hd hy))), ?_⟩
  let A := {s | s ∈ I_unit ∧ X f s ∈ DComp f 1 (e (X g u))}
  have hi : {s | s ∈ I_unit ∧ X g s ∈ DComp g 1 (X g u)} ⊆
      (c * ·) ⁻¹' ((a + ·) ⁻¹' A) := by
    rintro s ⟨hs',hm⟩
    exact ⟨hs hs', (he s hs').symm ▸ hd hm⟩
  have hp := lt_of_lt_of_le h.2.2 (measure_mono hi)
  change 0 < volume ((c * ·) ⁻¹' ((a + ·) ⁻¹' A)) at hp
  rw [Real.volume_preimage_mul_left hc.ne', measure_preimage_add] at hp
  exact pos_of_ne_zero (fun h0 => hp.ne' (by rw [show volume A = 0 from h0, mul_zero]))

def width (t : ℝ) := min t (1-t)
def start (t : ℝ) := t - width t/2
def centered (t : ℝ) (f : Ω) :=
  scaleMap2 (width t).toNNReal (shiftMap2 (start t).toNNReal f)

lemma width_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < width t :=
  lt_min ht.1 (sub_pos.mpr ht.2)

lemma centered_big {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {f : Ω}
    (h : big (centered t f) (1/2)) : big f t := by
  have hc := width_pos ht
  have hc1 : width t ≤ t := min_le_left _ _
  have hc2 : width t ≤ 1-t := min_le_right _ _
  have ha : 0 ≤ start t := by unfold start; linarith
  have hs : MapsTo (fun s => start t + width t * s) I_unit I_unit := by
    intro s h'
    exact ⟨add_nonneg ha (mul_nonneg hc.le h'.1), by
      unfold start; nlinarith [mul_le_of_le_one_right hc.le h'.2]⟩
  let b : ℂ := Real.sqrt (width t)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  let e := (Homeomorph.mulLeft₀ b hb).trans (Homeomorph.addLeft (X f (start t)))
  have he (s : ℝ) (hs' : s ∈ I_unit) : X f (start t + width t * s) = e (X (centered t f) s) := by
    change _ = X f (start t) + b * X (centered t f) s
    rw [centered, X_scaleMap2 _ _ hs'.1, Real.coe_toNNReal _ hc.le,
      X_shiftMap2 _ _ (mul_nonneg hc.le hs'.1), Real.coe_toNNReal _ ha, ← mul_assoc,
      mul_inv_cancel₀ hb, one_mul, add_sub_cancel]
  have H := transfer hc (by norm_num [I_unit] : (1/2:ℝ) ∈ I_unit) hs e he h
  rwa [show start t + width t * (1/2) = t by unfold start; ring] at H

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
noncomputable section

def glue (z : Ω × Ω) := scaleMap2 2 (paste 1 z.1 z.2)

lemma either_window (f g : Ω) (hg : X g 0 = 0) (hw : f ∈ event ∨ g ∈ event) :
    glue (f,g) ∈ event := by
  let e := Homeomorph.mulLeft₀ ((Real.sqrt 2)⁻¹ : ℂ) (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  rcases hw with h | h
  · refine map_event e ?_ h
    rintro _ ⟨t, ht, rfl⟩
    have hm : t / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨t/2,hm,?_⟩
    simp only [glue, X_scaleMap2 _ _ hm.1, NNReal.coe_ofNat, mul_div_cancel₀ t
      (by norm_num : (2:ℝ) ≠ 0), X_paste_before (t := 1) (by simpa using ht.2 : t ≤ (↑(1:ℝ≥0):ℝ))]
    rfl
  · refine map_event ((Homeomorph.addLeft (X f 1)).trans e) ?_ h
    rintro _ ⟨t, ht, rfl⟩
    have hm : (1+t)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨_,hm,?_⟩
    rw [glue, X_scaleMap2 _ _ hm.1, NNReal.coe_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have ha := X_paste_after (t := 1) ht.1 f g hg
    rw [NNReal.coe_one] at ha
    rw [ha]
    rfl

theorem outer_zero_one {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    (P.prod P) event = 0 ∨ (P.prod P) event = 1 := by
  let μ := P.prod P
  have hp : MeasurePreserving glue (μ.prod μ) μ :=
    (measurePreserving_scaleMap2 hb (by norm_num : (2:ℝ≥0) ≠ 0)).comp (paste_preserving hb 1)
  obtain ⟨R,_,hi,hr,he⟩ := outer_sections hp event
  have hl : (fun _ => μ.real event) ≤ᵐ[μ] R :=
    Eventually.of_forall fun f =>
      (outer_mono ((ae_X_zero hb).mono fun g hg h => either_window f g hg (.inr h))).trans (hr f)
  have heq := (integral_eq_iff_of_ae_le (integrable_const _) hi hl).mp
    (by rw [he, integral_const, probReal_univ, one_smul])
  by_cases h : μ event = 0
  · exact .inl h
  right
  have hx : ∃ f ∈ event, μ.real event = R f := by
    by_contra! hn
    exact h (measure_mono_null (fun f hf => hn f hf) (ae_iff.mp heq))
  obtain ⟨f,hf,hf'⟩ := hx
  have hu : μ.real univ ≤ μ.real event := by
    rw [hf']
    exact (outer_mono ((ae_X_zero hb).mono fun g hg _ => either_window f g hg (.inl hf))).trans (hr f)
  rw [probReal_univ] at hu
  exact le_antisymm prob_le_one ((ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (measure_ne_top μ event)).mp (by rw [ENNReal.toReal_one]; exact hu))

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

lemma measurable_centered : Measurable (fun z : Ω × ℝ => centered z.2 z.1) := by
  have hw : Continuous (fun z : Ω × ℝ => (width z.2).toNNReal) := by unfold width; fun_prop
  have ha : Continuous (fun z : Ω × ℝ => (start z.2).toNNReal) := by unfold start width; fun_prop
  have H (q : Ω × ℝ → F) (hq : Continuous q) :
      Measurable (fun z => scaleMap (width z.2).toNNReal (shiftMap (start z.2).toNNReal (q z))) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro u
    exact ((Real.continuous_sqrt.comp (NNReal.continuous_coe.comp hw)).measurable.inv).mul
      ((continuous_eval.comp (hq.prodMk (ha.add (hw.mul continuous_const)))).sub
        (continuous_eval.comp (hq.prodMk ha))).measurable
  exact (H _ continuous_fst.fst).prodMk (H _ continuous_fst.snd)

variable {P : Measure F} [IsProbabilityMeasure P]

lemma centered_law (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    MeasurePreserving (centered t) (P.prod P) (P.prod P) :=
  (measurePreserving_scaleMap2 hb (Real.toNNReal_pos.mpr (width_pos ht)).ne').comp
    (measurePreserving_shiftMap2 hb _)

/-- Only a single conull midpoint event is needed for both time quantifiers. -/
lemma centered_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {p : Ω → ℝ → Prop} (h : ∀ᵐ f ∂P.prod P, p f (1/2))
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, ∀ f, p (centered t f) (1/2) → p f t) :
    (∀ t ∈ Ioo (0:ℝ) 1, ∀ᵐ f ∂P.prod P, p f t) ∧
    (∀ᵐ f ∂P.prod P, ∀ᵐ t ∂L_real.restrict I_unit, p f t) := by
  refine ⟨fun t ht => ((centered_law hb ht).quasiMeasurePreserving.ae h).mono
    (hw t ht), ?_⟩
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hi : ∀ᵐ t ∂L_real.restrict I_unit, t ∈ Ioo (0:ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have he : ∀ᵐ f ∂P.prod P, ∀ᵐ t ∂L_real.restrict I_unit, centered t f ∉ N := by
    apply (Measure.ae_ae_comm (p := fun f t => centered t f ∉ N)
      (hm.compl.preimage measurable_centered)).mpr
    exact hi.mono fun _ ht => (centered_law hb ht).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp hn)
  filter_upwards [he] with f hf
  filter_upwards [hi,hf] with t ht htf
  exact hw t ht f (Classical.byContradiction fun hh => htf (hN hh))

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets

lemma big_event {f : Ω} {t : ℝ} (h : big f t) : f ∈ event := by
  intro hd
  exact h.2.1 (hd _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn)

/-- It suffices to settle the midpoint in the outer-probability-one case. -/
theorem reduction {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (midpoint : (P.prod P) event = 1 → ∀ᵐ f ∂P.prod P, big f (1/2)) :
    let μ := P.prod P
    NullMeasurableSet event μ ∧ (μ event = 0 ∨ (μ event = 1 ∧
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ᵐ f ∂μ, big f t) ∧
      (∀ᵐ f ∂μ, ∀ᵐ t ∂L_real.restrict I_unit, big f t))) := by
  intro μ
  rcases outer_zero_one hb with hz | ho
  · exact ⟨.of_null hz, .inl hz⟩
  have hm := midpoint ho
  have hn : μ eventᶜ = 0 := ae_iff.mp (hm.mono fun _ h => big_event h)
  have hmeas : NullMeasurableSet event μ := by
    simpa only [compl_compl] using (NullMeasurableSet.of_null hn).compl
  exact ⟨hmeas, .inr ⟨ho, centered_ae hb hm (fun _ ht _ => centered_big ht)⟩⟩

end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal symmDiff
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux

lemma hull_avoid {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    [T2Space X] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.InnerRegularCompactLTTop] {f : X → Y} (hf : Continuous f) (hp : MeasurePreserving f μ ν)
    {A : Set X} (ha : MeasurableSet A) (D : Set Y) (hs : ∀ x ∈ A, f x ∉ D) :
    μ (A ∩ (f ⁻¹' toMeasurable ν D)) = 0 := by
  by_contra he
  obtain ⟨K,hk,hc,hpos⟩ := (ha.inter (hp.measurable (measurableSet_toMeasurable ν D))).exists_lt_isCompact_of_ne_top
    (measure_ne_top μ _) (pos_of_ne_zero he)
  have hm := (hc.image hf).isClosed.measurableSet
  have hsub : f '' K ⊆ toMeasurable ν D := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hk hx).2
  have heq : D ∩ f '' K = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨hd,x,hx,rfl⟩
    exact hs x (hk hx).1 hd
  have hzero := Measure.measure_toMeasurable_inter hm (measure_ne_top ν D)
  rw [inter_eq_self_of_subset_right hsub,heq,measure_empty] at hzero
  exact hpos.ne' (measure_mono_null (subset_preimage_image f K)
    ((hp.measure_preimage hm.nullMeasurableSet).trans hzero))

end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal symmDiff
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FiniteContactAux
noncomputable section

abbrev Trip := Ω × Ω × Ω
def joined (a c : ℝ≥0) (z : Trip) : Ω := paste a z.2.1 (paste c z.1 z.2.2)

lemma joined_cont : Continuous (fun z : (ℝ≥0 × ℝ≥0) × Trip => joined z.1.1 z.1.2 z.2) :=
  paste_cont.comp (continuous_fst.fst.prodMk (continuous_snd.snd.fst.prodMk
    (paste_cont.comp (continuous_fst.snd.prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd.snd)))))

def joinMap (a c : ℝ≥0) : C(Trip, Ω) :=
  ⟨joined a c, joined_cont.comp ((continuous_const (y := (a,c))).prodMk continuous_id)⟩

lemma joined_law {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P) (a c : ℝ≥0) :
    let μ := P.prod P
    MeasurePreserving (joinMap a c) (μ.prod (μ.prod μ)) μ := by
  intro μ
  have hr := measurePreserving_prodAssoc μ μ μ
  have hs : MeasurePreserving (fun z : Trip => (z.2.1, z.1, z.2.2))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    hr.comp ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μ)).comp
      (MeasurePreserving.symm _ hr))
  exact (paste_preserving hb a).comp (((MeasurePreserving.id μ).prod (paste_preserving hb c)).comp hs)

lemma joined_zero (a : ℝ≥0) (z : Trip) : joinMap a 0 z = paste a z.2.1 z.2.2 := by
  apply Prod.ext <;> ext t <;>
    simp [joinMap,joined,paste,graft]

lemma joined_tendsto (a : ℝ≥0 → ℝ≥0) (ha : Continuous a) :
    Tendsto (fun c => joinMap (a c) c) (𝓝[>] 0) (𝓝 (joinMap (a 0) 0)) := by
  have hc : Continuous (fun c => joinMap (a c) c) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ≥0 × Trip => joined (a z.1) z.1 z.2)
    have h' : Continuous (fun z : ℝ≥0 × Trip => ((a z.1,z.1),z.2)) :=
      ((ha.comp continuous_fst).prodMk continuous_fst).prodMk continuous_snd
    have hcomp := joined_cont.comp h'
    simp only [Function.comp_def] at hcomp
    exact hcomp
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal symmDiff
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FiniteContactAux
noncomputable section

lemma small_window {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {a : ℝ≥0 → ℝ≥0} (ha : Continuous a) (D : Set Ω)
    {p : ℝ≥0∞} (hp : 0 < p)
    (h : ∀ᶠ c in 𝓝[>] (0:ℝ≥0), ∃ A : Set Ω, MeasurableSet A ∧
      p ≤ (P.prod P) A ∧ ∀ z : Trip, z.1 ∈ A → joinMap (a c) c z ∉ D) :
    (P.prod P) D = 0 := by
  let μ := P.prod P
  let ν := μ.prod (μ.prod μ)
  let H := toMeasurable μ D
  let F (c : ℝ≥0) := joinMap (a c) c ⁻¹' H
  have hm : MeasurableSet H := measurableSet_toMeasurable _ _
  let : TopologicalSpace.IsCompletelyPseudoMetrizableSpace Ω := inferInstance
  let : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Ω × Ω) :=
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace.prod
  have hlim : Tendsto (fun c => ν (F c ∆ F 0)) (𝓝[>] (0:ℝ≥0)) (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero (joined_tendsto a ha)
      (Eventually.of_forall fun c => joined_law hb (a c) c) (joined_law hb (a 0) 0)
      hm.nullMeasurableSet (measure_ne_top μ _)
  by_contra hn
  have hpos : 0 < p * μ D := ENNReal.mul_pos hp.ne' hn
  obtain ⟨c, ⟨A,hA,hpA,hs⟩, hlt⟩ := (h.and (hlim.eventually (gt_mem_nhds hpos))).exists
  let B : Set Trip := Prod.fst ⁻¹' A
  have hzero : ν (B ∩ F c) = 0 := hull_avoid (joinMap (a c) c).continuous
    (joined_law hb (a c) c) (hA.preimage measurable_fst) D hs
  have he : B ∩ F 0 = A ×ˢ ((fun z : Ω × Ω => paste (a 0) z.1 z.2) ⁻¹' H) := by
    ext z
    simp only [B, F, mem_inter_iff, mem_preimage, joined_zero, mem_prod]
  have hm' : ν (B ∩ F 0) = μ A * μ D := by
    rw [he, Measure.prod_prod, (paste_preserving hb (a 0)).measure_preimage hm.nullMeasurableSet,
      measure_toMeasurable]
  have hu : B ∩ F 0 ⊆ (B ∩ F c) ∪ (F c ∆ F 0) := by
    rintro z ⟨hz,hz'⟩
    by_cases he' : z ∈ F c
    · exact .inl ⟨hz,he'⟩
    exact .inr (mem_symmDiff.mpr (.inr ⟨hz',he'⟩))
  have hbnd := (measure_mono (μ := ν) hu).trans (measure_union_le _ _)
  rw [hm',hzero,zero_add] at hbnd
  exact hlt.not_ge ((mul_le_mul_left hpA _).trans hbnd)

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
noncomputable section

lemma inside_join (a c : ℝ≥0) (hc : 0 < (c:ℝ)) (z : Trip) (hz : X z.1 0 = 0)
    (s : ℝ) (hs : s ∈ I_unit) :
    X (joinMap a c z) (a + (c:ℝ)*s) =
      X z.2.1 a + (Real.sqrt (c:ℝ) : ℂ) * X (scaleMap2 c z.1) s := by
  have he : X (paste c z.1 z.2.2) 0 = 0 := (X_paste_before c.2 _ _).trans hz
  have hn : (Real.sqrt (c:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  change X (paste a z.2.1 (paste c z.1 z.2.2)) _ = _
  rw [X_paste_after (mul_nonneg hc.le hs.1) _ _ he,
    X_paste_before (mul_le_of_le_one_right hc.le hs.2), X_scaleMap2 _ _ hs.1, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul]

lemma scaled_sample {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {A : Set Ω} (ha : MeasurableSet A) (c : ℝ≥0) (hc : 0 < c) :
    ∃ B : Set Ω, MeasurableSet B ∧ (P.prod P) A ≤ (P.prod P) B ∧
      ∀ f ∈ B, X f 0 = 0 ∧ scaleMap2 c f ∈ A := by
  have he : ∀ᵐ f ∂P.prod P, X f 0 = 0 := ae_X_zero hb
  refine ⟨{f | X f 0 = 0} ∩ (scaleMap2 c ⁻¹' A),
    (measurableSet_eq_fun (measurable_X_eval 0) measurable_const).inter
      (ha.preimage (measurable_scaleMap2 _)),?_,fun _ h => h⟩
  rw [← (measurePreserving_scaleMap2 hb hc.ne').measure_preimage ha.nullMeasurableSet]
  exact measure_mono_ae (he.mono fun _ h h' => ⟨h,h'⟩)

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux ExcursionsPosLoop ExcursionsGridLoop
noncomputable section

def touches (t δ : ℝ) (f : Ω) : Prop :=
  ∃ y : ℂ, y ∉ T f 1 ∧ δ ≤ dist y (X f t) ∧
    X f t ∈ closure (connectedComponentIn (T f 1)ᶜ y)

lemma loop_excludes (a c : ℝ≥0) (hc : 0 < (c:ℝ)) (hac : (a:ℝ)+c ≤ 1)
    (z : Trip) (hz : X z.1 0 = 0) (hg : scaleMap2 c z.1 ∈ GoodLoop)
    {δ : ℝ} (hd : 15 * Real.sqrt (c:ℝ) ≤ δ) :
    ¬ touches a δ (joinMap a c z) := by
  let f := joinMap a c z
  let S := T f 1
  let x := X f a
  let b := Real.sqrt (c:ℝ)
  have hb : 0 < b := Real.sqrt_pos.mpr hc
  have hx : x = X z.2.1 a := X_paste_before (le_refl (a:ℝ)) _ _
  rintro ⟨y,hy,hy',hcl⟩
  let U := connectedComponentIn Sᶜ y
  have hyU : y ∈ U := mem_connectedComponentIn (show y ∈ Sᶜ from hy)
  have hconn : IsConnected (insert x U) :=
    ⟨⟨x,mem_insert _ _⟩, isPreconnected_connectedComponentIn.subset_closure
      (subset_insert x U) (insert_subset hcl subset_closure)⟩
  let φ (w : ℂ) := (w-x)/(b:ℂ)
  have hφ : Continuous φ := (continuous_id.sub continuous_const).div_const _
  have hyφ : 15 ≤ ‖φ y‖ := by
    unfold φ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, ← dist_eq_norm, le_div_iff₀ hb]
    exact hd.trans hy'
  have hloop : IsCorridorCurve (X (scaleMap2 c z.1)) 1 :=
    isCorridorCurve_of_close_targetLoop fun s hs => (hg s hs).trans_lt (by norm_num)
  obtain ⟨_, ⟨w,hw,rfl⟩,hne,s,hs,he⟩ :=
    corridor_curve_separates (continuous_X _) hloop (hconn.image _ hφ.continuousOn)
      ⟨x,mem_insert _ _,by simp [φ]⟩ (mem_image_of_mem φ (mem_insert_of_mem x hyU)) hyφ
  have hwU : w ∈ U := (mem_insert_iff.mp hw).resolve_left (fun e => hne (by simp [φ,e]))
  apply (connectedComponentIn_subset Sᶜ y hwU)
  refine ⟨(a:ℝ)+(c:ℝ)*s, ⟨add_nonneg a.2 (mul_nonneg hc.le hs.1),
    (add_le_add_right (mul_le_of_le_one_right hc.le hs.2) _).trans hac⟩, ?_⟩
  rw [inside_join a c hc z hz s hs, he, ← hx]
  change x + (b:ℂ) * ((w-x)/(b:ℂ)) = w
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne'),add_sub_cancel]

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets ExcursionsPosLoop

variable {P : Measure F} [IsProbabilityMeasure P]

lemma no_touch (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t δ : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᵐ f ∂P.prod P, ¬ touches t δ f := by
  let a : ℝ≥0 := ⟨t,ht.1⟩
  have hcont : Continuous (fun c : ℝ≥0 => 15 * Real.sqrt (c:ℝ)) := by fun_prop
  have hl : Continuous (fun c : ℝ≥0 => t+(c:ℝ)) := by fun_prop
  apply (measure_eq_zero_iff_ae_notMem (s := {f | touches t δ f})).mp
  apply small_window hb (a := fun _ => a) continuous_const _ (pos_prob_goodLoop hb)
  have hsmall : ∀ᶠ c : ℝ≥0 in 𝓝 0, 15 * Real.sqrt (c:ℝ) < δ :=
    (hcont.tendsto 0).eventually (gt_mem_nhds (by simpa using hd))
  have hfit : ∀ᶠ c : ℝ≥0 in 𝓝 0, t+(c:ℝ) < 1 :=
    (hl.tendsto 0).eventually (gt_mem_nhds (by simpa using ht.2))
  filter_upwards [self_mem_nhdsWithin, (hsmall.and hfit).filter_mono nhdsWithin_le_nhds]
    with c hc hc'
  obtain ⟨B,hB,hp,hg⟩ := scaled_sample hb measurableSet_GoodLoop c hc
  exact ⟨B,hB,hp,fun z hz => loop_excludes a c hc hc'.2.le z (hg _ hz).1 (hg _ hz).2 hc'.1.le⟩

theorem buried (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∀ᵐ f ∂P.prod P, X f t ∈ KSet (T f 1) := by
  have H : ∀ᵐ f ∂P.prod P, ∀ n : ℕ, ¬ touches t (1 / ((n:ℝ)+1)) f :=
    ae_all_iff.mpr fun _ => no_touch hb ht (by positivity)
  filter_upwards [H] with f hf
  have hx : X f t ∈ T f 1 := ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩
  refine ⟨hx, ?_⟩
  rintro ⟨y, hy, he⟩
  have hd : 0 < dist y (X f t) := dist_pos.mpr (fun h => hy (h.symm ▸ hx))
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  exact hf n ⟨y,hy,hn.le,he.1⟩

end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P]

lemma midpoint_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {A : Set Ω} (ha : MeasurableSet A) (hp : 0 < (P.prod P) A)
    (hg : ∀ f ∈ A, big f (1/2)) :
    ∀ᵐ f ∂P.prod P, big f (1/2) := by
  let a (c : ℝ≥0) := (1-c)/2
  apply ae_iff.mpr
  apply small_window hb (a := a) (by unfold a; fun_prop) _ hp
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ≥0) < 1 by norm_num))] with c hc hc1
  have hcp : 0 < c := hc
  have hcr : 0 < (c:ℝ) := hcp
  have hc1' : (c:ℝ) < 1 := by exact_mod_cast hc1
  have ha' : (a c : ℝ) = (1-(c:ℝ))/2 := by
    unfold a
    rw [NNReal.coe_div, NNReal.coe_sub hc1.le, NNReal.coe_one, NNReal.coe_ofNat]
  obtain ⟨B,hB,hB',hs⟩ := scaled_sample hb ha c hcp
  refine ⟨B,hB,hB',?_⟩
  intro z hz
  have hz' := hs _ hz
  have htime : MapsTo (fun s => (a c:ℝ) + (c:ℝ)*s) I_unit I_unit := by
    intro s h
    exact ⟨add_nonneg (a c).2 (mul_nonneg hcr.le h.1),
      by linarith [mul_le_of_le_one_right hcr.le h.2]⟩
  let b : ℂ := Real.sqrt (c:ℝ)
  have hb' : b ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hcr).ne'
  let e := (Homeomorph.mulLeft₀ b hb').trans (Homeomorph.addLeft (X z.2.1 (a c)))
  have H := transfer hcr (by norm_num [I_unit] : (1/2:ℝ) ∈ I_unit) htime e
    (inside_join (a c) c hcr z hz'.1) (hg _ hz'.2)
  rw [show (a c:ℝ) + (c:ℝ)*(1/2) = 1/2 by linarith] at H
  exact fun hn => hn H

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P]

lemma point_mass_zero (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ f ∂P.prod P, occMass f 1 {X f t} = 0 := by
  let H (f : Ω) (s : ℝ) := ¬ (s ∈ I_unit ∧ X f s = X f t)
  have hm : MeasurableSet {z : Ω × ℝ | H z.1 z.2} :=
    ((measurableSet_Icc.preimage measurable_snd).inter
      (measurableSet_eq_fun measurable_X_uncurry ((measurable_X_eval t).comp measurable_fst))).compl
  suffices h : ∀ᵐ f ∂P.prod P, ∀ᵐ s ∂L_real, H f s from
    h.mono fun _ hf => measure_eq_zero_iff_ae_notMem.mpr hf
  apply (Measure.ae_ae_comm hm).mpr
  filter_upwards [L_real.ae_ne t] with s hs
  by_cases h : s ∈ I_unit
  · rcases lt_or_gt_of_ne hs with hst | hts
    · filter_upwards [ae_point_notMem_past hb h.1 (le_refl s) hst] with f hf
      exact fun e => hf ⟨s,⟨le_rfl,le_rfl⟩,e.2⟩
    filter_upwards [ae_point_notMem_future hb ht hts (le_refl s)] with f hf
    exact fun e => hf ⟨s,⟨le_rfl,le_rfl⟩,e.2⟩
  exact Eventually.of_forall fun _ e => h e.1

def occupied (f : Ω) := 0 < occMass f 1 (DComp f 1 (X f (1/2)))

lemma big_of_occupied (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, occupied f → big f (1/2) := by
  filter_upwards [point_mass_zero hb (by norm_num : (0:ℝ) ≤ 1/2)] with f hf h
  have hx : X f (1/2) ∈ KSet (T f 1) := by
    by_contra hh
    have he : DComp f 1 (X f (1/2)) = ∅ := connectedComponentIn_eq_empty hh
    unfold occupied at h
    rw [he] at h
    simp [occMass] at h
  refine ⟨hx,fun hs => ?_,h⟩
  have he := hs.eq_singleton_of_mem (mem_connectedComponentIn hx)
  exact h.ne' (by rw [he]; exact hf)

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets

def Witness (μ : Measure Ω) : Prop := ∃ A : Set Ω,
  MeasurableSet A ∧ 0 < μ A ∧ ∀ f ∈ A, occupied f

theorem witness_iff {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    Witness (P.prod P) ↔ ∀ᵐ f ∂P.prod P, big f (1/2) := by
  let μ := P.prod P
  constructor
  · rintro ⟨A,ha,hp,hs⟩
    obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp (big_of_occupied hb))
    have he : ∀ᵐ f ∂μ, f ∉ N := measure_eq_zero_iff_ae_notMem.mp hn
    have heq : A \ N =ᵐ[μ] A := he.mono fun _ h => ⟨fun e => e.1,fun e => ⟨e,h⟩⟩
    have hp' : 0 < μ (A \ N) := by rw [measure_congr heq]; exact hp
    apply midpoint_ae hb (ha.inter hm.compl) hp'
    exact fun f h => Classical.byContradiction fun hh =>
      h.2 (hN (fun e => hh (e (hs f h.1))))
  · intro h
    obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    have h1 : μ Nᶜ = 1 := (prob_compl_eq_one_iff hm).mpr hn
    exact ⟨Nᶜ,hm.compl,show 0 < μ Nᶜ by rw [h1]; exact zero_lt_one,
      fun f hf => (show big f (1/2) from Classical.byContradiction fun hh => hf (hN hh)).2.2⟩

/-- Exact remaining implication for each Brownian law. -/
def Criterion : Prop := ∀ P : Measure F, IsProbabilityMeasure P →
  IsBrownianReal (fun t (x : F) => x t) P →
  (P.prod P) event = 1 → Witness (P.prod P)

end Conjectures.BrownianBuriedPoints.ApproachRootAux
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from the RootDichotomy scratch reductions and the Goldbach community
BrownianBuriedPoints modules under Apache-2.0.
-/

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def segment (a c : ℝ) (f : Ω) : Ω := scaleMap2 c.toNNReal (shiftMap2 a.toNNReal f)

lemma segment_cont (a c : ℝ) : Continuous (segment a c) := by
  have h : Continuous (fun f : F => scaleMap c.toNNReal (shiftMap a.toNNReal f)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : F × ℝ≥0 => (Real.sqrt (c.toNNReal : ℝ))⁻¹ *
      (z.1 (a.toNNReal + c.toNNReal * z.2) - z.1 a.toNNReal))
    exact continuous_const.mul ((continuous_eval.comp (continuous_fst.prodMk
      (continuous_const.add (continuous_const.mul continuous_snd)))).sub
      (continuous_eval.comp (continuous_fst.prodMk continuous_const)))
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

lemma segment_sim {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (f : Ω) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ s ∈ I_unit, X f (a+c*s) = e (X (segment a c f) s) := by
  let b : ℂ := Real.sqrt c
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  refine ⟨(Homeomorph.mulLeft₀ b hb).trans (Homeomorph.addLeft (X f a)), ?_⟩
  intro s hs
  change _ = X f a + b * X (segment a c f) s
  rw [segment, X_scaleMap2 _ _ hs.1, Real.coe_toNNReal _ hc.le,
    X_shiftMap2 _ _ (mul_nonneg hc.le hs.1), Real.coe_toNNReal _ ha, ← mul_assoc,
    mul_inv_cancel₀ hb, one_mul, add_sub_cancel]

lemma segment_K {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hl : a+c ≤ 1)
    {f : Ω} {e : ℂ ≃ₜ ℂ} (he : ∀ s ∈ I_unit, X f (a+c*s) = e (X (segment a c f) s)) :
    MapsTo e (KSet (T (segment a c f) 1)) (KSet (T f 1)) := by
  apply map_buried
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨a+c*s,⟨add_nonneg ha (mul_nonneg hc.le hs.1),
    (add_le_add_right (mul_le_of_le_one_right hc.le hs.2) _).trans hl⟩,he s hs⟩

lemma buried_times {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, ∀ᵐ t ∂L_real.restrict I_unit, X f t ∈ KSet (T f 1) := by
  apply (centered_ae hb (p := fun f t => X f t ∈ KSet (T f 1))
    (buried hb (by norm_num)) ?_).2
  intro t ht f h
  have hc := width_pos ht
  have ha : 0 ≤ start t := by unfold start; linarith [show width t ≤ t from min_le_left _ _]
  have hl : start t + width t ≤ 1 := by
    unfold start; linarith [show width t ≤ 1-t from min_le_right _ _]
  obtain ⟨e,he⟩ := segment_sim ha hc f
  have hh := segment_K ha hc hl he h
  change e (X (segment (start t) (width t) f) (1/2)) ∈ KSet (T f 1) at hh
  rwa [← he (1/2) (by norm_num [I_unit]), show start t + width t * (1/2) = t by
    unfold start; ring] at hh

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

structure Marked (μ : Measure Ω) where
  H : Ω → Set ℂ
  closed : ∀ f, IsClosed (H f)
  hit : ∀ U : Set ℂ, IsOpen U → MeasurableSet {f | (H f ∩ U).Nonempty}
  version : ∀ᵐ f ∂μ, H f = closure (DComp f 1 (X f (1/2)))

lemma Marked.graph {μ : Measure Ω} (m : Marked μ) :
    MeasurableSet {z : Ω × ℝ | X z.1 z.2 ∈ m.H z.1} := by
  let B (U : Set ℂ) := {z : Ω × ℝ | X z.1 z.2 ∈ U ∧ ¬ (m.H z.1 ∩ U).Nonempty}
  have he : {z : Ω × ℝ | X z.1 z.2 ∈ m.H z.1}ᶜ = ⋃ U ∈ countableBasis ℂ, B U := by
    ext z
    constructor
    · intro hz
      obtain ⟨U,hU,hx,hs⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
        (show X z.1 z.2 ∈ (m.H z.1)ᶜ from hz) (m.closed z.1).isOpen_compl
      exact mem_biUnion hU ⟨hx,fun ⟨_,hy,hy'⟩ => hs hy' hy⟩
    · intro hz
      obtain ⟨U,_,hx,hn⟩ := mem_iUnion₂.mp hz
      exact fun hy => hn ⟨_,hy,hx⟩
  apply MeasurableSet.of_compl
  rw [he]
  refine MeasurableSet.biUnion (countable_countableBasis ℂ) fun U hU => ?_
  have ho := (isBasis_countableBasis ℂ).isOpen hU
  exact (ho.measurableSet.preimage measurable_X_uncurry).inter
    ((m.hit U ho).compl.preimage measurable_fst)

variable {P : Measure F} [IsProbabilityMeasure P]

lemma Marked.mass_eq (m : Marked (P.prod P))
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, occMass f 1 (m.H f) = occMass f 1 (DComp f 1 (X f (1/2))) := by
  filter_upwards [m.version, buried_times hb, buried hb (by norm_num : (1/2:ℝ) ∈ Ico (0:ℝ) 1)]
    with f hf ht hx
  rw [hf]
  have hc := recover _ hx
  apply measure_congr
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp ht] with t h
  constructor
  · rintro ⟨hi,hy⟩
    exact ⟨hi,hc.subset (show X f t ∈ closure (DComp f 1 (X f (1/2))) ∩ KSet (T f 1)
      from ⟨hy,h hi⟩)⟩
  · exact fun ⟨hi,hy⟩ => ⟨hi,subset_closure hy⟩

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def pair (u v : ℝ) : Set Ω := {f | X f v ∈ DComp f 1 (X f u)}

variable {P : Measure F} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma Marked.measurable_mass (m : Marked (P.prod P)) :
    Measurable (fun f => occMass f 1 (m.H f)) := by
  let A : Set (Ω × ℝ) := {z | z.2 ∈ I_unit ∧ X z.1 z.2 ∈ m.H z.1}
  have ha : MeasurableSet A := (measurableSet_Icc.preimage measurable_snd).inter m.graph
  have he : (fun f => occMass f 1 (m.H f)) = (fun f => L_real (Prod.mk f ⁻¹' A)) := rfl
  rw [he]
  exact measurable_measure_prodMk_left ha

lemma Marked.occupation (m : Marked (P.prod P))
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    NullMeasurableSet {f | occupied f} (P.prod P) := by
  have hm : MeasurableSet {f | 0 < occMass f 1 (m.H f)} :=
    measurableSet_lt measurable_const m.measurable_mass
  apply hm.nullMeasurableSet.congr
  filter_upwards [m.mass_eq hb] with f hf
  simp only [occupied,hf]

lemma Marked.no_pair (m : Marked (P.prod P))
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hw : ¬ Witness (P.prod P)) :
    ∀ᵐ t ∂L_real, t ∈ I_unit → (P.prod P) (pair (1/2) t) = 0 := by
  obtain ⟨A,ha,hm,he⟩ := (m.occupation hb).exists_measurable_subset_ae_eq
  have hzero : (P.prod P) A = 0 := by
    by_contra hn
    exact hw ⟨A,hm,pos_of_ne_zero hn,fun _ hf => ha hf⟩
  have h1 : ∀ᵐ f ∂P.prod P, ∀ᵐ t ∂L_real, ¬(t ∈ I_unit ∧ X f t ∈ m.H f) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero,he,m.mass_eq hb] with f hf he' hmass
    have hn : ¬ occupied f := fun h => hf (he'.mpr h)
    exact measure_eq_zero_iff_ae_notMem.mp (show occMass f 1 (m.H f) = 0 by
      rw [hmass]; exact nonpos_iff_eq_zero.mp (not_lt.mp hn))
  have h2 := (Measure.ae_ae_comm (p := fun f t => ¬(t ∈ I_unit ∧ X f t ∈ m.H f))
    ((measurableSet_Icc.preimage measurable_snd).inter m.graph).compl).mp h1
  filter_upwards [h2] with t ht hi
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ht,m.version] with f hf he' hp
  apply hf
  exact ⟨hi,by rw [he']; exact subset_closure hp⟩

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets

lemma pullback_null {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Ω}
    (hc : Continuous f) (hm : MeasurePreserving f μ μ)
    {A B : Set Ω} (h : f ⁻¹' A ⊆ B) (hn : μ B = 0) : μ A = 0 := by
  obtain ⟨N,hs,hm',hz⟩ := exists_measurable_superset_of_null hn
  have he := hull_avoid hc hm hm'.compl A (fun _ hx ha => hx (hs (h ha)))
  have hu : f ⁻¹' toMeasurable μ A ⊆ N ∪ (Nᶜ ∩ (f ⁻¹' toMeasurable μ A)) := by
    intro x hx
    by_cases hy : x ∈ N
    · exact .inl hy
    exact .inr ⟨hy,hx⟩
  have h0 := measure_mono_null hu (measure_union_null hz he)
  rwa [hm.measure_preimage (measurableSet_toMeasurable μ A).nullMeasurableSet,
    measure_toMeasurable] at h0

lemma pair_segment {a c u v : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hl : a+c ≤ 1)
    (hu : u ∈ I_unit) (hv : v ∈ I_unit) :
    segment a c ⁻¹' pair u v ⊆ pair (a+c*u) (a+c*v) := by
  intro f hf
  obtain ⟨e,he⟩ := segment_sim ha hc f
  have hk := segment_K ha hc hl he
  have hx : X (segment a c f) u ∈ KSet (T (segment a c f) 1) := by
    by_contra hn
    have he' : DComp (segment a c f) 1 (X (segment a c f) u) = ∅ :=
      connectedComponentIn_eq_empty hn
    exact (he'.subset hf).elim
  change X f (a+c*v) ∈ DComp f 1 (X f (a+c*u))
  rw [he u hu,he v hv]
  exact connectedComponentIn_mono _ (mapsTo_iff_image_subset.mp hk)
    (e.continuous.continuousOn.mapsTo_connectedComponentIn hx hf)

lemma pair_window_pos {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    {a c u v : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hl : a+c ≤ 1)
    (hu : u ∈ I_unit) (hv : v ∈ I_unit) (hp : 0 < (P.prod P) (pair u v)) :
    0 < (P.prod P) (pair (a+c*u) (a+c*v)) := by
  have hm : MeasurePreserving (segment a c) (P.prod P) (P.prod P) :=
    (measurePreserving_scaleMap2 hb (Real.toNNReal_pos.mpr hc).ne').comp
      (measurePreserving_shiftMap2 hb _)
  exact pos_of_ne_zero fun hn =>
    hp.ne' (pullback_null (segment_cont a c) hm (pair_segment ha hc hl hu hv) hn)

end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets

def Linked (μ : Measure Ω) : Prop :=
  ∃ u ∈ I_unit, ∃ v ∈ I_unit, u < v ∧ 0 < μ (pair u v)

theorem witness_of_linked {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (m : Marked (P.prod P)) (h : Linked (P.prod P)) : Witness (P.prod P) := by
  obtain ⟨u,hu,v,hv,huv,hp⟩ := h
  by_contra hn
  have hpos : 0 < L_real (Ioo (1/2:ℝ) (1/2+(v-u)/2)) := by
    rw [L_real,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  apply hpos.ne'
  apply measure_mono_null _ (ae_iff.mp (m.no_pair hb hn))
  intro t ht hbad
  have ht1 := ht.1
  have ht2 := ht.2
  let c := (t-1/2)/(v-u)
  let a := 1/2-c*u
  have hc : 0 < c := div_pos (sub_pos.mpr ht1) (sub_pos.mpr huv)
  have hcl : c < 1/2 := (div_lt_iff₀ (sub_pos.mpr huv)).mpr (by linarith)
  have ha : 0 ≤ a := by unfold a; linarith [mul_le_of_le_one_right hc.le hu.2]
  have hl : a+c ≤ 1 := by unfold a; linarith [mul_nonneg hc.le hu.1]
  have hwin := pair_window_pos hb ha hc hl hu hv hp
  have he : c*(v-u) = t-1/2 := div_mul_cancel₀ _ (sub_pos.mpr huv).ne'
  rw [show a+c*u = 1/2 by unfold a; ring, show a+c*v = t by unfold a; linarith] at hwin
  exact hwin.ne' (hbad ⟨by linarith,by linarith [hv.2,hu.1]⟩)

/-- This is sufficient even when the pair events begin as arbitrary sets. -/
theorem criterion_of_links
    (h : ∀ P : Measure F, IsProbabilityMeasure P →
      IsBrownianReal (fun t (x : F) => x t) P → (P.prod P) event = 1 →
      Nonempty (Marked (P.prod P)) ∧ Linked (P.prod P)) : Criterion := by
  intro P hP hb he
  obtain ⟨⟨m⟩,hl⟩ := h P hP hb he
  exact witness_of_linked hb.toIsPreBrownianReal m hl

end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_nhds_iff
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets IntersectionAux FiniteContactAux
noncomputable section

lemma blocked {C : Set ℂ} (hc : IsCompact C) (hp : IsPreconnected C)
    (hn : C.Nontrivial) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      ∃ p ∈ U ∩ Cᶜ, ∃ q ∈ U ∩ Cᶜ, Blocks U p q C := by
  have ho : ∃ x ∈ C, ∃ y ∈ C, ∃ d : Bool, (axis d x).re < (axis d y).re := by
    obtain ⟨x,hx,y,hy,hne⟩ := hn
    have he : ∃ d : Bool, (axis d x).re ≠ (axis d y).re := by
      by_contra! hh
      exact hne (Complex.ext (hh false) (by simpa [axis] using hh true))
    obtain ⟨d,hd⟩ := he
    exact (lt_or_gt_of_ne hd).elim (fun h => ⟨x,hx,y,hy,d,h⟩) fun h => ⟨y,hy,x,hx,d,h⟩
  obtain ⟨x,hx,y,hy,d,hlt⟩ := ho
  obtain ⟨a,hxa,hay⟩ := exists_rat_btwn hlt
  obtain ⟨b,hab,hby⟩ := exists_rat_btwn hay
  obtain ⟨R,hR⟩ := hc.bddAbove_image
    (continuous_abs.comp (Complex.continuous_im.comp (axis_continuous d))).continuousOn
  let p := point d a b (-R-1)
  let q := point d a b (R+1)
  have hlo (z) (hz : z ∈ C) : (axis d p).im < (axis d z).im := by
    unfold p
    rw [point_im]
    linarith [neg_le_abs (axis d z).im, show |(axis d z).im| ≤ R from hR (mem_image_of_mem _ hz)]
  have hhi (z) (hz : z ∈ C) : (axis d z).im < (axis d q).im := by
    unfold q
    rw [point_im]
    linarith [le_abs_self (axis d z).im, show |(axis d z).im| ≤ R from hR (mem_image_of_mem _ hz)]
  exact ⟨_,strip_open d a b,(strip_convex _ _ _).isPreconnected,
    p,⟨point_mem _ hab _,fun h => (hlo p h).false⟩,q,⟨point_mem _ hab _,fun h => (hhi q h).false⟩,
    strip_blocks hc hp hx hy hxa hby hlo hhi⟩

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_nhds_iff
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets IntersectionAux FiniteContactAux
noncomputable section

lemma local_block {C D : Set ℂ} (hc : IsCompact C) (hp : IsPreconnected C)
    (hn : C.Nontrivial) (hd : Dense Cᶜ) (hD : IsCompact D)
    {x y : ℂ} (hne : x ≠ y) :
    ∃ U : Set ℂ, IsOpen U ∧ ∃ p ∈ U ∩ Cᶜ, ∃ q ∈ U ∩ Cᶜ,
      Blocks U p q C ∧ (align x y p q).2 ≠ 0 ∧ MapsTo (aff (align x y p q)) D U := by
  obtain ⟨U,ho,hu,a,ha,b,hb,hn'⟩ := blocked hc hp hn
  by_contra h
  apply hn'
  have htr (p q s : ℂ) (hq : q ∈ connectedComponentIn (U \ C) p)
      (hs : s ∈ connectedComponentIn (U \ C) q) : s ∈ connectedComponentIn (U \ C) p := by
    rwa [connectedComponentIn_eq hq]
  refine preconnected_local hu hd htr ?_ ha hb
  intro z hz
  have hev := tubeAt hD ho (g := fun w : ℂ × ℂ => aff (align x y w.1 w.2))
    (by unfold aff align; dsimp; fun_prop (disch := exact sub_ne_zero.mpr hne.symm))
    (a := (z,z)) (fun t _ => by simpa [aff,align] using hz)
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨V,hV,hv,hz'⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) (inter_mem hs ht))
  refine ⟨V,hv,hz',?_⟩
  rintro p ⟨hp,hpg⟩ q ⟨hq,hqg⟩
  by_cases he : p = q
  · subst q
    exact mem_connectedComponentIn ⟨(hV hp).1,hpg⟩
  by_contra hn''
  exact h ⟨U,ho,p,⟨(hV hp).1,hpg⟩,q,⟨(hV hq).1,hqg⟩,hn'',
    div_ne_zero (sub_ne_zero.mpr (Ne.symm he)) (sub_ne_zero.mpr hne.symm),
    fun _ hz => @hst (p,q) ⟨(hV hp).2.1,(hV hq).2.2⟩ _ hz⟩

lemma block_ports {C U : Set ℂ} (hc : IsClosed C) (ho : IsOpen U) {p q : ℂ}
    (hp : p ∈ U ∩ Cᶜ) (hq : q ∈ U ∩ Cᶜ) (hb : Blocks U p q C) :
    ∃ r : ℝ, 0 < r ∧ ports U p q r C := by
  obtain ⟨a,ha,hpa⟩ := Metric.isOpen_iff.mp (ho.sdiff hc) p hp
  obtain ⟨b,hb',hqb⟩ := Metric.isOpen_iff.mp (ho.sdiff hc) q hq
  exact ⟨min a b,lt_min ha hb',hb,(ball_subset_ball (min_le_left _ _)).trans hpa,
    (ball_subset_ball (min_le_right _ _)).trans hqb⟩

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_nhds_iff
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets IntersectionAux FiniteContactAux
noncomputable section

lemma cross {C D : Set ℂ} (hc : IsCompact C) (hp : IsPreconnected C)
    (hn : C.Nontrivial) (hd : Dense Cᶜ) (hD : IsCompact (closure D))
    (hpc : IsPreconnected D) (hnt : D.Nontrivial) :
    ∃ n : ℕ, denseSeq ℂ n ≠ 0 ∧ ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧
      ∀ v ∈ V, (C ∩ (aff (v,denseSeq ℂ n) '' D)).Nonempty := by
  obtain ⟨x,hx,y,hy,hne⟩ := hnt
  obtain ⟨U,ho,p,hp',q,hq',hb,hw,hsub⟩ := local_block hc hp hn hd hD hne
  obtain ⟨r,hr,hport⟩ := block_ports hc.isClosed ho hp' hq' hb
  let w := align x y p q
  have h1 : aff w x = p := by simp [aff,w,align]
  have h2 : aff w y = q := by
    have he := div_mul_cancel₀ (q-p) (sub_ne_zero.mpr hne.symm)
    unfold aff w align
    dsimp
    linear_combination he
  have he : ∀ᶠ u in 𝓝 w, u.2 ≠ 0 ∧ (C ∩ (aff u '' D)).Nonempty := by
    have hxx : Continuous (fun u => aff u x) := by unfold aff; fun_prop
    have hyy : Continuous (fun u => aff u y) := by unfold aff; fun_prop
    have hv := tubeAt hD ho (g := aff) (by unfold aff; fun_prop)
      (a := w) (fun _ hz => hsub hz)
    filter_upwards [hv, (hxx.tendsto w).eventually (isOpen_ball.mem_nhds
      (show aff w x ∈ ball p r by rw [h1]; exact mem_ball_self hr)),
      (hyy.tendsto w).eventually (isOpen_ball.mem_nhds
      (show aff w y ∈ ball q r by rw [h2]; exact mem_ball_self hr)),
      (continuous_snd.tendsto w).eventually (isOpen_ne.mem_nhds hw)] with u hu hu1 hu2 hu3
    refine ⟨hu3,ports_meet hr hport (hpc.image _ (by unfold aff; fun_prop)) ?_
      ⟨_,mem_image_of_mem _ hx,hu1⟩ ⟨_,mem_image_of_mem _ hy,hu2⟩⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hu z (subset_closure hz)
  obtain ⟨A,hA,B,hB,hs⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨V,hV,hvo,hv⟩ := mem_nhds_iff.mp hA
  obtain ⟨W,hW,hwo,hw'⟩ := mem_nhds_iff.mp hB
  obtain ⟨n,hn'⟩ := (denseRange_denseSeq ℂ).exists_mem_open hwo ⟨_,hw'⟩
  exact ⟨n,(@hs (w.1,denseSeq ℂ n) ⟨hV hv,hW hn'⟩).1,V,hvo,⟨_,hv⟩,
    fun v h => (@hs (v,denseSeq ℂ n) ⟨hV h,hW hn'⟩).2⟩

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
noncomputable section

def root (f : Ω) := DComp f 1 (X f (1/2))
def rooted : Set Ω := {f | (root f).Nontrivial}

lemma root_sub (f : Ω) : root f ⊆ T f 1 :=
  (connectedComponentIn_subset _ _).trans sdiff_subset

lemma root_compact (f : Ω) : IsCompact (closure (root f)) :=
  (isCompact_Icc.image (continuous_X f)).closure_of_subset (root_sub f)

lemma root_image {f g : Ω} {e : ℂ ≃ₜ ℂ} (ht : MapsTo e (T g 1) (T f 1))
    (hg : g ∈ rooted) :
    MapsTo e (root g) (DComp f 1 (e (X g (1/2)))) := by
  have hx : X g (1/2) ∈ KSet (T g 1) :=
    connectedComponentIn_nonempty_iff.mp (show (root g).Nonempty from
      (show (root g).Nontrivial from hg).nonempty)
  exact fun _ h => connectedComponentIn_mono _ (mapsTo_iff_image_subset.mp (map_buried e ht))
    (e.continuous.continuousOn.mapsTo_connectedComponentIn hx h)

lemma join_roots {f g l : Ω} {e j : ℂ ≃ₜ ℂ} (hf : f ∈ rooted) (hg : g ∈ rooted)
    (ht : MapsTo e (T f 1) (T l 1)) (ht' : MapsTo j (T g 1) (T l 1))
    {u v : ℝ} (hu : X l u = e (X f (1/2))) (hv : X l v = j (X g (1/2)))
    {z : ℂ} (hz : z ∈ closure (root f)) {y : ℂ} (hy : y ∈ root g) (he : e z = j y) :
    l ∈ pair u v := by
  have hx : X f (1/2) ∈ KSet (T f 1) :=
    connectedComponentIn_nonempty_iff.mp (show (root f).Nonempty from
      (show (root f).Nontrivial from hf).nonempty)
  have hmem := map_buried e ht hx
  have h1 : j y ∈ closure (DComp l 1 (e (X f (1/2)))) := by
    rw [← he]
    exact (root_image ht hf).closure e.continuous hz
  have h2 := root_image ht' hg hy
  have h3 := (recover _ hmem).subset ⟨h1,connectedComponentIn_subset _ _ h2⟩
  have h4 : X l v ∈ KSet (T l 1) := by
    rw [hv]
    exact connectedComponentIn_nonempty_iff.mp ⟨_,h2⟩
  change X l v ∈ connectedComponentIn (KSet (T l 1)) (X l u)
  rw [hu,connectedComponentIn_eq h3,← connectedComponentIn_eq h2,← hv]
  exact mem_connectedComponentIn h4

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
noncomputable section

def two (τ : ℝ≥0) (φ : Ω → Ω) (w : Trip) :=
  scaleMap2 (2+τ) (paste 1 w.1 (paste 1 w.2.2 (φ w.2.1)))

def early (τ t : ℝ) := t/(2+τ)
def late (τ t : ℝ) := (2+τ*t)/(2+τ)

lemma window_bounds {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s ∈ I_unit) :
    early r s ∈ I_unit ∧ late r s ∈ I_unit ∧ early r s < late r s := by
  have h := mul_le_of_le_one_right hr.le hs.2
  have hn := mul_nonneg hr.le hs.1
  have hd : 0 < 2+r := by positivity
  unfold early late
  exact ⟨⟨div_nonneg hs.1 hd.le,(div_le_one hd).mpr (by linarith [hs.2])⟩,
    ⟨div_nonneg (by linarith) hd.le,(div_le_one hd).mpr (by linarith)⟩,
    (div_lt_div_iff_of_pos_right hd).mpr (by linarith [hs.2])⟩

lemma two_law {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (τ : ℝ≥0) {φ : Ω → Ω} (hφ : MeasurePreserving φ (P.prod P) (P.prod P)) :
    let μ := P.prod P
    MeasurePreserving (two τ φ) (μ.prod (μ.prod μ)) μ := by
  intro μ
  have hright : MeasurePreserving (fun z : Ω × Ω => paste 1 z.2 (φ z.1)) (μ.prod μ) μ :=
    (paste_preserving hb 1).comp (((MeasurePreserving.id μ).prod hφ).comp
      Measure.measurePreserving_swap)
  exact (measurePreserving_scaleMap2 hb (by positivity : (2+τ : ℝ≥0) ≠ 0)).comp
    ((paste_preserving hb 1).comp ((MeasurePreserving.id μ).prod hright))

lemma two_images {τ : ℝ≥0} (ht : 0 < (τ:ℝ)) {φ : Ω → Ω} {k : ℂ}
    (hk : k ≠ 0) (hφ : ∀ f s, 0 ≤ s → X (φ f) (τ*s) = k * X f s)
    (f g h : Ω) (hg : X g 0 = 0) (hh : X h 0 = 0) :
    let l := two τ φ (f,g,h)
    ∃ e j : ℂ ≃ₜ ℂ, (∀ z, j z = e (aff (X f 1 + X h 1,k) z)) ∧
      ∀ s ∈ I_unit, X l (early τ s) = e (X f s) ∧ X l (late τ s) = j (X g s) := by
  intro l
  let b : ℂ := (Real.sqrt (2+(τ:ℝ)))⁻¹
  have hb : b ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by positivity : 0 < 2+(τ:ℝ))).ne')
  let e := Homeomorph.mulLeft₀ b hb
  let j := ((Homeomorph.mulLeft₀ k hk).trans (Homeomorph.addLeft (X f 1 + X h 1))).trans e
  refine ⟨e,j,fun _ => rfl,?_⟩
  intro s hs
  have hw := window_bounds ht hs
  have hs0 := hs.1
  have hd : 2+(τ:ℝ) ≠ 0 := by positivity
  have h0 : X (φ g) 0 = 0 := by simpa [hg] using hφ g 0 le_rfl
  have h0' : X (paste 1 h (φ g)) 0 = 0 :=
    (X_paste_before (by norm_num : (0:ℝ) ≤ ((1:ℝ≥0):ℝ)) _ _).trans hh
  dsimp only [l,two]
  rw [X_scaleMap2 _ _ hw.1.1,X_scaleMap2 _ _ hw.2.1.1,NNReal.coe_add,NNReal.coe_ofNat,
    early,late,mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd]
  constructor
  · rw [X_paste_before (t := 1) (by simpa using hs.2 : s ≤ ((1:ℝ≥0):ℝ))]
    rfl
  · rw [show 2+(τ:ℝ)*s = ((1:ℝ≥0):ℝ)+(((1:ℝ≥0):ℝ)+(τ:ℝ)*s) by norm_num; ring,
      X_paste_after (by positivity) _ _ h0', X_paste_after (mul_nonneg ht.le hs.1) _ _ h0,
      hφ _ _ hs.1, NNReal.coe_one, ← add_assoc]
    rfl

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux

lemma gap_pos {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (x : ℂ) {V : Set ℂ} (ho : IsOpen V) (hn : V.Nonempty) :
    0 < (P.prod P) {f | x + X f 1 ∈ V} := by
  let t : ℝ≥0 := 1
  have he : (P.prod P).map (fun f => X f (t:ℝ)) = gauss2D t := by
    have hcomp : (fun f : Ω => X f (t:ℝ)) =
        Complex.measurableEquivRealProd.symm ∘ Prod.map (fun y : F => y t) (fun y : F => y t) := by
      funext f
      apply Complex.ext <;> simp [X, Complex.measurableEquivRealProd_symm_apply]
    rw [hcomp, ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable
        ((ContinuousMap.measurable_eval t).prodMap (ContinuousMap.measurable_eval t)),
      ← Measure.map_prod_map P P (ContinuousMap.measurable_eval t) (ContinuousMap.measurable_eval t),
      (hb.hasLaw_eval t).map_eq]
    rfl
  have hv := ho.preimage (continuous_const.add continuous_id : Continuous (fun z : ℂ => x+z))
  have hne : ((x+·) ⁻¹' V).Nonempty := by
    obtain ⟨y,hy⟩ := hn
    exact ⟨y-x,by simpa using hy⟩
  have hp := hv.measure_pos (volume : Measure ℂ) hne
  apply pos_of_ne_zero
  intro h
  apply hp.ne'
  apply volume_ac_gauss2D (show t ≠ 0 from one_ne_zero)
  rw [← he,Measure.map_apply (measurable_X_eval _) hv.measurableSet]
  rw [show (t:ℝ) = 1 from NNReal.coe_one]
  exact h

lemma root_dense {f : Ω} (hv : (volume : Measure ℂ) (T f 1) = 0) :
    Dense (closure (root f))ᶜ := by
  have hs := (isCompact_Icc.image (continuous_X f)).isClosed.closure_subset_iff.mpr (root_sub f)
  intro z
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨x,hx,hx'⟩ := sample_pos (Metric.measure_ball_pos volume z he)
    (measure_eq_zero_iff_ae_notMem.mp hv)
  exact ⟨x,fun h => hx' (hs h),by rw [dist_comm]; exact hx⟩

end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
noncomputable section

def meet (f g h : Ω) (k : ℂ) :=
  (closure (root f) ∩ (aff (X f 1 + X h 1,k) '' root g)).Nonempty

lemma meet_pair {τ : ℝ≥0} (ht : 0 < (τ:ℝ)) {φ : Ω → Ω} {k : ℂ}
    (hk : k ≠ 0) (hφ : ∀ f s, 0 ≤ s → X (φ f) (τ*s) = k * X f s)
    {f g h : Ω} (hg : X g 0 = 0) (hh : X h 0 = 0)
    (hf' : f ∈ rooted) (hg' : g ∈ rooted) (hm : meet f g h k) :
    two τ φ (f,g,h) ∈ pair (early τ (1/2)) (late τ (1/2)) := by
  obtain ⟨z,hz,y,hy,he⟩ := hm
  obtain ⟨e,j,hj,hx⟩ := two_images ht hk hφ f g h hg hh
  have hm' := hx (1/2) (by norm_num [I_unit])
  refine join_roots hf' hg' ?_ ?_ hm'.1 hm'.2 hz hy (by rw [hj,he])
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨_,(window_bounds ht hs).1,(hx s hs).1⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨_,(window_bounds ht hs).2.1,(hx s hs).2⟩

lemma separate {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hn : ¬Linked (P.prod P)) (k : ℂ) :
    ∀ᵐ f ∂P.prod P, ∀ᵐ g ∂P.prod P, ∀ᵐ h ∂P.prod P,
      k ≠ 0 → f ∈ rooted → g ∈ rooted → ¬meet f g h k := by
  by_cases hk : k = 0
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ h => (h hk).elim
  obtain ⟨τ,ht,φ,hp,hφ⟩ := zoom hb hk
  have hw := window_bounds ht (by norm_num [I_unit] : (1/2:ℝ) ∈ I_unit)
  have he : (P.prod P) (pair (early τ (1/2)) (late τ (1/2))) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp fun h => hn ⟨_,hw.1,_,hw.2.1,hw.2.2,h⟩)
  have ha := (two_law hb τ hp).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp he)
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with f hf
  filter_upwards [Measure.ae_ae_of_ae_prod hf,ae_X_zero hb] with g hg hg0
  filter_upwards [hg,ae_X_zero hb] with h hh hh0 _ hf' hg' hm
  exact hh (meet_pair ht hk hφ hg0 hh0 hf' hg' hm)

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux

variable {P : Measure F} [IsProbabilityMeasure P]

/-- Two independent rooted components can be positioned to cross, using
countably many deterministic similarities and a Gaussian translation. -/
theorem linked_of_rooted (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hp : 0 < (P.prod P) rooted) : Linked (P.prod P) := by
  by_contra hn
  obtain ⟨f,hf,hvol,hf'⟩ := sample_pos hp ((ae_volume_T_eq_zero hb).and
    (ae_all_iff.mpr (fun n : ℕ => separate hb hn (denseSeq ℂ n))))
  obtain ⟨g,hg,hg'⟩ := sample_pos hp (ae_all_iff.mpr hf')
  have hnf : (root f).Nontrivial := hf
  have hpf : IsPreconnected (root f) := isPreconnected_connectedComponentIn
  have hpg : IsPreconnected (root g) := isPreconnected_connectedComponentIn
  obtain ⟨n,hk,V,ho,hne,hi⟩ := cross (root_compact f) hpf.closure
    (hnf.mono subset_closure) (root_dense hvol) (root_compact g) hpg hg
  obtain ⟨h,hh,hh'⟩ := sample_pos (gap_pos hb (X f 1) ho hne) (hg' n)
  exact hh' hk hf hg (hi _ hh)

/-- The marked closure is only needed for the midpoint, and the rooted event
requires only positive outer probability. -/
theorem witness_of_rooted (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (m : Marked (P.prod P)) (hp : 0 < (P.prod P) rooted) : Witness (P.prod P) :=
  witness_of_linked hb m (linked_of_rooted hb hp)

theorem criterion_of_rooted
    (h : ∀ Q : Measure F, IsProbabilityMeasure Q →
      IsBrownianReal (fun t (x : F) => x t) Q → (Q.prod Q) event = 1 →
      Nonempty (Marked (Q.prod Q)) ∧ 0 < (Q.prod Q) rooted) : Criterion := by
  intro Q hQ hb he
  obtain ⟨⟨m⟩,hp⟩ := h Q hQ hb he
  exact witness_of_rooted hb.toIsPreBrownianReal m hp

end Conjectures.BrownianBuriedPoints.ApproachRootAux
end
end
