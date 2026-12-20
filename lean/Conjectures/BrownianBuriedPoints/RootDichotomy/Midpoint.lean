import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Conjectures.BrownianBuriedPoints.FiniteContact.Outer
import Conjectures.BrownianBuriedPoints.Splice.MeasureZero
import Conjectures.BrownianBuriedPoints.Excursions.PosLoop

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the RootDichotomy scratch reductions and the Goldbach community
BrownianBuriedPoints modules under Apache-2.0.
-/

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Conjectures.BrownianBuriedPoints.RootAux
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

end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal symmDiff
namespace Conjectures.BrownianBuriedPoints.RootAux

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

end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal symmDiff
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal symmDiff
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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

end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Conjectures.BrownianBuriedPoints.RootAux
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

end Conjectures.BrownianBuriedPoints.RootAux
end
