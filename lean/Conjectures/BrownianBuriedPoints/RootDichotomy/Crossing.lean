import Conjectures.BrownianBuriedPoints.RootDichotomy.Midpoint
import Conjectures.BrownianBuriedPoints.FiniteContact.Similarity
import Conjectures.BrownianBuriedPoints.MarkedClosure

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the RootDichotomy scratch reductions and the Goldbach community
BrownianBuriedPoints modules under Apache-2.0.
-/

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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

end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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

end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_nhds_iff
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_nhds_iff
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_nhds_iff
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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

end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
namespace Conjectures.BrownianBuriedPoints.RootAux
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

end Conjectures.BrownianBuriedPoints.RootAux
end
