import Conjectures.BrownianBuriedPoints.FirstMerger.Frames

/-
SPDX-License-Identifier: Apache-2.0
Uses the community BrownianBuriedPoints modules under Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FirstMergerAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux DoubleApproachAux AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {f g : Ω} {s t a b u v w q d m r h : ℝ}

variable {B p : ℝ}

lemma same_approach (he : EqOn (X f) (X g) (Icc 0 u))
    (hv : v ≤ w) (hw : w ≤ u) (hf : f ∈ approachAt u v w d m r) :
    g ∈ approachAt u v w d m r := by
  obtain ⟨s,t,hs,ht,ha,hs',ht',hn,hc⟩ := hf
  have h₁ := hs.1.1.trans hs.1.2
  have h₂ := hv.trans hw
  have hu := h₁.trans h₂
  have hT : T g u = T f u := he.symm.image_eq
  have hT' : T g v = T f v := (he.symm.mono (Icc_subset_Icc_right h₂)).image_eq
  have hT'' : T g w = T f w := (he.symm.mono (Icc_subset_Icc_right hw)).image_eq
  have hi : X g '' Icc w u = X f '' Icc w u :=
    (he.symm.mono (Icc_subset_Icc_left (h₁.trans hv))).image_eq
  refine ⟨s,t,matched_mark he h₂ hs,matched_mark he h₂ ht,?_⟩
  unfold apart cold closeMark HClass
  rw [hT,hT',hT'',hi,← he (Icc_subset_Icc_right h₂ hs.1),
    ← he (Icc_subset_Icc_right h₂ ht.1),← he ⟨hu,le_rfl⟩]
  exact ⟨ha,hs',ht',hn,hc⟩

lemma paste_weight (hv : v < w) (hw : w ≤ q) (hqu : q ≤ u) (hq : q ≤ 2)
    (hh : 0 ≤ h) (hr : 0 < r) (hd : 20*r < d) (hm : 0 < m)
    (hf : f ∈ approachAt u v w d m r) (hg₀ : X g 0 = 0) (hg : g ∈ trial r h) :
    m^2 ≤ sample.real (Prod.mk (paste u.toNNReal f g) ⁻¹' frame q u h r) := by
  let l := paste u.toNNReal f g
  have hv₀ : 0 ≤ v := by
    obtain ⟨_,_,hs,_⟩ := hf
    exact hs.1.1.trans hs.1.2
  have hw₀ := hv₀.trans hv.le
  have hwu := hw.trans hqu
  have hu := hw₀.trans hwu
  have hc := Real.coe_toNNReal _ hu
  have he : EqOn (X f) (X l) (Icc 0 u) :=
    fun _ ht => (X_paste_before (ht.2.trans_eq hc.symm) f g).symm
  obtain ⟨s,t,hs,ht,_,h₁,h₂,hn,hcold⟩ := same_approach he hv.le hwu hf
  have hc' := cold_later hw₀ hw hqu (Icc_subset_Icc_right hv.le hs.1) hcold
  apply frames_weight (hv.trans_le hw) hqu hq hh hm hs ht hc' h₁ hn
  apply merge (hv.le.trans hwu) (le_add_of_nonneg_right hh) hr hs ht h₁ h₂ hd
  refine shield_mono ?_ hg
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨u+x,⟨add_nonneg hu hx.1,add_le_add_right hx.2 _⟩,?_⟩
  have hh' := X_paste_after (t := u.toNNReal) hx.1 f g hg₀
  rw [hc] at hh'
  change X l (u+x) - X l u = _
  rw [← he ⟨hu,le_rfl⟩]
  unfold l
  rw [hh',add_sub_cancel_left]

def massive (E : Set SampleSpace) (c : ℝ) := {f | c ≤ sample.real (Prod.mk f ⁻¹' E)}

lemma section_bound [IsProbabilityMeasure μ] {E : Set SampleSpace} (he : MeasurableSet E)
    (c : ℝ) : μ.real (massive E c) * c ≤ (μ.prod sample).real E := by
  let G (f : Ω) := sample.real (Prod.mk f ⁻¹' E)
  have hm : Measurable G := (measurable_measure_prodMk_left (ν := sample) he).ennreal_toReal
  have hg : Integrable G μ := by
    refine (integrable_const (sample.real univ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun f => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ G f from measureReal_nonneg)]
    exact measureReal_mono (subset_univ _)
  have hi : (∫ f, G f ∂μ) = (μ.prod sample).real E := by
    rw [Measure.real_def,Measure.prod_apply he]
    exact integral_toReal (measurable_measure_prodMk_left he).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)
  have hme : MeasurableSet (massive E c) := measurableSet_le measurable_const hm
  rw [← hi,← smul_eq_mul,← integral_indicator_const c hme]
  refine integral_mono ((integrable_const c).indicator hme) hg fun f => ?_
  by_cases hf : f ∈ massive E c
  · rw [indicator_of_mem hf]; exact hf
  rw [indicator_of_notMem hf]
  exact measureReal_nonneg

lemma frame_cost (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hs : supply (P.prod P) B p) (hv₀ : 0 ≤ v) (hv : v < w) (hw : w ≤ q)
    (hqu : q ≤ u) (hq : q ≤ 2) (hr : 0 < r) (hd : 20*r < d) (hm : 0 < m) :
    (P.prod P).real (approachAt u v w d m r) * p * m^2 ≤
      ((P.prod P).prod sample).real (frame q u (B*r^2) r) := by
  have hh := mul_nonneg hs.1.le (sq_nonneg r)
  refine le_trans ?_ (section_bound (frame_meas ((hv₀.trans hv.le).trans hw) hqu hh r) (m^2))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg m)
  refine outer_single (paste_preserving hb u.toNNReal) _ _ hs.2.1.le
    (Eventually.of_forall fun f hf => (hs.2.2 r hr).trans (outer_mono ?_))
  filter_upwards [ae_X_zero hb] with g hg h
  exact paste_weight hv hw hqu hq hh hr hd hm hf hg h

lemma scale_up (hb : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hu : 1 ≤ u) (hu' : u ≤ 2) (hw : 0 ≤ w)
    (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) :
    (P.prod P).real (evSet v w d m r 1) ≤
      (P.prod P).real (approachAt u (u*v) (u*w) d m (2*r)) := by
  have hp := zero_lt_one.trans_le hu
  obtain ⟨φ,e,hφ,he⟩ := rescaling hb hp
  rw [approach_unit]
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (hφ.measure_preimage_le _))
  refine measureReal_mono ?_
  intro f hf
  have h₁ := Real.one_le_sqrt.mpr hu
  have h₂ : Real.sqrt u ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  have hh := scale_approach (he f) zero_le_one hw hf
    (le_mul_of_one_le_left hd.le h₁) (le_mul_of_one_le_left hm.le hu)
    (mul_le_mul_of_nonneg_right h₂ hr.le)
  rwa [mul_one] at hh

end
end Conjectures.BrownianBuriedPoints.FirstMergerAux
