import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Narrow

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

variable {a t u r : ℝ} {f g : Ω} {τ : Ω → ℝ}

def returning (f : Ω) (t s : ℝ) := X f t - X f s
def backTrace (f : Ω) (a t : ℝ) := returning f t '' Icc a t
def outside (r : ℝ) := {z : ℂ | r ≤ ‖z‖}
def rough (f : Ω) (a t r : ℝ) := (0:ℂ) ∈ reach (backTrace f a t) (outside r)

lemma closed_outside (r : ℝ) : IsClosed (outside r) :=
  isClosed_le continuous_const continuous_norm

lemma ne_outside (r : ℝ) : (outside r).Nonempty :=
  ⟨(r:ℂ),by change r ≤ ‖(r:ℂ)‖; rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _⟩

lemma returning_cont (f : Ω) (t : ℝ) : Continuous (returning f t) :=
  continuous_const.sub (continuous_X f)

lemma backTrace_eq (ha : 0 ≤ a) (ht : a ≤ t) (f : Ω) :
    backTrace f a t = T (resize2 (t-a).toNNReal (revFull2 t.toNNReal f)) 1 := by
  have h0 := ha.trans ht
  rw [resize_trace,Real.coe_toNNReal _ (sub_nonneg.mpr ht)]
  have he (s : ℝ) (hs : s ∈ Icc 0 (t-a)) :
      X (revFull2 t.toNNReal f) s = returning f t (t-s) := by
    rw [X_revFull2_of_le _ _ hs.1 (by rw [Real.coe_toNNReal _ h0]; linarith [hs.2]),
      Real.coe_toNNReal _ h0,returning]
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    have hs' : t-s ∈ Icc 0 (t-a) := ⟨sub_nonneg.mpr hs.2,sub_le_sub_left hs.1 _⟩
    exact ⟨_,hs',by rw [he _ hs',sub_sub_cancel]⟩
  rintro ⟨s,hs,rfl⟩
  exact ⟨t-s,⟨by linarith [hs.2],sub_le_self _ hs.1⟩,(he _ hs).symm⟩

lemma rev_joint : Continuous (fun x : ℝ≥0 × F => revFull x.1 x.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : (ℝ≥0 × F) × ℝ≥0 => x.1.2 (max x.2 x.1.1) - x.1.2 (x.1.1-x.2))
  fun_prop

lemma rough_meas (ha : 0 ≤ a) (ht : ∀ f, a ≤ τ f) (hm : Measurable τ) (r : ℝ) :
    MeasurableSet {f | rough f a (τ f) r} := by
  let G (f : Ω) := resize2 (τ f-a).toNNReal (revFull2 (τ f).toNNReal f)
  have hi : Measurable (fun f => (τ f).toNNReal) :=
    (show Continuous Real.toNNReal by fun_prop).measurable.comp hm
  have hj : Measurable (fun f => (τ f-a).toNNReal) :=
    (show Continuous Real.toNNReal by fun_prop).measurable.comp (hm.sub_const a)
  have hg : Measurable G :=
    (resize_cont.measurable.comp (hj.prodMk (rev_joint.measurable.comp
      (hi.prodMk measurable_fst)))).prodMk
    (resize_cont.measurable.comp (hj.prodMk (rev_joint.measurable.comp
      (hi.prodMk measurable_snd))))
  have he : {f | rough f a (τ f) r} =
      {f | infDist 0 (reach (T (G f) 1) (outside r)) = 0} := by
    ext f
    simp only [mem_ofPred_eq,rough,backTrace_eq ha (ht f),G]
    exact (closed_reach _ (closed_outside r)).mem_iff_infDist_zero (reach_ne (ne_outside r) _)
  rw [he]
  exact measurableSet_eq_fun ((measurable_near (closed_outside r) (ne_outside r) 0).comp hg)
    measurable_const

lemma rough_congr (ha : 0 ≤ a) (ht : a ≤ t) (he : EqOn (X f) (X g) (Icc 0 t)) (r : ℝ) :
    rough f a t r ↔ rough g a t r := by
  have he' : EqOn (returning f t) (returning g t) (Icc a t) := by
    intro s hs
    rw [returning,returning,he ⟨ha.trans ht,le_rfl⟩,he ⟨ha.trans hs.1,hs.2⟩]
  rw [rough,rough,backTrace,backTrace,he'.image_eq]

lemma bottleneck.smooth (h : bottleneck f a u t) (ht : u < t)
    (hr : 0 < r) (hs : ∀ s ∈ Icc u t, dist (X f t) (X f s) < r) :
    ¬ rough f a t r := by
  classical
  let L := returning f t '' Icc a u
  let R := returning f t '' Icc u t
  have hL : IsClosed L := (isCompact_Icc.image (returning_cont f t)).isClosed
  have hR : IsClosed R := (isCompact_Icc.image (returning_cont f t)).isClosed
  have hz : (0:ℂ) ∉ L := by
    rintro ⟨s,hs',he⟩
    exact ht.ne (h s hs' t ⟨ht.le,le_rfl⟩ (sub_eq_zero.mp he).symm).2.symm
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp (hL.isOpen_compl.mem_nhds hz)
  rintro (h0|h0)
  · exact hr.not_ge (h0.trans_eq (norm_zero))
  obtain ⟨g,hg,hsub,hg0,hg1⟩ := avoid_cut {returning f t u} (h0 δ hδ _)
  have hcov : g '' I_unit ⊆ L ∪ R := by
    intro z hz'
    obtain ⟨s,hs',rfl⟩ := (hsub hz').1
    rcases le_total s u with h'|h'
    · exact .inl ⟨s,⟨hs'.1,h'⟩,rfl⟩
    exact .inr ⟨s,⟨h',hs'.2⟩,rfl⟩
  have hg0' := mem_image_of_mem g zero_mem_I_unit
  have hg1' := mem_image_of_mem g one_mem_I_unit
  have hnr : g 0 ∉ R := by
    rintro ⟨s,hs',he⟩
    have hh := hs s hs'
    rw [dist_eq_norm,← returning,he] at hh
    exact hh.not_ge hg0
  obtain ⟨z,hz',⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_Icc.image g hg) L R hL hR hcov
      ⟨g 0,hg0',(hcov hg0').resolve_right hnr⟩
      ⟨g 1,hg1',(hcov hg1').resolve_left (hd hg1)⟩
  have eq := h x hx y hy (sub_right_inj.mp (ex.trans ey.symm))
  apply (hsub hz').2
  simp only [Finset.coe_singleton,mem_singleton_iff]
  exact ex.symm.trans (congrArg _ eq.1)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
