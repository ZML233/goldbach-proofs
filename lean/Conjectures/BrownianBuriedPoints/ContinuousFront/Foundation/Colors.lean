import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Endpoints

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

/-- A side of a cut, containing all surviving points of a specified shore. -/
structure Color (S A U V : Set ℂ) (D : Finset ℂ) : Prop where
  left : IsOpen U
  right : IsOpen V
  disj : Disjoint U V
  cover : S \ (D : Set ℂ) ⊆ U ∪ V
  source : A ∩ (S \ (D : Set ℂ)) ⊆ U
  clear : Disjoint V (D : Set ℂ)

variable {S S' A B U V : Set ℂ} {D : Finset ℂ} {x : ℂ}
    {f : Ω} {t s q : ℝ}

lemma Color.restrict (h : Color S A U V D) (hs : S' ⊆ S) : Color S' A U V D :=
  ⟨h.left,h.right,h.disj,(sdiff_subset_sdiff hs Subset.rfl).trans h.cover,
    fun _ hx => h.source ⟨hx.1,hs hx.2.1,hx.2.2⟩,h.clear⟩

lemma Color.avoid (h : Color S A U V D) {g : ℝ → ℂ} (hc : ContinuousOn g I_unit)
    (hg : g '' I_unit ⊆ S \ (D : Set ℂ)) (h₀ : g 0 ∈ A) : g '' I_unit ⊆ U :=
  (isPreconnected_Icc.image g hc).subset_left_of_subset_union h.left h.right h.disj
    (hg.trans h.cover) ⟨_,mem_image_of_mem _ zero_mem_I_unit,h.source
      ⟨h₀,hg (mem_image_of_mem _ zero_mem_I_unit)⟩⟩

lemma Color.approach (h : Color S A U V D) (hx : x ∈ reach S A) (ha : x ∉ A) :
    x ∈ closure (S ∩ U) := by
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨g,hg,hs,h₀,h₁⟩ := avoid_cut D (hx.resolve_left ha _ (half_pos hr) _)
  have hm := mem_image_of_mem g one_mem_I_unit
  exact ⟨_,⟨(hs hm).1,h.avoid hg hs h₀ hm⟩,by
    rw [dist_comm]; exact (mem_closedBall.mp h₁).trans_lt (half_lt_self hr)⟩

lemma Color.excludes (h : Color S A U V D) (hx : x ∈ S ∩ V) :
    x ∉ reach S A := by
  intro hr
  by_cases ha : x ∈ A
  · exact disjoint_left.mp h.disj (h.source ⟨ha,hx.1,disjoint_left.mp h.clear hx.2⟩) hx.2
  obtain ⟨_,hv,_,hu⟩ := mem_closure_iff.mp (h.approach hr ha) _ h.right hx.2
  exact disjoint_left.mp h.disj hu hv

lemma rational_in {O : Set ℝ} (ho : IsOpen O) {b : ℚ}
    (h : (Icc (0:ℝ) b ∩ O).Nonempty) : ∃ p : ℚ, (p:ℝ) ∈ Icc (0:ℝ) b ∩ O := by
  obtain ⟨w,hw,hw'⟩ := h
  rcases hw.2.eq_or_lt with he|hl
  · exact ⟨b,he ▸ hw,he ▸ hw'⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho w hw'
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (lt_min hl (show w < w+r by linarith))
  exact ⟨p,⟨hw.1.trans hp.le,(lt_min_iff.mp hp').1.le⟩,
    hs (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith,(lt_min_iff.mp hp').2⟩)⟩

lemma close_time {V : Set ℂ} (hc : x ∈ closure (T f q ∩ V)) :
    ∃ s ∈ Icc 0 q, X f s = x ∧ s ∈ closure (Icc 0 q ∩ X f ⁻¹' V) := by
  let H := closure (Icc 0 q ∩ X f ⁻¹' V)
  have hh : H ⊆ Icc 0 q := closure_minimal inter_subset_left isClosed_Icc
  have hk : IsCompact H := isCompact_Icc.of_isClosed_subset isClosed_closure hh
  have hs : T f q ∩ V ⊆ X f '' H := by
    rintro _ ⟨⟨u,hu,rfl⟩,hv⟩
    exact ⟨_,subset_closure ⟨hu,hv⟩,rfl⟩
  obtain ⟨s,hs',he⟩ := closure_minimal hs (hk.image (continuous_X _)).isClosed hc
  exact ⟨s,hh hs',he,hs'⟩

lemma straight {b p : ℝ} (hs : s ∈ Icc 0 b) (hp : p ∈ Icc 0 b) :
    ∃ d : ℚ, ∃ u ∈ Icc 0 b, p+d*u = s ∧
      MapsTo (fun w : ℝ => p+d*w) (Icc 0 u) (uIcc p s) := by
  rcases le_total p s with h|h
  · refine ⟨1,s-p,⟨sub_nonneg.mpr h,by linarith [hp.1,hs.2]⟩,by push_cast; ring,?_⟩
    intro w hw
    rw [uIcc_of_le h]
    push_cast
    constructor <;> linarith [hw.1,hw.2]
  refine ⟨-1,p-s,⟨sub_nonneg.mpr h,by linarith [hp.2,hs.1]⟩,by push_cast; ring,?_⟩
  intro w hw
  rw [uIcc_of_ge h]
  push_cast
  constructor <;> linarith [hw.1,hw.2]

/-- In a frozen trace a return to a reachable point cannot touch the other
color. Such a point would be the first entrance to the frozen reach along
one of countably many directed time intervals. -/
theorem skips.no_other (hs : skips A f) (ha : IsClosed A) (hn : A.Nonempty)
    {b : ℚ} (hb : 0 ≤ (b:ℝ)) (ht : (b:ℝ) < t) (h : Color (T f b) A U V D)
    (hx : X f t ∈ reach (T f b) A) : X f t ∉ closure (T f b ∩ V) := by
  intro hc
  obtain ⟨s,hsi,he,hcl⟩ := close_time hc
  have ho := (D.finite_toSet.sdiff (t := {X f t})).isClosed.isOpen_compl.preimage
    (continuous_X f)
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho s (fun h' => h'.2 he)
  obtain ⟨w,hw,hwi,hw'⟩ := mem_closure_iff.mp hcl _ isOpen_ball (mem_ball_self hδ)
  obtain ⟨p,hp,hpv,hpb⟩ := rational_in ((h.right.preimage (continuous_X f)).inter
    isOpen_ball) (b := b) ⟨w,hwi,hw',hw⟩
  obtain ⟨d,u,hu,he',hm⟩ := straight hsi hp
  let φ (v : ℝ) := (p:ℝ) + d*v
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hseg : MapsTo φ (Icc 0 u) (Icc (0:ℝ) b) :=
    fun _ hy => uIcc_subset_Icc hp hsi (hm hy)
  obtain ⟨v,hv,hne,hv',hbefore⟩ := hs.endpoint ha hn hb ht p d φ rfl hu hseg
    (by unfold φ; rw [he',he]) hx
  have hs' : (X f ∘ φ) '' Icc 0 v ⊆ T f b \ (D : Set ℂ) := by
    rintro _ ⟨y,hy,rfl⟩
    have hy' := Icc_subset_Icc_right hv.2 hy
    have hyb : (ball s δ).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
    refine ⟨⟨_,hseg hy',rfl⟩,fun hd => hsub
      (hyb.uIcc_subset hpb (mem_ball_self hδ) (hm hy')) ⟨hd,?_⟩⟩
    intro hyx
    change X f (φ y) = X f t at hyx
    rcases hy.2.eq_or_lt with e|e
    · exact hne (e ▸ hyx)
    exact hbefore y ⟨hy.1,e⟩ (hyx.symm ▸ hx)
  have h0 : (X f ∘ φ) 0 ∈ V := by simpa [φ] using (show X f p ∈ V from hpv)
  have hh := (isPreconnected_Icc.image (X f ∘ φ)
    ((continuous_X f).comp hφ).continuousOn).subset_left_of_subset_union
      h.right h.left h.disj.symm (fun _ h' => (h.cover (hs' h')).symm)
      ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr hv.1),h0⟩
  exact h.excludes ⟨⟨_,hseg hv,rfl⟩,hh (mem_image_of_mem _ (right_mem_Icc.mpr hv.1))⟩ hv'

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
