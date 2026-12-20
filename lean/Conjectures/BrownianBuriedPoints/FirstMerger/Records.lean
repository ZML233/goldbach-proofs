import Conjectures.BrownianBuriedPoints.DoubleApproach.Windows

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

def mergeTimes (f : Ω) (s t : ℝ) :=
  {u : ℝ | (∃ k : ℚ, u = k) ∧ max s t < u ∧ HClass f u s = HClass f u t}

def recordEvent : Set (Ω × ℝ × ℝ) := {z |
  let f := z.1
  let s := z.2.1
  let t := z.2.2
  let M := mergeTimes f s t
  let a := sInf M
  M.Nonempty ∧ 1 < a ∧ a < 2 ∧ ∃ q : ℚ, max s t < (q:ℝ) ∧ (q:ℝ) < a ∧
    ∃ i ∈ ({s,t} : Set ℝ), X f a ∈ HClass f q i ∧
      Disjoint (HClass f q i) (X f '' Ico (q:ℝ) a)}

def critical (μ : Measure Ω) := ∃ v w : ℚ, 0 < v ∧ v < w ∧ w < 1 ∧
  ∃ d m : ℝ, 0 < d ∧ 0 < m ∧ positiveRatio (pFun μ v w d m 1)

lemma merge_lower (f : Ω) (s t : ℝ) : BddBelow (mergeTimes f s t) :=
  ⟨max s t, fun _ h => h.2.1.le⟩

lemma earlier (hu : 0 ≤ u) (hu' : u < sInf (mergeTimes f s t))
    (hst : max s t < u) (hs : X f s ∈ KSet (T f u)) (ht : X f t ∈ KSet (T f u)) :
    HClass f u s ≠ HClass f u t := by
  intro he
  obtain ⟨k,hk,hk'⟩ := exists_rat_btwn hu'
  exact hk'.not_ge (csInf_le (merge_lower _ _ _)
    ⟨⟨k,rfl⟩,hst.trans hk,class_eq_later hu hk.le hs ht he⟩)

def cold (f : Ω) (u w s : ℝ) := Disjoint (HClass f w s) (X f '' Icc w u)

lemma cold_equal (hw : 0 ≤ w) (hu : w ≤ u) (hs : s ∈ Icc 0 w)
    (hc : cold f u w s) : HClass f u s = HClass f w s := by
  refine Subset.antisymm ?_ (fun _ hy => related_mono hy (sub_trace hu))
  intro z hz
  have eq : T f u = T f w ∪ X f '' Icc w u := by
    unfold T
    rw [← image_union,Icc_union_Icc_eq_Icc hw hu]
  have hn : X f s ∉ X f '' Icc w u := disjoint_left.mp hc (point_class hs)
  unfold HClass at hz
  rw [eq] at hz
  apply (cut_window (isCompact_Icc.image (continuous_X f)).isClosed (isCompact_Icc.image (continuous_X f)) hn hz).resolve_left
  exact fun ⟨_,hx,hy⟩ => disjoint_left.mp hc hx hy

lemma cold_later (hq : 0 ≤ q) (hw : q ≤ w) (hu : w ≤ u)
    (hs : s ∈ Icc 0 q) (hc : cold f u q s) : cold f u w s := by
  have hc' : cold f w q s := hc.mono_right (image_mono (Icc_subset_Icc_right hu))
  unfold cold
  rw [cold_equal hq hw hs hc']
  exact hc.mono_right (image_mono (Icc_subset_Icc_left hw))

def approachAt (u v w d m r : ℝ) : Set Ω := {f | ∃ s t,
    activeMark f v d m s ∧ activeMark f v d m t ∧ apart f v d s t ∧
    closeMark f u r s ∧ closeMark f u r t ∧ HClass f u s ≠ HClass f u t ∧ cold f u w s}

lemma approach_pair : approachAt u v w d m r ⊆ pair u v d m r := by
  rintro f ⟨s,t,hs,ht,ha,hc,hc',hn,_⟩
  exact ⟨s,t,hs,ht,ha,hc,hc',hn⟩

lemma approach_unit (v w d m r : ℝ) : evSet v w d m r 1 = approachAt 1 v w d m r := by
  ext f
  constructor
  · rintro ⟨s,t,hs,ht,ha,hsep,hne,hc⟩
    obtain ⟨k,l,n,h₁⟩ := ha s (mem_insert _ _)
    obtain ⟨k',l',n',h₂⟩ := ha t (mem_insert_of_mem _ rfl)
    have hc' : cold f 1 w s ∨ cold f 1 w t := by simpa [cold] using hc
    rcases hc' with hc'|hc'
    · exact ⟨s,t,⟨hs,k,l,n⟩,⟨ht,k',l',n'⟩,hsep,h₁,h₂,hne,hc'⟩
    exact ⟨t,s,⟨ht,k',l',n'⟩,⟨hs,k,l,n⟩,
      fun x hx y hy => (hsep y hy x hx).trans_eq (dist_comm _ _),h₂,h₁,Ne.symm hne,hc'⟩
  rintro ⟨s,t,hs,ht,hsep,h₁,h₂,hne,hc⟩
  refine ⟨s,t,hs.1,ht.1,?_,hsep,hne,.inr (.inl ⟨rfl,.inl hc⟩)⟩
  intro i hi
  rcases hi with rfl | hi
  · exact ⟨hs.2.1,hs.2.2.1,hs.2.2.2,h₁⟩
  rw [mem_singleton_iff] at hi
  subst i
  exact ⟨ht.2.1,ht.2.2.1,ht.2.2.2,h₂⟩

lemma scale_cold {c k : ℝ} {e : ℂ ≃ₜ ℂ} (h : Dilation f g c k e)
    (hw : 0 ≤ w) (hs : 0 ≤ s) (hc : cold f u w s) : cold g (c*u) (c*w) (c*s) := by
  unfold cold
  rw [h.group hs]
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨x,hx,he⟩
  have hl : w ≤ x/c := (le_div_iff₀ h.pos).mpr (by rw [mul_comm];exact hx.1)
  have hr : x/c ≤ u := (div_le_iff₀ h.pos).mpr (by rw [mul_comm];exact hx.2)
  refine disjoint_left.mp hc hz ⟨x/c,⟨hl,hr⟩,e.injective ?_⟩
  rw [← h.path _ (hw.trans hl),mul_div_cancel₀ _ h.pos.ne',he]

lemma scale_approach {c k x y z : ℝ} {e : ℂ ≃ₜ ℂ} (h : Dilation f g c k e)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hf : f ∈ approachAt u v w d m r)
    (hd : x ≤ k*d) (hm : y ≤ c*m) (hr : k*r ≤ z) :
    g ∈ approachAt (c*u) (c*v) (c*w) x y z := by
  obtain ⟨s,t,hs,ht,hsep,hs',ht',hn,hc⟩ := hf
  refine ⟨c*s,c*t,h.heavy hs hd hm,h.heavy ht hd hm,?_,h.close hu hs.1.1 hs' hr,
    h.close hu ht.1.1 ht' hr,?_,scale_cold h hw hs.1.1 hc⟩
  · unfold apart
    rw [h.group hs.1.1,h.group ht.1.1]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [h.geom]
    exact hd.trans (mul_le_mul_of_nonneg_left (hsep _ ha _ hb) h.factor.le)
  rw [h.group hs.1.1,h.group ht.1.1]
  exact fun h' => hn (Set.image_injective.mpr e.injective h')

end
end Conjectures.BrownianBuriedPoints.FirstMergerAux
