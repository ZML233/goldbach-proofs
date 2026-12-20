import Conjectures.BrownianBuriedPoints.Clock.Label

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_closure_iff
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

variable {f : Ω} {x y z : ℂ} {U V : Set ℂ} {D : Finset ℂ} {r : ℝ}

set_option maxHeartbeats 400000 in
lemma entrance (h : Color (T f 1) (ball x r) U V D) (hr : 0 < r)
    (hc : z ∈ closure (T f 1 ∩ V)) (hz : z ∈ RClass (T f 1) x) :
    z ∈ range (label f (RClass (T f 1) x)) := by
  obtain ⟨s,hsi,he,hcl⟩ := close_time hc
  have ho := (D.finite_toSet.sdiff (t := {z})).isClosed.isOpen_compl.preimage
    (continuous_X f)
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho s (fun h' => h'.2 he)
  obtain ⟨w,hw,hwi,hw'⟩ := mem_closure_iff.mp hcl _ isOpen_ball (mem_ball_self hδ)
  obtain ⟨p,hp,hpv,hpb⟩ := rational_in ((h.right.preimage (continuous_X f)).inter
    isOpen_ball) (b := 1) ⟨w,by simpa using hwi,hw',hw⟩
  rw [Rat.cast_one] at hp
  obtain ⟨d,u,hu,he',hm⟩ := straight hsi hp
  let φ := walk (p,d)
  have hφ (v : ℝ) (hv : v ∈ Icc 0 u) : φ v = (p:ℝ)+d*v := by
    have hs := uIcc_subset_Icc hp hsi (hm hv)
    exact (congrArg (max 0) (min_eq_right hs.2)).trans (max_eq_right hs.1)
  have hzu : X f (φ u) = z := by rw [hφ _ (right_mem_Icc.mpr hu.1),he',he]
  obtain ⟨v,hv,hlabel,hv',hbefore⟩ := first_label (e := (p,d))
    (related_closed (compact_trace _ _).isClosed x) hu (f := f)
    (by change X f (φ u) ∈ _; rw [hzu]; exact hz)
  refine ⟨(p,d),hlabel.trans ?_⟩
  by_contra hne
  have hs' : (X f ∘ φ) '' Icc 0 v ⊆ T f 1 \ (D : Set ℂ) := by
    rintro _ ⟨y,hy,rfl⟩
    have hy' := Icc_subset_Icc_right hv.2 hy
    have hyb : (ball s δ).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
    have hb : φ y ∈ ball s δ := by
      rw [hφ _ hy']
      exact hyb.uIcc_subset hpb (mem_ball_self hδ) (hm hy')
    refine ⟨⟨_,walk_mem _ _,rfl⟩,fun hd => hsub hb ⟨hd,?_⟩⟩
    intro hyx
    change X f (φ y) = z at hyx
    rcases hy.2.eq_or_lt with e|e
    · exact hne (e ▸ hyx)
    exact hbefore y ⟨hy.1,e⟩ (hyx.symm ▸ hz)
  have h0 : (X f ∘ φ) 0 ∈ V := by
    rw [Function.comp_apply,hφ _ (left_mem_Icc.mpr hu.1),mul_zero,add_zero]
    exact hpv
  have hh := (isPreconnected_Icc.image (X f ∘ φ)
    ((continuous_X f).comp (walk_cont _)).continuousOn).subset_left_of_subset_union
      h.right h.left h.disj.symm (fun _ h' => (h.cover (hs' h')).symm)
      ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr hv.1),h0⟩
  exact h.excludes ⟨⟨_,walk_mem _ _,rfl⟩,hh (mem_image_of_mem _ (right_mem_Icc.mpr hv.1))⟩
    (as_reach hv' hr)

lemma exceptional (hz : z ∈ RClass (T f 1) x)
    (hn : ¬ RClass (T f 1) z ⊆ RClass (T f 1) x) :
    z ∈ range (label f (RClass (T f 1) x)) := by
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
  have hne : y ≠ z := fun e => hy' (e.symm ▸ hz)
  have hnot : ¬ ∀ r : ℝ, 0 < r → ∀ n : ℕ,
      ¬ FinSep (T f 1) (ball x r) (ball y r) n := by
    intro h
    apply hy'
    rw [T,RClass_eq_RSep (continuous_X f) zero_le_one x]
    exact ⟨hz.1,hy.2.1,.inr h⟩
  push Not at hnot
  obtain ⟨r,hr,_,F,_,hsep⟩ := hnot
  obtain ⟨_,_,_,_,h,h'⟩ := sides hsep z
  exact entrance h hr (on_side h' (related_swap hy) hne hr) hz

end
end Conjectures.BrownianBuriedPoints.ClockAux
