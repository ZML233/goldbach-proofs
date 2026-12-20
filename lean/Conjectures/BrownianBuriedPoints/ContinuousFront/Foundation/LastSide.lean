import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Multiplicity
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Colors

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_closure_iff
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

variable {A B U V S : Set ℂ} {D : Finset ℂ} {x : ℂ}
    {f : Ω} {s t : ℝ}

lemma split_colors (h : FinSepSet S A B D) (x : ℂ) :
    ∃ E : Finset ℂ, x ∈ E ∧ ∃ U V : Set ℂ,
      Color S A U V E ∧ Color S B V U E := by
  classical
  obtain ⟨U,V,hu,hv,hd,hc,ha,hb⟩ := h
  let E := insert x D
  have hs : S \ (E : Set ℂ) ⊆ S \ (D : Set ℂ) :=
    fun _ h => ⟨h.1,fun hm => h.2 (Finset.mem_insert_of_mem hm)⟩
  have hcov : S \ (E : Set ℂ) ⊆ (U \ (E : Set ℂ)) ∪ (V \ (E : Set ℂ)) := by
    intro z hz
    exact (hc (hs hz)).imp (fun h => ⟨h,hz.2⟩) (fun h => ⟨h,hz.2⟩)
  have ho := hu.sdiff E.finite_toSet.isClosed
  have ho' := hv.sdiff E.finite_toSet.isClosed
  have hd' : Disjoint (U \ (E : Set ℂ)) (V \ (E : Set ℂ)) :=
    hd.mono sdiff_subset sdiff_subset
  exact ⟨E,Finset.mem_insert_self _ _,_,_,
    ⟨ho,ho',hd',hcov,fun _ hz => ⟨ha ⟨hz.1,hs hz.2⟩,hz.2.2⟩,
      disjoint_left.mpr fun _ hz => hz.2⟩,
    ⟨ho',ho,hd'.symm,fun _ hz => (hcov hz).symm,
      fun _ hz => ⟨hb ⟨hz.1,hs hz.2⟩,hz.2.2⟩,disjoint_left.mpr fun _ hz => hz.2⟩⟩

lemma before_tip (hm : moving f) (hs : skips A f) (ha : IsClosed A) (hn : A.Nonempty)
    (h : Color (T f t) A U V D) (hr : X f t ∈ reach (T f t) A)
    (hs₀ : 0 ≤ s) (hst : s < t) (he : X f s = X f t) :
    X f t ∈ closure (T f t ∩ U) := by
  by_cases hx : X f t ∈ A
  swap
  · exact h.approach hr hx
  obtain ⟨b,hb,hbt⟩ := exists_rat_btwn hst
  have hsub : T f b ⊆ T f t := image_mono (Icc_subset_Icc_right hbt.le)
  have hv := hs.no_other ha hn (hs₀.trans hb.le) hbt (h.restrict hsub) (.inl hx)
  rw [mem_closure_iff]
  intro O ho hxt
  let W := O ∩ (closure (T f b ∩ V))ᶜ ∩ ((D : Set ℂ) \ {X f t})ᶜ
  have hw : IsOpen W := (ho.inter isClosed_closure.isOpen_compl).inter
    (D.finite_toSet.sdiff (t := {X f t})).isClosed.isOpen_compl
  have hw' : X f s ∈ W := by
    rw [he]
    exact ⟨⟨hxt,hv⟩,fun hd => hd.2 rfl⟩
  obtain ⟨δ,hδ,hinc⟩ := Metric.isOpen_iff.mp (hw.preimage (continuous_X f)) s hw'
  obtain ⟨p,hp,hp',hpne⟩ := hm.next (X f t) hs₀ (lt_min hb (lt_add_of_pos_right _ hδ))
  have hwp : X f p ∈ W := hinc (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith,(lt_min_iff.mp hp').2⟩)
  have hpb : X f p ∈ T f b := ⟨p,⟨hs₀.trans hp.le,(lt_min_iff.mp hp').1.le⟩,rfl⟩
  have hpt := hsub hpb
  exact ⟨_,hwp.1.1,hpt,(h.cover ⟨hpt,fun hD => hwp.2 ⟨hD,hpne⟩⟩).resolve_right
    (fun v => hwp.1.2 (subset_closure ⟨hpb,v⟩))⟩

lemma visits_finite (hm : moving f) (hb : finiteBoundary f)
    (ha : IsClosed A) (hna : A.Nonempty) (hs : skips A f)
    (hc : IsClosed B) (hnc : B.Nonempty) (hs' : skips B f)
    (ht : 0 ≤ t) (h : Color (T f t) A U V D) (h' : Color (T f t) B V U D)
    (hr : X f t ∈ reach (T f t) A) (hr' : X f t ∈ reach (T f t) B) :
    {s ∈ Icc (0:ℝ) t | X f s = X f t}.Finite := by
  by_cases he : ∃ s ∈ Ico (0:ℝ) t, X f s = X f t
  · obtain ⟨s,hs₀,hst⟩ := he
    exact hb _ ht _ ⟨t,⟨ht,le_rfl⟩,rfl⟩
      (two_sides_exposed ht h.left h.right h.disj h.cover
        (before_tip hm hs ha hna h hr hs₀.1 hs₀.2 hst)
        (before_tip hm hs' hc hnc h' hr' hs₀.1 hs₀.2 hst))
  exact (finite_singleton t).subset fun s hss =>
    hss.1.2.eq_of_not_lt (fun lt => he ⟨s,⟨hss.1.1,lt⟩,hss.2⟩)

lemma rational_tail (ht : 0 < t) {O : Set ℝ} (ho : IsOpen O) (hm : t ∈ O) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < t ∧ Icc (q:ℝ) t ⊆ O := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho t hm
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (max_lt ht (show t-δ < t by linarith))
  obtain ⟨hq₀,hq'⟩ := max_lt_iff.mp hq
  refine ⟨q,hq₀,hqt,fun s hs => hsub ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨hq'.trans_le hs.1,hs.2.trans_lt (lt_add_of_pos_right _ hδ)⟩

lemma last_side (ht : 0 < t) (h : Color (T f t) A U V D)
    (hb : {s ∈ Icc (0:ℝ) t | X f s = X f t}.Finite) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < t ∧
      (MapsTo (X f) (Ico (q:ℝ) t) U ∨ MapsTo (X f) (Ico (q:ℝ) t) V) := by
  have ho := ((hb.sdiff (t := {t})).isClosed.isOpen_compl).inter
    ((D.finite_toSet.sdiff (t := {X f t})).isClosed.isOpen_compl.preimage (continuous_X f))
  obtain ⟨q,hq,hqt,hinc⟩ := rational_tail ht ho
    ⟨fun h' => h'.2 rfl,fun h' => h'.2 rfl⟩
  have hc : X f '' Ico (q:ℝ) t ⊆ U ∪ V := by
    rintro _ ⟨s,hs,rfl⟩
    have hs' : s ∈ Icc (0:ℝ) t := ⟨hq.le.trans hs.1,hs.2.le⟩
    have hh := hinc ⟨hs.1,hs.2.le⟩
    exact h.cover ⟨⟨_,hs',rfl⟩,fun hd => hh.2 ⟨hd,fun he => hh.1 ⟨⟨hs',he⟩,hs.2.ne⟩⟩⟩
  refine ⟨q,hq,hqt,?_⟩
  have hp : IsPreconnected (X f '' Ico (q:ℝ) t) :=
    isPreconnected_Ico.image (X f) (continuous_X f).continuousOn
  have hq' := mem_image_of_mem (X f) (left_mem_Ico.mpr hqt)
  rcases hc hq' with h'|h'
  · exact .inl (mapsTo_iff_image_subset.mpr (hp.subset_left_of_subset_union
      h.left h.right h.disj hc ⟨_,hq',h'⟩))
  exact .inr (mapsTo_iff_image_subset.mpr (hp.subset_left_of_subset_union
    h.right h.left h.disj.symm (fun _ hz => (hc hz).symm) ⟨_,hq',h'⟩))

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
