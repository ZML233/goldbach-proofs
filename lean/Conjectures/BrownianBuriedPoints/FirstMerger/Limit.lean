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

variable {k : ℚ}

lemma merger_bounds (hs : regular f s) (ht : regular f t)
    (hq : (k:ℝ) ≤ u) (hh : 0 ≤ h) (hf : (f,s,t) ∈ frame k u h r) :
    (mergeTimes f s t).Nonempty ∧ sInf (mergeTimes f s t) ∈ Icc u (u+h) := by
  have hp : max s t < (k:ℝ) := hf.1
  have hsk := (le_max_left s t).trans_lt hp
  have htk := (le_max_right s t).trans_lt hp
  have hm (y : ℚ) (hy : u+h < (y:ℝ)) : (y:ℝ) ∈ mergeTimes f s t := by
    have hky := (hq.trans (le_add_of_nonneg_right hh)).trans_lt hy
    have hl := linked_mono hy.le f hf.2.1
    exact ⟨⟨y,rfl⟩,hp.trans hky,k_rule (hs.1.trans (hsk.trans hky)).le
      (hs.buried (hsk.trans hky)) (ht.buried (htk.trans hky)) hl.2.2⟩
  obtain ⟨z,hz⟩ := exists_rat_gt (u+h)
  have hn : (mergeTimes f s t).Nonempty := ⟨_,hm z hz⟩
  refine ⟨hn,le_csInf hn ?_,?_⟩
  · rintro y ⟨_,hy,he⟩
    by_contra! hlt
    have hs' : s ∈ Icc 0 y := ⟨hs.1.le,((le_max_left _ _).trans_lt hy).le⟩
    have ht' : t ∈ Icc 0 y := ⟨ht.1.le,((le_max_right _ _).trans_lt hy).le⟩
    have hl : (s,t) ∈ linked y f := ⟨hs',ht',by rw [he];exact point_class ht'⟩
    exact hf.2.2.1 (linked_mono hlt.le f hl)
  by_contra! hlt
  obtain ⟨y,hy,hy'⟩ := exists_rat_btwn hlt
  exact hy'.not_ge (csInf_le (merge_lower _ _ _) (hm y hy))

def frequentFrames (q a b : ℝ) (z : SampleSpace) :=
  ∀ ε : ℝ, 0 < ε → ∃ u ∈ Icc a b, ∃ h r : ℝ,
    0 ≤ h ∧ h < ε ∧ r < ε ∧ z ∈ frame q u h r

lemma limit_record (hs : regular f s) (ht : regular f t) (ha : 1 < a)
    (hb : b < 2) (hka : (k:ℝ) < a) (hf : frequentFrames k a b (f,s,t)) :
    (f,s,t) ∈ recordEvent := by
  let A := sInf (mergeTimes f s t)
  obtain ⟨u,hu,h,r,hh,hh',_,hu'⟩ := hf _ (sub_pos.mpr hb)
  obtain ⟨hn,ha',hb'⟩ := merger_bounds hs ht (hka.le.trans hu.1) hh hu'
  have hq : max s t < (k:ℝ) := hu'.1
  have hs' : s ∈ Icc 0 (k:ℝ) := ⟨hs.1.le,((le_max_left _ _).trans_lt hq).le⟩
  have he := frozen_eq (f := f) hs'
  have hgap (x : ℝ) : X f x ∈ HClass f k s ↔ gap k (f,s,t) x = 0 := by
    rw [← he]
    exact (cluster_compact _ _).isClosed.mem_iff_infDist_zero (cluster_ne _ _)
  refine ⟨hn,ha.trans_le (hu.1.trans ha'),hb'.trans_lt (by linarith [hu.2]),k,hq,
    hka.trans_le (hu.1.trans ha'),s,mem_insert _ _,(hgap A).mpr ?_,?_⟩
  · apply le_antisymm _ infDist_nonneg
    by_contra! hpos
    let G := gap k (f,s,t)
    have hp : 0 < G A := hpos
    obtain ⟨δ,hδ,hcl⟩ := Metric.continuousAt_iff.mp
      ((gap_cont k (f,s,t)).continuousAt (x := A)) (G A/2) (half_pos hp)
    obtain ⟨v,hv,j,w,hj,hj',hw,hv'⟩ := hf _ (lt_min hδ (half_pos hp))
    have hl : A ∈ Icc v (v+j) := (merger_bounds hs ht (hka.le.trans hv.1) hj hv').2
    have hd : dist v A < δ := by
      rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl.1)]
      linarith [hl.2,(lt_min_iff.mp hj').1]
    have hm : dist (G v) (G A) < G A/2 := hcl hd
    rw [Real.dist_eq,abs_lt] at hm
    have hr : G v ≤ w := hv'.2.2.2.1
    linarith [hm.1,(lt_min_iff.mp hw).2]
  apply disjoint_left.mpr
  rintro _ hx ⟨x,hx',rfl⟩
  have hxA : x < A := hx'.2
  obtain ⟨v,hv,j,w,hj,hj',_,hv'⟩ := hf _ (sub_pos.mpr hxA)
  have hl : A ≤ v+j := (merger_bounds hs ht (hka.le.trans hv.1) hj hv').2.2
  obtain ⟨d,hd,hd'⟩ := hv'.2.2.2.2
  exact hd.not_ge ((hd' x ⟨hx'.1,by linarith⟩).trans_eq ((hgap x).mp hx))

end
end Conjectures.BrownianBuriedPoints.FirstMergerAux
