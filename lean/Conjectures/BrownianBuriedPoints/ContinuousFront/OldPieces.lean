import Conjectures.BrownianBuriedPoints.ContinuousFront.CompactCuts

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets and Excursions modules (Apache-2.0).
-/

open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

/-- An old connected piece of a bank connection avoiding a finite set.
The old piece must come within the given tolerance of the record. -/
def links (S W A : Set ℂ) (p : ℂ) (D : Finset ℂ) (r : ℝ) : Set ℂ :=
  {z | ∃ C H : Set ℂ, z ∈ C ∧ IsPreconnected C ∧ C ⊆ S ∧ C ⊆ H ∧
    (C ∩ closedBall p r).Nonempty ∧ IsPreconnected H ∧ H ⊆ W \ (D : Set ℂ) ∧
    (H ∩ A).Nonempty}

variable {A S W : Set ℂ} {p : ℂ} {r R : ℝ} {D E : Finset ℂ}

lemma links_sub : links S W A p D r ⊆ S :=
  fun _ ⟨_,_,hz,_,h, _⟩ => h hz

lemma links_mono (h : E ⊆ D) (hr : r ≤ R) : links S W A p D r ⊆ links S W A p E R := by
  rintro z ⟨C,H,hz,hc,hs,ht,hn,hh,hw,ha⟩
  exact ⟨C,H,hz,hc,hs,ht,hn.mono (inter_subset_inter Subset.rfl
    (closedBall_subset_closedBall hr)),hh,
    fun _ hy => ⟨(hw hy).1,fun he => (hw hy).2 (h he)⟩,ha⟩

lemma links_conn (hr : 0 < r) :
    IsPreconnected (closedBall p r ∪ links S W A p D r) := by
  have hpc := (convex_closedBall p r).isPreconnected
  have hmem : p ∈ closedBall p r := mem_closedBall_self hr.le
  apply isPreconnected_of_forall p
  rintro z (hz | ⟨C,H,hz,hc,hs,ht,hn,hh,hw,ha⟩)
  · exact ⟨_,subset_union_left,hmem,hz,hpc⟩
  refine ⟨C ∪ closedBall p r,union_subset ?_ subset_union_left,.inr hmem,.inl hz,
    hc.union' hn hpc⟩
  exact fun _ hy => .inr ⟨C,H,hy,hc,hs,ht,hn,hh,hw,ha⟩

lemma old_cross (hA : Disjoint A (closedBall p R)) (hold : W ∩ closedBall p R ⊆ S)
    (hr : r < R) (ha : arc W A (closedBall p r) (D.card+1)) :
    (links S W A p D r ∩ sphere p R).Nonempty ∧
    (links S W A p D r ∩ closedBall p r).Nonempty := by
  obtain ⟨g,hg,hsub,h0,h1⟩ := avoid_cut D ha
  have hdist : ContinuousOn (fun u => dist (g u) p) I_unit :=
    (show Continuous (fun z : ℂ => dist z p) from continuous_id.dist continuous_const).comp_continuousOn hg
  have hstart : R < dist (g 0) p := lt_of_not_ge fun he =>
    disjoint_left.mp hA h0 (mem_closedBall.mpr he)
  have hstop := (mem_closedBall.mp h1).trans_lt hr
  let J := {u ∈ I_unit | dist (g u) p = R}
  have hj : IsCompact J := isCompact_Icc.of_isClosed_subset
    (hdist.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) (fun _ h => h.1)
  have hn : J.Nonempty := by
    obtain ⟨x,hx,hxe⟩ := isPreconnected_Icc.intermediate_value one_mem_I_unit
      zero_mem_I_unit hdist (show R ∈ Icc (dist (g 1) p) (dist (g 0) p) from
        ⟨hstop.le,hstart.le⟩)
    exact ⟨x,hx,hxe⟩
  let a := sSup J
  have hx : a ∈ J := hj.sSup_mem hn
  have hi : Icc a 1 ⊆ I_unit := Icc_subset_Icc_left hx.1.1
  have htail : g '' Icc a 1 ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    refine hold ⟨(hsub (mem_image_of_mem _ (hi hu))).1, mem_closedBall.mpr ?_⟩
    by_contra! hgt
    have hua : a < u := lt_of_le_of_ne hu.1 (fun e => hgt.ne (e ▸ hx.2).symm)
    obtain ⟨v,hv,he⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr hu.2)
      (left_mem_Icc.mpr hu.2) (hdist.mono (Icc_subset_Icc_left (hi hu).1))
      (show R ∈ Icc (dist (g 1) p) (dist (g u) p) from ⟨hstop.le,hgt.le⟩)
    exact (hua.trans_le hv.1).not_ge (le_csSup hj.bddAbove
      (show v ∈ J from ⟨hi ⟨hu.1.trans hv.1,hv.2⟩,he⟩))
  have hlast : g 1 ∈ g '' Icc a 1 := mem_image_of_mem _ (right_mem_Icc.mpr hx.1.2)
  have hlinks : g '' Icc a 1 ⊆ links S W A p D r := fun _ hz =>
    ⟨_,_,hz,isPreconnected_Icc.image _ (hg.mono hi),htail,image_mono hi,⟨_,hlast,h1⟩,
      isPreconnected_Icc.image _ hg,hsub,⟨_,mem_image_of_mem _ zero_mem_I_unit,h0⟩⟩
  exact ⟨⟨_,hlinks (mem_image_of_mem _ (left_mem_Icc.mpr hx.1.2)),mem_sphere.mpr hx.2⟩,
    ⟨_,hlinks hlast,h1⟩⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
