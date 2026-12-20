import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Wall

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

def box (z : ℂ) := max |z.re| |z.im|

lemma square_exit {D G : Set ℂ} {x y : ℂ} (hd : IsPreconnected D) (hg : IsClosed G)
    (hx : x ∈ D) (hx' : ‖x‖ ≤ 1/2) (hy : y ∈ D) (hy' : 2 ≤ ‖y‖) (hn : ¬(D ∩ G).Nonempty) :
    ∃ E : Set ℂ, IsPreconnected E ∧ E ⊆ Gᶜ ∧ x ∈ E ∧
      (∀ z ∈ E, box z ≤ 63/100) ∧ ∃ y ∈ E, box y = 63/100 := by
  have hm : D ⊆ Gᶜ := fun z hz h => hn ⟨z,hz,h⟩
  have hpc := hg.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (hm hx))
  obtain ⟨γ,hγ⟩ := hpc.joinedIn x (mem_connectedComponentIn (hm hx)) y
    (hd.subset_connectedComponentIn hx hm hy)
  let w (t : unitInterval) := box (γ t)
  have hw : Continuous w := by unfold w box; fun_prop
  have h₀ : w 0 ≤ 63/100 := by
    rw [show w 0 = box x by simp [w]]
    exact (max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)).trans
      (by linarith)
  have h₁ : 63/100 ≤ w 1 := by
    rw [show w 1 = box y by simp [w]]
    unfold box
    linarith [le_max_left |y.re| |y.im|,le_max_right |y.re| |y.im|,
      Complex.norm_le_abs_re_add_abs_im y]
  obtain ⟨v,_,he⟩ := intermediate_value_Icc (show (0:unitInterval) ≤ 1 by simp)
    hw.continuousOn (show (63:ℝ)/100 ∈ Icc (w 0) (w 1) from ⟨h₀,h₁⟩)
  obtain ⟨u,hu⟩ := (isClosed_eq hw (continuous_const (y := (63:ℝ)/100))).isCompact.exists_isLeast
    ⟨v,he⟩
  have hu₀ : (0:unitInterval) ≤ u := u.property.1
  refine ⟨γ '' Icc 0 u,isPreconnected_Icc.image _ γ.continuous.continuousOn,?_,
    ⟨0,⟨le_rfl,hu₀⟩,γ.source⟩,?_,γ u,mem_image_of_mem _ (right_mem_Icc.mpr hu₀),hu.1⟩
  · rintro _ ⟨t,_,rfl⟩
    exact connectedComponentIn_subset _ _ (hγ t)
  rintro _ ⟨t,ht,rfl⟩
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht.1 hw.continuousOn
    (show (63:ℝ)/100 ∈ Icc (w 0) (w t) from ⟨h₀,h.le⟩)
  have hst : s = t := le_antisymm hs.2 (ht.2.trans (hu.2 hs'))
  exact h.ne (hst ▸ hs'.symm)

lemma wall_pair_hit {d : Bool} {A B E : Set ℂ} {x y : ℂ}
    (ha : wall d (3/5) A) (hb : wall d (-(3/5)) B) (he : IsPreconnected E)
    (hs : ∀ z ∈ E, |(axis d z).re| ≤ 63/100)
    (hx : x ∈ E) (hx' : |(axis d x).im| ≤ 1/2)
    (hy : y ∈ E) (hy' : |(axis d y).im| = 63/100) :
    ((A ∪ B) ∩ E).Nonempty := by
  rcases le_total 0 (axis d y).im with h|h
  · rw [abs_of_nonneg h] at hy'
    obtain ⟨z,hz,hz'⟩ := ha.hit he hs hx hy (by linarith [le_abs_self (axis d x).im])
      (by linarith)
    exact ⟨z,Or.inl hz,hz'⟩
  rw [abs_of_nonpos h] at hy'
  obtain ⟨z,hz,hz'⟩ := hb.hit he hs hy hx (by linarith) (by linarith [neg_le_abs (axis d x).im])
  exact ⟨z,Or.inr hz,hz'⟩

set_option maxHeartbeats 500000 in
lemma four_sides {A B C D : Set ℂ}
    (ha : wall false (3/5) A) (hb : wall false (-(3/5)) B)
    (hc : wall true (3/5) C) (hd : wall true (-(3/5)) D) :
    barrier (1/2) 2 ((A ∪ B) ∪ (C ∪ D)) := by
  have hac := ha.meet hc (by norm_num) (by norm_num)
  have had := ha.meet hd (by norm_num) (by norm_num)
  have hbc := hb.meet hc (by norm_num) (by norm_num)
  have hp : IsPreconnected ((A ∪ B) ∪ (C ∪ D)) := by
    have hab := (ha.2.1.union' hac hc.2.1).union'
      (show ((A ∪ C) ∩ B).Nonempty from hbc.imp fun _ h => ⟨Or.inr h.2,h.1⟩) hb.2.1
    rw [show (A ∪ B) ∪ (C ∪ D) = ((A ∪ C) ∪ B) ∪ D by grind]
    exact hab.union' (had.imp fun _ h => ⟨Or.inl (Or.inl h.1),h.2⟩) hd.2.1
  refine ⟨hp,?_⟩
  intro S hs x hx hx' y hy hy'
  by_contra hn
  obtain ⟨E,he,hm,hxE,hs',v,hv,heq⟩ := square_exit hs
    ((ha.1.union hb.1).union (hc.1.union hd.1)).isClosed hx hx' hy hy' hn
  unfold box at heq hs'
  rcases le_total |v.re| |v.im| with h|h
  · rw [max_eq_right h] at heq
    obtain ⟨z,hz,hz'⟩ := wall_pair_hit ha hb he
      (fun z h' => (le_max_left |z.re| |z.im|).trans (hs' z h'))
      hxE ((Complex.abs_im_le_norm x).trans hx') hv heq
    exact hm hz' (Or.inl hz)
  rw [max_eq_left h] at heq
  obtain ⟨z,hz,hz'⟩ := wall_pair_hit hc hd he
    (fun z h' => by simpa [axis] using (le_max_right |z.re| |z.im|).trans (hs' z h'))
    hxE (by simpa [axis] using (Complex.abs_re_le_norm x).trans hx') hv
    (by simpa [axis] using heq)
  exact hm hz' (Or.inr hz)

lemma frame_plan {μ : Measure Ω} (L : Lock μ) : Plan μ (present (barrier (1/2) 2)) := by
  refine Plan.combine (both_plan
    (wall_plan L false (c := 3/5) (by norm_num))
    (wall_plan L false (c := -(3/5)) (by norm_num))) (both_plan
    (wall_plan L true (c := 3/5) (by norm_num))
    (wall_plan L true (c := -(3/5)) (by norm_num))) ?_
  rintro S ⟨h,h'⟩ ⟨k,k'⟩ F
  obtain ⟨A,ha,ha'⟩ := h F
  obtain ⟨B,hb,hb'⟩ := h' F
  obtain ⟨C,hc,hc'⟩ := k F
  obtain ⟨D,hd,hd'⟩ := k' F
  exact ⟨_,union_subset (union_subset ha hb) (union_subset hc hd),four_sides ha' hb' hc' hd'⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
