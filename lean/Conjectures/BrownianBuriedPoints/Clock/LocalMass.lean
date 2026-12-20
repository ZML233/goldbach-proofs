import Conjectures.BrownianBuriedPoints.Clock.Turn

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

variable {f : Ω} {s a b r m N N' : ℝ} {x y : ℂ} {e : Option Route}

lemma occ_le (f : Ω) {A B : Set ℂ} (h : A ⊆ B) :
    (occMass f 1 A).toReal ≤ (occMass f 1 B).toReal :=
  ENNReal.toReal_mono (occ_finite _ _) (measure_mono fun _ h' => ⟨h'.1,h h'.2⟩)

lemma early_mass (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hr : 0 < r)
    (hn : ∀ u ∈ I_unit, ‖X f u‖ ≤ N)
    (hq : quiet f a b r) (he : eligible f s e a b)
    (hy : y ∈ segment f a b) (hd : r/4 ≤ dist y (mark f s e))
    (ht : ∃ t ∈ Icc a (a+(b-a)/2), X f t ∈ RClass (exterior f a b) (mark f s e))
    (h : ¬bad f s e a b r m N) :
    m ≤ (occMass f 1 (cluster f (mark f s e) ∩ ball y (r/2))).toReal := by
  obtain ⟨u,hu,rfl⟩ := hy
  obtain ⟨t,ht,hx⟩ := ht
  have hqa := hq a (left_mem_Icc.mpr hab) u hu
  have hl : r/8 ≤ dist (mark f s e) (X f a) := by
    rw [dist_comm (X f u)] at hd
    linarith [dist_triangle (mark f s e) (X f a) (X f u)]
  have hp : X f t ∈ closedBall (X f a) (r/32) := mem_closedBall.mpr
    ((hq t ⟨ht.1,by linarith [ht.2]⟩ a (left_mem_Icc.mpr hab)).trans (by linarith))
  have hm : m ≤ (occMass f 1 (cluster f (mark f s e) ∩ ball (X f a) (r/4))).toReal :=
    le_of_not_gt fun h' => h ⟨⟨he,hl,hn b ⟨ha.trans hab,hb⟩,h'⟩,t,ht,hx,hp⟩
  refine hm.trans (occ_le _ (inter_subset_inter Subset.rfl ?_))
  intro w hw
  exact mem_ball.mpr ((dist_triangle w (X f a) _).trans_lt (by linarith [mem_ball.mp hw]))

lemma two_sided_mass (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hr : 0 < r)
    (hn : ∀ u ∈ I_unit, ‖X f u‖ ≤ N) (hn' : ∀ u ∈ I_unit, ‖X (back f) u‖ ≤ N')
    (hq : quiet f a b r) (he : eligible f s e a b)
    (hy : y ∈ segment f a b) (hd : r/4 ≤ dist y (mark f s e))
    (ht : ∃ t ∈ Icc a b, X f t ∈ RClass (exterior f a b) (mark f s e))
    (h : ¬bad f s e a b r m N)
    (h' : ¬bad (back f) (1-s) (opposite e) (1-b) (1-a) r m N') :
    m ≤ (occMass f 1 (cluster f (mark f s e) ∩ ball y (r/2))).toReal := by
  obtain ⟨t,ht,hx⟩ := ht
  rcases le_total t (a+(b-a)/2) with hle|hle
  · exact early_mass ha hab hb hr hn hq he hy hd ⟨t,⟨ht.1,hle⟩,hx⟩ h
  have hm := mark_back f (rest_sub ha hab hb he.1) e
  refine le_trans ?_ (mirror_mass f (mark f s e) y _)
  rw [← hm]
  refine early_mass (sub_nonneg.mpr hb) (sub_le_sub_left hab _) (sub_le_self _ ha)
    hr hn' (quiet_back ha hb hq) (eligible_back ha hab hb he)
    (mirror_inside ha hb hy) ?_ ?_ h'
  · rw [hm,mirror_dist]; exact hd
  rw [hm]; exact hit_back ha hab hb ht hle hx

def apart (f : Ω) (s : ℝ) (e : Option Route) (y : ℂ) (r : ℝ) :=
  r/4 ≤ dist y (mark f s e) ∧
    (e = none ∨ ∀ z ∈ cluster f (X f s), r/4 ≤ dist y z)

lemma eligible_for (hs : s ∈ I_unit) (hm : mark f s e ∈ cluster f (X f s))
    (hq : quiet f a b r) (hy : y ∈ segment f a b) (hr : 0 < r)
    (hd : apart f s e y r) :
    eligible f s e a b ∧ mark f s e ∉ segment f a b := by
  obtain ⟨t,ht,rfl⟩ := hy
  have hfar (w : ℂ) (hw : r/4 ≤ dist (X f t) w) : w ∉ segment f a b := by
    rintro ⟨u,hu,rfl⟩
    linarith [hq _ ht _ hu]
  have hx := hfar _ hd.1
  refine ⟨⟨on_rest (C := {X f s}) ?_ hs rfl,hm,hd.2.imp_right fun h =>
    disjoint_left.mpr fun w hw => hfar w (h _ hw)⟩,hx⟩
  apply disjoint_singleton_left.mpr
  rcases hd.2 with rfl|h
  · exact hx
  exact hfar _ (h _ (mem_insert _ _))

end
end Conjectures.BrownianBuriedPoints.ClockAux
