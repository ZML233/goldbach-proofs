import Conjectures.BrownianBuriedPoints.Clock.Bad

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

variable {f g : Ω} {a b r s t : ℝ} {x y : ℂ} {e : Option Route} {C : Set ℂ}

lemma rest_sub (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : rest a b ⊆ I_unit := by
  rintro u (h|h)
  · exact ⟨h.1,h.2.trans (hab.trans hb)⟩
  exact ⟨(ha.trans hab).trans h.1,h.2⟩

lemma on_rest (hd : Disjoint C (segment f a b)) (ht : t ∈ I_unit) (h : X f t ∈ C) :
    t ∈ rest a b := by
  rcases le_total t a with h'|h'
  · exact .inl ⟨ht.1,h'⟩
  exact .inr ⟨le_of_not_gt (fun hh => disjoint_left.mp hd h ⟨t,⟨h',hh.le⟩,rfl⟩),ht.2⟩

lemma label_eq (he : EqOn (X f) (X g) (rest a b)) (hf : Disjoint C (segment f a b))
    (hg : Disjoint C (segment g a b)) {d : Route} (h : label f C d ∈ C) :
    label f C d = label g C d := by
  have hst : stops f C d = stops g C d := by
    unfold stops
    congr 1
    ext u
    simp only [mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h' => (he (on_rest hf (walk_mem _ _) h')) ▸ h',
      fun h' => (he.symm (on_rest hg (walk_mem _ _) h')) ▸ h'⟩
  unfold label
  rw [← hst]
  exact he (on_rest hf (walk_mem _ _) h)

lemma cluster_frozen (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hs : s ∈ rest a b)
    (hd : Disjoint (cluster f (X f s)) (segment f a b)) :
    cluster f (X f s) = RClass (exterior f a b) (X f s) := by
  have hx : X f s ∈ T f 1 := ⟨_,rest_sub ha hab hb hs,rfl⟩
  rw [cluster_eq hx,joined ha hab hb] at hd ⊢
  exact freeze (compact_exterior _ _ _).isClosed (compact_segment _ _ _)
    (.inl ⟨_,hs,rfl⟩) hd

lemma mark_eq (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (he : EqOn (X f) (X g) (rest a b))
    (hf : eligible f s e a b) (hg : eligible g s e a b) :
    mark f s e = mark g s e := by
  cases e with
  | none => exact he hf.1
  | some d =>
    have hf' := hf.2.2.resolve_left (by simp)
    have hg' := hg.2.2.resolve_left (by simp)
    have hc : cluster f (X f s) = cluster g (X g s) := by
      rw [cluster_frozen ha hab hb hf.1 hf',cluster_frozen ha hab hb hg.1 hg',
        he hf.1,show exterior f a b = exterior g a b from he.image_eq]
    change label f (cluster f (X f s)) d = label g (cluster g (X g s)) d
    rw [← hc]
    rw [← hc] at hg'
    exact label_eq he hf' hg' hf.2.1

lemma target_eq (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (he : EqOn (X f) (X g) (rest a b))
    (hf : eligible f s e a b) (hg : eligible g s e a b) :
    target f a b r (mark f s e) = target g a b r (mark g s e) := by
  unfold target
  rw [mark_eq ha hab hb he hf hg,show exterior f a b = exterior g a b from he.image_eq,
    he (show a ∈ rest a b from .inl (right_mem_Icc.mpr ha))]

lemma target_compact (f : Ω) (a b r : ℝ) (x : ℂ) : IsCompact (target f a b r x) :=
  (isCompact_closedBall _ _).inter_left (related_closed (compact_exterior _ _ _).isClosed _)

end
end Conjectures.BrownianBuriedPoints.ClockAux
