import Conjectures.BrownianBuriedPoints.Clock.LocalMass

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

variable {f : Ω} {s c : ℝ} {M : ℕ} {e : Option Route} {x z : ℂ}

def lower (f : Ω) (C : Set ℂ) (c : ℝ) (M j : ℕ) (x : ℂ) :=
  c * (dy j)^(2*M) ≤ (occMass f 1 (C ∩ ball x (dy j))).toReal

lemma mark_bound (ht : tame f) (hs : s ∈ I_unit) (hv : valid f s c M)
    (hm : mark f s e ∈ cluster f (X f s)) :
    ∀ᶠ j in atTop, ∀ y ∈ RClass (T f 1) (mark f s e), apart f s e y (dy j) →
      c * (dy j)^(2*M) ≤
        (occMass f 1 (cluster f (mark f s e) ∩ ball y (dy j/2))).toReal := by
  obtain ⟨N,hN⟩ := radius_bound f
  obtain ⟨N',hN'⟩ := radius_bound (back f)
  filter_upwards [ht,hv.1 e N,hv.2 (opposite e) N'] with j hq h h' y hy hd
  obtain ⟨t,ht',he⟩ := hy.2.1
  obtain ⟨i,hi⟩ := cover_cell ht' j
  have hw : y ∈ segment f (left i) (right i) := ⟨_,hi,he⟩
  obtain ⟨hel,hx⟩ := eligible_for hs hm (hq i) hw (dy_pos j) hd
  have hb := h' i.rev
  rw [(reverse_cell i).1,(reverse_cell i).2] at hb
  have ha := left_nonneg i
  have hab := (cell_lt i).le
  have hu := right_le i
  exact two_sided_mass ha hab hu (dy_pos j) hN hN' (hq i) hel hw hd.1
    (enters ha hab hu hx hy hw) (h i) hb

lemma far_direct (ht : tame f) (hs : s ∈ I_unit) (hv : valid f s c M) :
    ∀ᶠ j in atTop, ∀ y ∈ RClass (T f 1) (X f s), dy j/4 ≤ dist y (X f s) →
      c * (dy j)^(2*M) ≤
        (occMass f 1 (RClass (T f 1) (X f s) ∩ ball y (dy j/2))).toReal := by
  have h := mark_bound ht hs hv (e := none) (mem_insert _ _)
  filter_upwards [h] with j hj y hy hd
  rw [← cluster_eq (show X f s ∈ T f 1 from ⟨s,hs,rfl⟩)]
  exact hj y hy ⟨hd,.inl rfl⟩

lemma far_label (ht : tame f) (hs : s ∈ I_unit) (hv : valid f s c M)
    (hz : X f s ∈ RClass (T f 1) x) :
    ∀ᶠ j in atTop, ∀ y ∈ RClass (T f 1) x,
      (∀ p ∈ RClass (T f 1) (X f s), dy j/4 ≤ dist y p) →
        lower f (RClass (T f 1) x) c M j y := by
  by_cases h : RClass (T f 1) x ⊆ RClass (T f 1) (X f s)
  · refine Eventually.of_forall fun j y hy h' => ?_
    have he := h' y (h hy)
    rw [dist_self] at he
    exact (he.not_gt (by have := dy_pos j; positivity)).elim
  obtain ⟨d,hd⟩ := exceptional (related_swap hz) h
  have he : mark f s (some d) = x := by
    change label f (cluster f (X f s)) d = x
    rw [cluster_eq hz.2.1]
    exact hd
  have hm : mark f s (some d) ∈ cluster f (X f s) := by
    rw [he,cluster_eq hz.2.1]
    exact related_swap hz
  filter_upwards [mark_bound ht hs hv hm] with j hj y hy hp
  have h' : apart f s (some d) y (dy j) := by
    unfold apart
    rw [he,cluster_eq hz.2.1]
    exact ⟨hp x (related_swap hz),.inr hp⟩
  have hy' : y ∈ RClass (T f 1) (mark f s (some d)) := he.symm ▸ hy
  have hle := hj y hy' h'
  rw [he,cluster_eq hz.1] at hle
  exact hle.trans (occ_le _ (inter_subset_inter Subset.rfl
    (ball_subset_ball (half_le_self (dy_pos _).le))))

lemma anchored (ht : tame f) (hs : s ∈ I_unit) (hv : valid f s c M)
    (hz : X f s ∈ RClass (T f 1) x)
    (hsub : RClass (T f 1) (X f s) ⊆ RClass (T f 1) x) :
    ∀ᶠ j in atTop, ∀ y ∈ RClass (T f 1) x, dy j ≤ dist y (X f s) →
      lower f (RClass (T f 1) x) c M j y := by
  filter_upwards [far_direct ht hs hv,far_label ht hs hv hz] with j h₁ h₂ y hy hd
  by_cases h : ∀ p ∈ RClass (T f 1) (X f s), dy j/4 ≤ dist y p
  · exact h₂ y hy h
  push Not at h
  obtain ⟨p,hp,hyp⟩ := h
  have hl : dy j/4 ≤ dist p (X f s) := by linarith [dist_triangle y p (X f s),dy_pos j]
  refine (h₁ p hp hl).trans (occ_le _ (inter_subset_inter hsub ?_))
  intro w hw
  exact mem_ball.mpr ((dist_triangle w p y).trans_lt (by
    rw [dist_comm p y]; linarith [mem_ball.mp hw,dy_pos j]))

end
end Conjectures.BrownianBuriedPoints.ClockAux
