import Conjectures.BrownianBuriedPoints.ContinuousFront.Pinch

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets and Excursions (Apache-2.0).
-/

open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section
variable {S A A' B B' : Set ℂ} {D : Finset ℂ} {b t r : ℝ} {f : Ω} {p : ℂ}

lemma shrink_sep (h : FinSepSet S A B D) (ha : A' ⊆ A) (hb : B' ⊆ B) :
    FinSepSet S A' B' D := by
  obtain ⟨U,V,hu,hv,hd,hc,h₁,h₂⟩ := h
  exact ⟨U,V,hu,hv,hd,hc,fun _ h' => h₁ ⟨ha h'.1,h'.2⟩,fun _ h' => h₂ ⟨hb h'.1,h'.2⟩⟩

lemma future_mem_old (h : ∀ u > t, p ∈ T f u) : p ∈ T f t := by
  by_contra hn
  have ht : 0 ≤ t := by
    by_contra! hneg
    obtain ⟨u,hu,hneg'⟩ := exists_between hneg
    obtain ⟨s,hs,_⟩ := h u hu
    exact hneg'.not_ge (hs.1.trans hs.2)
  have hne : p ≠ X f t := fun he => hn ⟨t,⟨ht,le_rfl⟩,he.symm⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp (continuous_X f) t _ (dist_pos.mpr hne)
  obtain ⟨s,⟨hs,hs'⟩,he⟩ := h (t+δ/2) (by linarith)
  have hst : t < s := lt_of_not_ge (fun h' => hn ⟨s,⟨hs,h'⟩,he⟩)
  have hh := hd s (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]; linarith)
  rw [he] at hh
  exact lt_irrefl _ hh

lemma new_mem_tip_class (ht : 0 ≤ t) (hp : p ∉ reach (T f t) (bank b))
    (hplus : ∀ u > t, p ∈ reach (T f u) (bank b)) :
    p ∈ RClass (T f t) (X f t) := by
  classical
  have hne : X f t ≠ p := fun h => hp (h ▸ new_tip_in_bank_reach ht hp hplus)
  have hnb : p ∉ bank b := fun h => hp (.inl h)
  have hpt := future_mem_old (f := f) (t := t) fun u hu =>
    in_trace (compact_trace f u).isClosed (hplus u hu) hnb
  rw [T, RClass_eq_RSep (continuous_X f) ht]
  refine ⟨⟨t,⟨ht,le_rfl⟩,rfl⟩,hpt,.inr ?_⟩
  rintro r hr n ⟨E,_,hE⟩
  obtain ⟨_,s,hs,D,hD⟩ := no_reach_sep ht hp
  let δ := min s (min (r/2) (dist (X f t) p / 2))
  have hδ : 0 < δ := lt_min hs (lt_min (half_pos hr) (half_pos (dist_pos.mpr hne)))
  have hδr : δ < r := (min_le_of_right_le (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hδp : δ < dist (X f t) p :=
    (min_le_of_right_le (min_le_right _ _)).trans_lt (half_lt_self (dist_pos.mpr hne))
  have h₁ := flip_sep (shrink_sep hD Subset.rfl
    (closedBall_subset_closedBall (show δ ≤ s from min_le_left _ _)))
  have h₂ := flip_sep (shrink_sep hE Subset.rfl (closedBall_subset_ball hδr))
  refine combine_at_tip isClosed_closedBall (fun h => hδp.not_ge (mem_closedBall.mp h)) h₁ ?_
    (ball_mem_nhds _ hr) h₂
  intro u hu F hF
  exact not_arc_of_finSep ⟨F,Nat.lt_succ_self _,flip_sep hF⟩
    ((hplus u hu).resolve_left hnb δ hδ _)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
