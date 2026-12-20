import Conjectures.BrownianBuriedPoints.ContinuousFront.Separation

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets and Excursions (Apache-2.0).
-/

open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section
variable {S A B C : Set ℂ} {D E : Finset ℂ} {b t r : ℝ} {f : Ω} {p : ℂ}

lemma flip_sep (h : FinSepSet S A B D) : FinSepSet S B A D := by
  obtain ⟨U,V,hu,hv,hd,hc,ha,hb⟩ := h
  exact ⟨V,U,hv,hu,hd.symm,fun _ hz => (hc hz).symm,hb,ha⟩

/-- If the tip is off the source, the source can have no finite separator
from a whole neighborhood of the tip when the target first appears on the right. -/
lemma combine_at_tip (ha : IsClosed A) (hta : X f t ∉ A)
    (hs : FinSepSet (T f t) A B D)
    (hn : ∀ u > t, ∀ F : Finset ℂ, ¬ FinSepSet (T f u) A B F)
    (hc : C ∈ 𝓝 (X f t)) : ¬ FinSepSet (T f t) A C E := by
  classical
  obtain ⟨U,V,hU,hV,hd,hc₁,ha₁,hb₁⟩ := hs
  rintro ⟨W,Z,hW,hZ,he,hc₂,ha₂,hb₂⟩
  let F := D ∪ E
  have left {z : ℂ} (hz : z ∈ T f t \ (F : Set ℂ)) : z ∈ T f t \ (D : Set ℂ) :=
    ⟨hz.1, fun h => hz.2 (Finset.mem_union.mpr (Or.inl h))⟩
  have right {z : ℂ} (hz : z ∈ T f t \ (F : Set ℂ)) : z ∈ T f t \ (E : Set ℂ) :=
    ⟨hz.1, fun h => hz.2 (Finset.mem_union.mpr (Or.inr h))⟩
  let L := (U ∩ W) \ (E : Set ℂ)
  have hl : IsOpen L := (hU.inter hW).sdiff E.finite_toSet.isClosed
  have hdis : Disjoint (V ∪ Z) L := disjoint_left.mpr fun _ h h' =>
    h.elim (fun h₁ => disjoint_left.mp hd h'.1.1 h₁) (fun h₂ => disjoint_left.mp he h'.1.2 h₂)
  have hcov : T f t \ (F : Set ℂ) ⊆ (V ∪ Z) ∪ L := by
    intro z hz
    rcases hc₁ (left hz) with u | v
    · rcases hc₂ (right hz) with w | z'
      · exact .inr ⟨⟨u,w⟩,(right hz).2⟩
      exact .inl (.inr z')
    exact .inl (.inl v)
  have hx := side_touch ha hta (hV.union hZ) hl hdis hcov
    (fun _ h => .inl (hb₁ ⟨h.1,left h.2⟩))
    (fun _ h => ⟨⟨ha₁ ⟨h.1,left h.2⟩,ha₂ ⟨h.1,right h.2⟩⟩,(right h.2).2⟩)
    (fun u hu h => hn u hu F (flip_sep h))
  obtain ⟨s,hpos,hs⟩ := Metric.mem_nhds_iff.mp hc
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hx _ isOpen_ball (mem_ball_self hpos)
  exact disjoint_left.mp he hz'.2.1.2 (hb₂ ⟨hs hz,hz'.1,hz'.2.2⟩)

lemma new_tip_in_bank_reach (ht : 0 ≤ t)
    (hp : p ∉ reach (T f t) (bank b)) (hplus : ∀ u > t, p ∈ reach (T f u) (bank b)) :
    X f t ∈ reach (T f t) (bank b) := by
  obtain ⟨hpb,r,hr,D,hD⟩ := no_reach_sep ht hp
  by_contra hx
  obtain ⟨hxb,s,hs,E,hE⟩ := no_reach_sep ht hx
  refine combine_at_tip (closed_bank b) (not_le.mpr hxb) hD ?_
    (closedBall_mem_nhds _ hs) hE
  intro u hu F hF
  exact not_arc_of_finSep ⟨F, Nat.lt_succ_self _,hF⟩
    ((hplus u hu).resolve_left (not_le.mpr hpb) r hr _)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
