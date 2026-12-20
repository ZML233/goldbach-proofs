import Conjectures.BrownianBuriedPoints.ContinuousFront.Links

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {r ρ ε : ℝ} {x y z c : ℂ} {C D : Set ℂ}

namespace Links

def line (L : Links μ r) (x y : ℂ) (C : Set ℂ) :=
  IsPreconnected C ∧ (∃ D ⊆ C, L.A x D) ∧ ∃ D ⊆ C, L.B y D

lemma ends (L : Links μ r) (h : L.line x y C) :
    (C ∩ ball x r).Nonempty ∧ (C ∩ ball y r).Nonempty := by
  obtain ⟨_,⟨A,hA,hA'⟩,B,hB,hB'⟩ := h
  obtain ⟨_,⟨⟨a,ha⟩,_⟩,h₁⟩ := L.left x _ hA'
  obtain ⟨_,⟨⟨b,hb⟩,_⟩,h₂⟩ := L.right y _ hB'
  exact ⟨⟨a,hA ha,h₁ ha⟩,b,hB hb,h₂ hb⟩

lemma link (L : Links μ r) (h : L.line x y C) (h' : L.line y z D) :
    L.line x z (C ∪ D) := by
  obtain ⟨hp,⟨A,hA,hA'⟩,B,hB,hB'⟩ := h
  obtain ⟨hq,⟨E,hE,hE'⟩,F,hF,hF'⟩ := h'
  obtain ⟨w,hw,hw'⟩ := L.meet.self_of_nhds y y (sub_self _) E B hE' hB'
  exact ⟨hp.union' ⟨w,hB hw',hE hw⟩ hq,⟨A,hA.trans subset_union_left,hA'⟩,
    F,hF.trans subset_union_right,hF'⟩

theorem play (L : Links (P.prod P) r) (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hr : ρ ≤ 1) (he : 0 < ε) (hx : dist x c + r ≤ ρ) (hy : dist y c + r ≤ ρ) :
    canDo (P.prod P) (closedBall c (ρ+ε)) (closedBall c ρ) (present (L.line x y)) := by
  let K := closedBall c (ρ-r)
  have hk : IsPreconnected K := (convex_closedBall c (ρ-r)).isPreconnected
  have hsub (x : ℂ) (hx : x ∈ K) : ball x r ⊆ closedBall c ρ := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle _ x _).trans
      (by linarith [mem_ball.mp hz,mem_closedBall.mp hx]))
  let G (s t : ℂ) := canDo (P.prod P) (closedBall c (ρ+ε)) (closedBall c ρ) (present (L.line s t))
  have short (s t : ℂ) (hs : s ∈ K) (ht : t ∈ K)
      (h : ∀ C D, L.A s C → L.B t D → (C ∩ D).Nonempty) : G s t := by
    refine canDo.combine hB (L.makeA s _ _ _ hr he (hsub _ hs))
      (L.makeB t _ _ _ hr he (hsub _ ht)) (present_mono _) (present_mono _) ?_
    intro S ha hb F
    obtain ⟨C,hc,hc'⟩ := ha F
    obtain ⟨D,hd,hd'⟩ := hb F
    exact ⟨C ∪ D,union_subset hc hd,(L.left _ _ hc').2.1.2.union' (h C D hc' hd')
      (L.right _ _ hd').2.1.2,⟨C,subset_union_left,hc'⟩,D,subset_union_right,hd'⟩
  refine hk.induction₂' G ?_ ?_ (mem_closedBall.mpr (le_sub_iff_add_le.mpr hx))
    (mem_closedBall.mpr (le_sub_iff_add_le.mpr hy))
  · intro s hs
    have h₁ : Tendsto (fun t => t-s) (𝓝 s) (𝓝 0) := by
      simpa [ContinuousAt,Pi.sub_def] using (continuousAt_id (x := s)).sub (continuousAt_const (y := s))
    have h₂ : Tendsto (fun t => s-t) (𝓝 s) (𝓝 0) := by
      simpa [ContinuousAt,Pi.sub_def] using (continuousAt_const (y := s)).sub (continuousAt_id (x := s))
    filter_upwards [self_mem_nhdsWithin,(h₁.eventually L.meet).filter_mono nhdsWithin_le_nhds,
      (h₂.eventually L.meet).filter_mono nhdsWithin_le_nhds] with t ht h h'
    exact ⟨short s t hs ht (h s t rfl),short t s ht hs (h' t s rfl)⟩
  intro s t u _ _ _ h h'
  refine canDo.combine hB h h' (present_mono _) (present_mono _) ?_
  intro S hs ht F
  obtain ⟨C,hc,hc'⟩ := hs F
  obtain ⟨D,hd,hd'⟩ := ht F
  exact ⟨C ∪ D,union_subset hc hd,L.link hc' hd'⟩

end Links

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
