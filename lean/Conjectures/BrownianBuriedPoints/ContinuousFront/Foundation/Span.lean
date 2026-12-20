import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Lane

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

variable {μ : Measure Ω} {K U : Set ℂ} {r : ℝ} {x y : ℂ}

def Chain.line (L : Chain μ K r) (x y : ℂ) (C : Set ℂ) :=
  IsCompact C ∧ IsPreconnected C ∧ (∀ z ∈ C, ∃ w ∈ K, z ∈ ball w r) ∧
    (∃ D ⊆ C, L.A x D) ∧ ∃ D ⊆ C, L.B y D

theorem Chain.span (L : Chain μ K r) (hk : IsPreconnected K) (hx : x ∈ K) (hy : y ∈ K) :
    Plan μ (present (L.line x y)) := by
  have short (s t : ℂ) (hs : s ∈ K) (ht : t ∈ K)
      (h : ∀ C D, L.A s C → L.B t D → (C ∩ D).Nonempty) :
      Plan μ (present (L.line s t)) := by
    refine .combine (L.makeA s hs) (L.makeB t ht) ?_
    intro S ha hb F
    obtain ⟨C,hc,hc'⟩ := ha F
    obtain ⟨D,hd,hd'⟩ := hb F
    obtain ⟨ci,cp,cb⟩ := L.left s C hc'
    obtain ⟨di,dp,db⟩ := L.right t D hd'
    exact ⟨C ∪ D,union_subset hc hd,ci.union di,cp.2.union' (h C D hc' hd') dp.2,
      fun _ h' => h'.elim (fun hz => ⟨s,hs,cb hz⟩) (fun hz => ⟨t,ht,db hz⟩),
      ⟨C,subset_union_left,hc'⟩,D,subset_union_right,hd'⟩
  refine hk.induction₂' (fun s t => Plan μ (present (L.line s t))) ?_ ?_ hx hy
  · intro s hs
    have h₁ : Tendsto (fun t => t-s) (𝓝 s) (𝓝 0) := by
      simpa [ContinuousAt,Pi.sub_def] using (continuousAt_id (x := s)).sub (continuousAt_const (y := s))
    have h₂ : Tendsto (fun t => s-t) (𝓝 s) (𝓝 0) := by
      simpa [ContinuousAt,Pi.sub_def] using (continuousAt_const (y := s)).sub (continuousAt_id (x := s))
    filter_upwards [self_mem_nhdsWithin,(h₁.eventually L.meet).filter_mono nhdsWithin_le_nhds,
      (h₂.eventually L.meet).filter_mono nhdsWithin_le_nhds] with t ht h h'
    exact ⟨short s t hs ht (h s t rfl),short t s ht hs (h' t s rfl)⟩
  intro s t u _ _ _ h h'
  refine .combine h h' ?_
  intro S ha hb F
  obtain ⟨C,hc,ci,cp,cb,hcs,D,hd,hd'⟩ := ha F
  obtain ⟨E,he,ei,ep,eb,⟨G,hg,hg'⟩,heu⟩ := hb F
  obtain ⟨z,hz,hz'⟩ := L.meet.self_of_nhds t t (sub_self _) G D hg' hd'
  obtain ⟨J,hj,hj'⟩ := hcs
  obtain ⟨M,hm,hm'⟩ := heu
  exact ⟨C ∪ E,union_subset hc he,ci.union ei,cp.union' ⟨z,hd hz',hg hz⟩ ep,
    fun _ h₀ => h₀.elim (cb _) (eb _),⟨J,hj.trans subset_union_left,hj'⟩,
    M,hm.trans subset_union_right,hm'⟩

lemma span_plan (L : Lock μ) (hk : IsPreconnected K) (hx : x ∈ K) (hy : y ∈ K)
    (hr : 0 < r) (hs : ∀ z ∈ K, ball z r ⊆ belt) :
    Plan μ (present (fun C => IsCompact C ∧ IsPreconnected C ∧
      (∀ z ∈ C, ∃ w ∈ K, z ∈ ball w r) ∧ (C ∩ ball x r).Nonempty ∧ (C ∩ ball y r).Nonempty)) := by
  obtain ⟨G⟩ := make_chain L hr hs
  refine present_change (G.span hk hx hy) ?_
  rintro C ⟨hc,hp,hs',⟨A,ha,ha'⟩,B,hb,hb'⟩
  obtain ⟨_,⟨⟨a,h₁⟩,_⟩,h₂⟩ := G.left x A ha'
  obtain ⟨_,⟨⟨b,h₃⟩,_⟩,h₄⟩ := G.right y B hb'
  exact ⟨hc,hp,hs',⟨a,ha h₁,h₂ h₁⟩,b,hb h₃,h₄ h₃⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
