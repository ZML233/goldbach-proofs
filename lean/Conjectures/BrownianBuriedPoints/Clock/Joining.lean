import Conjectures.BrownianBuriedPoints.Clock.Samples
import Conjectures.BrownianBuriedPoints.Clock.Foundation.Trials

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

variable {S S' A B U V C : Set ℂ} {D : Finset ℂ} {x y w z : ℂ} {r a b : ℝ}

lemma convey {φ : ℂ → ℂ} (hc : Continuous φ) (hi : Function.Injective φ)
    (hm : MapsTo φ S S') (h : y ∈ RClass S x) : φ y ∈ RClass S' (φ x) := by
  refine ⟨hm h.1,hm h.2.1,h.2.2.imp (congrArg φ) ?_⟩
  intro h' δ hδ n
  obtain ⟨u,hu,hu'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) δ hδ
  obtain ⟨v,hv,hv'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := y)) δ hδ
  obtain ⟨g,hg,hd⟩ := h' _ (lt_min hu hv) n
  refine ⟨fun i => φ ∘ g i,fun i => ⟨hc.comp_continuousOn (hg i).1,
    fun _ h₁ _ h₂ he => (hg i).2.1 h₁ h₂ (hi he),fun _ ht => hm ((hg i).2.2.1 ht),
    hu' (lt_min_iff.mp (mem_ball.mp (hg i).2.2.2.1)).1,
    hv' (lt_min_iff.mp (mem_ball.mp (hg i).2.2.2.2)).2⟩,?_⟩
  intro i j hij
  rw [image_comp,image_comp]
  exact disjoint_image_of_injective hi (hd i j hij)

lemma norm_le_norm_add_dist (x y : ℂ) : ‖x‖ ≤ ‖y‖ + dist x y := by
  rw [dist_eq_norm]; linarith [norm_sub_norm_le x y]

lemma touches (h : Color S (ball x r) U V D) (hr : 0 < r) (hy : y ∈ RClass S x)
    (hb : barrier a b C) (hcross : (‖x‖ < a ∧ b < ‖y‖) ∨ (‖y‖ < a ∧ b < ‖x‖))
    (hab : a ≤ b) : (C ∩ U).Nonempty := by
  have hne : x ≠ y := by
    rintro rfl
    rcases hcross with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith
  obtain ⟨δ,hδ,hgood⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ ball x δ, ∀ q ∈ ball y δ,
      (‖p‖ ≤ a ∧ b ≤ ‖q‖) ∨ (‖q‖ ≤ a ∧ b ≤ ‖p‖) := by
    rcases hcross with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · refine ⟨_,lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂),fun p hp q hq => .inl ?_⟩
      have hp' := (lt_min_iff.mp (mem_ball.mp hp)).1
      have hq' := (lt_min_iff.mp (mem_ball.mp hq)).2
      constructor <;> linarith [norm_le_norm_add_dist p x,norm_le_norm_add_dist y q,dist_comm y q]
    refine ⟨_,lt_min (sub_pos.mpr h₂) (sub_pos.mpr h₁),fun p hp q hq => .inr ?_⟩
    have hp' := (lt_min_iff.mp (mem_ball.mp hp)).1
    have hq' := (lt_min_iff.mp (mem_ball.mp hq)).2
    constructor <;> linarith [norm_le_norm_add_dist x p,norm_le_norm_add_dist q y,dist_comm x p]
  obtain ⟨g,hg,hs,h₀,h₁⟩ := avoid_cut D (hy.2.2.resolve_left hne _ (lt_min hr hδ) _)
  have h₀' := mem_image_of_mem g zero_mem_I_unit
  have h₁' := mem_image_of_mem g one_mem_I_unit
  have hi := hb.2 _ (isPreconnected_Icc.image _ hg)
  have hh : (g '' I_unit ∩ C).Nonempty := by
    rcases hgood _ (ball_subset_ball (min_le_right _ _) h₀) _
      (ball_subset_ball (min_le_right _ _) h₁) with h'|h'
    · exact hi _ h₀' h'.1 _ h₁' h'.2
    exact hi _ h₁' h'.1 _ h₀' h'.2
  obtain ⟨p,hp,hp'⟩ := hh
  exact ⟨p,hp',h.avoid hg hs (ball_subset_ball (min_le_left _ _) h₀) hp⟩

def pocket (S : Set ℂ) (r : ℝ) (w : ℂ) :=
  ‖w‖ ≤ r/4 ∧ ∃ y : ℂ, 3*r ≤ ‖y‖ ∧ w ∈ RClass S y

lemma join_barrier (hsep : RClass S x = RSep S x) (hr : 0 < r)
    (hp : (0:ℂ) ∈ RClass S x) (hx : 2*r < ‖x‖)
    (hf : fence r S) (hw : pocket S r w) : w ∈ RClass S x := by
  obtain ⟨hw,y,hy,h⟩ := hw
  rw [hsep]
  refine ⟨hp.1,h.2.1,.inr fun δ hδ n => ?_⟩
  rintro ⟨F,_,hF⟩
  obtain ⟨D,_,U,V,hU,hV⟩ := sides hF w
  obtain ⟨C,hC,hb⟩ := hf D
  obtain ⟨p,hp',hpU⟩ := touches hU hδ hp hb (.inr ⟨by rw [norm_zero]; linarith,hx⟩)
    (by linarith)
  obtain ⟨q,hq,hqV⟩ := touches hV hδ (related_swap h) hb
    (.inl ⟨by linarith,by linarith⟩) (by linarith)
  have he := hb.1.subset_left_of_subset_union hU.left hU.right hU.disj
    (hC.trans hU.cover) ⟨_,hp',hpU⟩
  exact disjoint_left.mp hU.disj (he hq) hqV

end
end Conjectures.BrownianBuriedPoints.ClockAux
