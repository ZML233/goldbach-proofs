import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.LastSide
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Smooth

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

variable {A B S U V : Set ℂ} {f : Ω} {x : ℂ} {a t r : ℝ} {D : Finset ℂ}

lemma Color.cross (h : Color S A U V D) (hx : x ∈ reach S A) (ha : x ∉ A)
    (hr : 0 < r) (E : Finset ℂ) :
    ∃ g : ℝ → ℂ, ContinuousOn g I_unit ∧ g '' I_unit ⊆ S \ (E : Set ℂ) ∧
      g '' I_unit ⊆ U ∧ g 0 ∈ A ∧ g 1 ∈ closedBall x r := by
  classical
  obtain ⟨g,hg,hs,h₀,h₁⟩ := avoid_cut (D ∪ E) (hx.resolve_left ha _ hr _)
  exact ⟨g,hg,fun _ hz => ⟨(hs hz).1,fun h' => (hs hz).2 (Finset.mem_union.mpr (.inr h'))⟩,
    h.avoid hg (fun _ hz => ⟨(hs hz).1,fun h' => (hs hz).2 (Finset.mem_union.mpr (.inl h'))⟩)
      h₀,h₀,h₁⟩

lemma old_reach (ha : IsClosed A) (h : Color (T f t) A U V D)
    (hr : X f t ∈ reach (T f t) A) (ha₀ : 0 ≤ a)
    (hend : MapsTo (X f) (Ico a t) V) (hx : X f t ∉ U) :
    X f t ∈ reach (T f a) A := by
  by_contra hn
  obtain ⟨hn',r,hr',E,L,R,hl,hr'',hd,hc,h₁,h₂⟩ := no_reach_sep ha ha₀ hn
  obtain ⟨g,hg,hs,hu,hg₀,hg₁⟩ := h.cross hr hn' hr' E
  have hsub : g '' I_unit ⊆ T f a \ (E : Set ℂ) := by
    intro z hz
    refine ⟨?_,(hs hz).2⟩
    have hm := hu hz
    obtain ⟨s,hs',rfl⟩ := (hs hz).1
    rcases le_or_gt s a with e|e
    · exact ⟨s,⟨hs'.1,e⟩,rfl⟩
    rcases hs'.2.eq_or_lt with he|he
    · exact False.elim (hx (he ▸ hm))
    exact False.elim (disjoint_left.mp h.disj hm (hend ⟨e.le,he⟩))
  have h₀ := mem_image_of_mem g zero_mem_I_unit
  have h₁' := mem_image_of_mem g one_mem_I_unit
  exact disjoint_left.mp hd ((isPreconnected_Icc.image g hg).subset_left_of_subset_union
    hl hr'' hd (hsub.trans hc) ⟨_,h₀,h₁ ⟨hg₀,hsub h₀⟩⟩ h₁') (h₂ ⟨hg₁,hsub h₁'⟩)

/-- A separator on the last piece would separate the full crossing. Extend
its outer side over the exterior of the disk and restrict its inner side. -/

lemma new_reach (hb : IsClosed B) (h : Color (T f t) B V U D)
    (hr : X f t ∈ reach (T f t) B) (hx : X f t ∉ B)
    (ha : 0 ≤ a) (ht : a < t) (hc : X f t ∉ closure (T f a ∩ V)) :
    ∃ r : ℚ, 0 < (r:ℝ) ∧ rough f a t r := by
  classical
  obtain ⟨s,hs,hs'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hb.union isClosed_closure).isOpen_compl.mem_nhds
      (show X f t ∉ B ∪ closure (T f a ∩ V) from fun h' => h'.elim hx hc))
  obtain ⟨r,hr₀,hrs⟩ := exists_rat_btwn hs
  refine ⟨r,hr₀,?_⟩
  by_contra hn
  unfold rough at hn
  rw [backTrace_eq ha ht.le] at hn
  obtain ⟨_,δ,hδ,E,hE⟩ := no_reach_sep (closed_outside r) zero_le_one hn
  rw [← backTrace_eq ha ht.le] at hE
  obtain ⟨L,R,hl,hr',hd,hcov,hout,hin⟩ := hE
  let φ (z : ℂ) := X f t - z
  obtain ⟨g,hg,hsub,hV,h₀,h₁⟩ := h.cross hr hx (lt_min hδ (half_pos hr₀)) (E.image φ)
  let C := (φ ∘ g) '' I_unit
  have hp : IsPreconnected C :=
    isPreconnected_Icc.image _ ((continuous_const.sub continuous_id).comp_continuousOn hg)
  have he (z : ℂ) (hz : z ∈ C) (hbz : z ∈ closedBall 0 (r:ℝ)) :
      z ∈ backTrace f a t \ (E : Set ℂ) := by
    obtain ⟨u,hu,rfl⟩ := hz
    have hgu := mem_image_of_mem g hu
    have hm : g u ∈ closedBall (X f t) s := by
      rw [mem_closedBall,dist_comm,dist_eq_norm]
      rw [mem_closedBall,dist_zero_right] at hbz
      exact hbz.trans hrs.le
    have hnew : g u ∉ T f a :=
      fun hh => hs' hm (.inr (subset_closure ⟨hh,hV hgu⟩))
    refine ⟨?_,fun hh => (hsub hgu).2 (Finset.mem_image.mpr
      ⟨_,hh,show φ (φ (g u)) = g u from sub_sub_cancel _ _⟩)⟩
    obtain ⟨v,hv,hv'⟩ := (hsub hgu).1
    have hv₀ : a ≤ v := le_of_not_gt fun h' => hnew ⟨v,⟨hv.1,h'.le⟩,hv'⟩
    exact ⟨v,⟨hv₀,hv.2⟩,congrArg φ hv'⟩
  let L' := L ∪ (closedBall (0:ℂ) (r:ℝ))ᶜ
  let R' := R ∩ ball (0:ℂ) (r:ℝ)
  have hdis : Disjoint L' R' := disjoint_left.mpr fun _ hu hv =>
    hu.elim (fun h' => disjoint_left.mp hd h' hv.1) (fun h' => h' (ball_subset_closedBall hv.2))
  have hc' : C ⊆ L' ∪ R' := by
    intro z hz
    by_cases hball : z ∈ closedBall 0 (r:ℝ)
    swap
    · exact .inl (.inr hball)
    have hmem := he z hz hball
    by_cases hball' : z ∈ ball 0 (r:ℝ)
    · exact (hcov hmem).imp (fun h' => .inl h') (fun h' => ⟨h',hball'⟩)
    rw [mem_ball,dist_zero_right,not_lt] at hball'
    exact .inl (.inl (hout ⟨hball',hmem⟩))
  have hstart : φ (g 0) ∈ L' := by
    right
    intro h'
    apply hs' _ (.inl h₀)
    rw [mem_closedBall,dist_zero_right] at h'
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact h'.trans hrs.le
  have hz₀ : φ (g 0) ∈ C := mem_image_of_mem (φ ∘ g) zero_mem_I_unit
  have hz₁ : φ (g 1) ∈ C := mem_image_of_mem (φ ∘ g) one_mem_I_unit
  have hnear : dist (φ (g 1)) 0 ≤ min δ ((r:ℝ)/2) := by
    rw [dist_zero_right]
    rw [mem_closedBall,dist_comm,dist_eq_norm] at h₁
    exact h₁
  have hball : φ (g 1) ∈ ball 0 (r:ℝ) := mem_ball.mpr
    ((hnear.trans (min_le_right _ _)).trans_lt (half_lt_self hr₀))
  have hfinish : φ (g 1) ∈ R' := ⟨hin ⟨mem_closedBall.mpr
    (hnear.trans (min_le_left _ _)),he _ hz₁ (ball_subset_closedBall hball)⟩,hball⟩
  exact disjoint_left.mp hdis (hp.subset_left_of_subset_union
    (hl.union isClosed_closedBall.isOpen_compl) (hr'.inter isOpen_ball) hdis hc'
    ⟨_,hz₀,hstart⟩ hz₁) hfinish

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
