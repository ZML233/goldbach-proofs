import Conjectures.BrownianBuriedPoints.FiniteArms.Geometry

/-
SPDX-License-Identifier: Apache-2.0
Adapts FiniteContact.Rescale and FiniteContact.Links to deletion of
fewer than a fixed number of points.
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, Intersection, FrozenTargets, Excursions, Splice and Avoidance.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

open Metric

def mark (m : ℕ) (L : Links) (r : ℝ) := survives m (L.witness r)

def frequent (m : ℕ) (L : Links) (μ : Measure Ω) (p : ℝ) :=
  ∀ r : ℝ, 0 < r → r ≤ 1/2 → ∀ z : ℂ, ‖z‖ = r →
    p/2 ≤ μ.real (trial (mark m L r) r z)

lemma scale_many {S U : Set ℂ} {m : ℕ} {r : ℝ} (hr : 0 < r) (h : survives m shape S)
    (hs : MapsTo (fun z => (r:ℂ)*z) S U) : mark m meshLinks r U := by
  classical
  intro F hf
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let E := F.image (fun z => z / (r:ℂ))
  have he : E.card < m := lt_of_le_of_lt Finset.card_image_le hf
  obtain ⟨C,hc,hq⟩ := h E he
  refine ⟨_,?_,hr,C,hq,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨hs (hc hz).1,fun h' => (hc hz).2
    (Finset.mem_image.mpr ⟨_,h',mul_div_cancel_left₀ _ hr'⟩)⟩

lemma scale_trial {m : ℕ} {r τ : ℝ} (hr : 0 < r) (ht : 0 < τ)
    {f g : Ω} (hx : ∀ t, 0 ≤ t → X g (τ*t) = (r:ℂ)*X f t)
    {z : ℂ} (h : f ∈ trial (survives m shape) 1 z) :
    g ∈ trial (mark m meshLinks r) r ((r:ℂ)*z) := by
  obtain ⟨⟨t,ht',hs,he⟩,u,hu,hb,hm,hu'⟩ := h
  have eq (s : ℝ) (hs0 : 0 ≤ s) :
      ‖(r:ℂ)*z + X g (τ*s)‖ = r * ‖z + X f s‖ := by
    rw [hx s hs0,← mul_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have stay (s : ℝ) (hs0 : 0 ≤ s)
      (h1 : 1/2 < ‖z + X f s‖ ∧ ‖z + X f s‖ < 2*1) :
      r/2 < ‖(r:ℂ)*z + X g (τ*s)‖ ∧ ‖(r:ℂ)*z + X g (τ*s)‖ < 2*r := by
    rw [eq s hs0]
    constructor
    · linarith [mul_lt_mul_of_pos_left h1.1 hr]
    · linarith [mul_lt_mul_of_pos_left h1.2 hr]
  refine ⟨⟨τ*t,mul_pos ht ht',?_,?_⟩,τ*u,mul_nonneg ht.le hu,?_,?_,?_⟩
  · intro v hv
    have hv0 := div_nonneg hv.1 ht.le
    have hv1 : v/τ < t := (div_lt_iff₀ ht).mpr (by rw [mul_comm]; exact hv.2)
    simpa only [mul_div_cancel₀ _ ht.ne'] using stay _ hv0 (hs _ ⟨hv0,hv1⟩)
  · rw [eq t ht'.le,he]; ring
  · intro v hv
    have hv0 := div_nonneg hv.1 ht.le
    have hv1 : v/τ ≤ u := (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact hv.2)
    simpa only [mul_div_cancel₀ _ ht.ne'] using stay _ hv0 (hb _ ⟨hv0,hv1⟩)
  · apply scale_many hr hm
    rintro _ ⟨s,hss,rfl⟩
    exact ⟨τ*s,⟨mul_nonneg ht.le hss.1,mul_le_mul_of_nonneg_left hss.2 ht.le⟩,by
      dsimp only
      rw [hx s hss.1,mul_add]⟩
  rw [eq u hu]
  exact lt_mul_of_one_lt_right hr hu'

theorem marks_exist {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (m : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ frequent m meshLinks (P.prod P) p := by
  have hs : sphere (0:ℂ) 1 ⊆ band := by
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    change 1/2 < ‖z‖ ∧ ‖z‖ < 2
    rw [hz]; norm_num
  obtain ⟨p,hp,hp'⟩ := uniform_compact (many_shapes hB m) (isCompact_sphere _ _) hs
  refine ⟨min p 1,lt_min hp zero_lt_one,min_le_right _ _,?_⟩
  intro r hr _ z hz
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB.toIsPreBrownianReal hr'
  have hzm : z / (r:ℂ) ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_div,hz,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_self hr.ne']
  refine (show min p 1 / 2 ≤ p by linarith [min_le_left p (1:ℝ)]).trans
    ((hp' _ hzm).trans (image_probability hφ ?_))
  intro f hf
  simpa only [mul_div_cancel₀ _ hr'] using scale_trial hr ht (hx f) hf

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
