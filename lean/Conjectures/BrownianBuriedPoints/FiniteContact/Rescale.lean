import Conjectures.BrownianBuriedPoints.FiniteContact.Similarity

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community Excursions, Avoidance and FrozenTargets modules, Apache-2.0.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase
noncomputable section

lemma trial_scale {μ : Measure Ω} (L : Layout μ) {r τ : ℝ} (hr : 0 < r) (ht : 0 < τ)
    {f g : Ω} (hx : ∀ t, 0 ≤ t → X g (τ*t) = (r:ℂ)*X f t)
    {z : ℂ} (h : f ∈ trial (present (L.route 1 2)) 1 z) :
    g ∈ trial (L.links.mark r) r ((r:ℂ)*z) := by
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
  · apply scale_mark L hr hm
    rintro _ ⟨s,hss,rfl⟩
    exact ⟨τ*s,⟨mul_nonneg ht.le hss.1,mul_le_mul_of_nonneg_left hss.2 ht.le⟩,by
      dsimp only
      rw [hx s hss.1,mul_add]⟩
  rw [eq u hu]
  exact lt_mul_of_one_lt_right hr hu'

theorem rescale {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (L : Layout (P.prod P))
    (h : Feasible (P.prod P) (present (L.route 1 2))) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ L.links.uniform (P.prod P) p := by
  have hs : sphere (0:ℂ) 1 ⊆ band := by
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    change 1/2 < ‖z‖ ∧ ‖z‖ < 2
    rw [hz]; norm_num
  obtain ⟨p,hp,hp'⟩ := uniform_compact h (isCompact_sphere _ _) hs
  refine ⟨min p 1,lt_min hp zero_lt_one,min_le_right _ _,?_⟩
  intro r hr _ z hz
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB hr'
  have hzm : z / (r:ℂ) ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_div,hz,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_self hr.ne']
  refine (show min p 1 / 2 ≤ p by linarith [min_le_left p (1:ℝ)]).trans
    ((hp' _ hzm).trans (image_probability hφ ?_))
  intro f hf
  simpa only [mul_div_cancel₀ _ hr'] using trial_scale L hr ht (hx f) hf

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
