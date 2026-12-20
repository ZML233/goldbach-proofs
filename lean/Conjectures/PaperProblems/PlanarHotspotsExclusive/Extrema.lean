import Conjectures.PaperProblems.PlanarHotspotsExclusive.Correction
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Trace

/- SPDX-License-Identifier: Apache-2.0
The Hodge inequality applied to real combinations of the two multipliers
excludes a zero of the gradient at the distinguished point.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

variable {D : Domain}
namespace Chart

variable (c : Chart D) {x : ℂ}

lemma average_eq (F H : ℂ → ℂ) (hx : x ∈ D.V) :
    average (c.plus F H) (c.minus F H) x =
    scale (fun y => (c.w y).re) F x + c.e x * average (c.Q H) (c.P F H) x := by
  rw [average,c.plus_eq F H hx,c.minus_eq F H hx,scale,re_identity,average]
  ring

lemma skew_eq (F H : ℂ → ℂ) (hx : x ∈ D.V) :
    skew (c.plus F H) (c.minus F H) x =
    scale (fun y => (c.w y).im) F x + c.e x * skew (c.Q H) (c.P F H) x := by
  rw [skew,c.plus_eq F H hx,c.minus_eq F H hx,scale,im_identity,skew]
  ring

namespace Correction
variable {c : Chart D} {u : ℂ → ℝ} {H : ℂ → ℂ}
    (k : Correction c (gradient u) H) (h : Critical D (gradient u)) (hu : Mode D u)
include k h hu

lemma average_normal :
    Normal D (average (c.plus (gradient u) H) (c.minus (gradient u) H)) := by
  have ha := k.plus_smooth h
  have hb := k.minus_smooth h
  have hd := (average_lp (k.plus_der h) (k.minus_der h)).ae_eq (average_dz ha hb).symm
  exact c.trial_normal (average_sm ha hb) (average_lp (k.plus_lp h) (k.minus_lp h)) hd
    (c.re_factor.normal hu) (c.re_factor.scale_sm hu.grad_sm)
    (average_lp k.Q_lp (k.P_lp h)) (average_near k.Q_near (k.P_near h))
    fun _ hx => c.average_eq _ _ hx

lemma skew_normal :
    Normal D (skew (c.plus (gradient u) H) (c.minus (gradient u) H)) := by
  have ha := k.plus_smooth h
  have hb := k.minus_smooth h
  have hd := (skew_lp (k.plus_der h) (k.minus_der h)).ae_eq (skew_dz ha hb).symm
  exact c.trial_normal (skew_sm ha hb) (skew_lp (k.plus_lp h) (k.minus_lp h)) hd
    (c.im_factor.normal hu) (c.im_factor.scale_sm hu.grad_sm)
    (skew_lp k.Q_lp (k.P_lp h)) (skew_near k.Q_near (k.P_near h))
    fun _ hx => c.skew_eq _ _ hx

theorem contradiction : False := by
  have h₁ := (k.average_normal h hu).hodge
  have h₂ := (k.skew_normal h hu).hodge
  have ha := k.plus_smooth h
  have hb := k.minus_smooth h
  rw [sq_congr (average_dz ha hb)] at h₁
  rw [sq_congr (skew_dz ha hb)] at h₂
  have he := k.comparison h
  rw [← mix_sq (k.plus_der h) (k.minus_der h),← mix_sq (k.plus_lp h) (k.minus_lp h)] at he
  linarith only [h₁,h₂,he]

end Correction
end Chart

theorem Mode.noncritical {u : ℂ → ℝ} (hu : Mode D u) : gradient u D.p ≠ 0 := by
  intro hz
  have h := hu.critical hz
  obtain ⟨c⟩ := Chart.exists_chart D
  obtain ⟨H,k⟩ := c.exists_correction h
  exact k.contradiction h hu

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
The planar boundary and exclusion conclusions. The final compactness and
local-extremum argument is adapted from OpenAI, OAI-369, Variational.lean,
at d8a83e95f2784780115951f4e26343f0de305676. See LICENSE and NOTICE.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

variable {Ω : Set Plane} {u : Plane → ℝ}

theorem no_critical_point (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω)
    (hs : ContDiffOn ℝ ∞ u Ω) (ht : ContinuousOn u (closure Ω))
    (hg : IntegrableOn (fun x => ‖gradient u x‖^2) Ω) (hn : ∃ x ∈ Ω, u x ≠ 0)
    (hw : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f →
      (∫ x in Ω, inner ℝ (gradient u x) (gradient f x)) =
        sInf (quotients Ω) * ∫ x in Ω, u x * f x) :
    ∀ x ∈ Ω, gradient u x ≠ 0 := by
  intro x hx hz
  let e := Complex.orthonormalBasisOneI.repr
  have h := pull_mode e ho hb hc hx hs ht hg hn hw
  apply h.noncritical
  change gradient (u ∘ e) (e.symm x) = 0
  have hd : DifferentiableAt ℝ u (e (e.symm x)) := by
    rw [e.apply_symm_apply]
    exact (hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  rw [grad_pull e hd,e.apply_symm_apply,hz,map_zero]

theorem strict_extrema (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω)
    (hne : Ω.Nonempty) (hs : ContDiffOn ℝ ∞ u Ω) (ht : ContinuousOn u (closure Ω))
    (hg : IntegrableOn (fun x => ‖gradient u x‖^2) Ω) (hn : ∃ x ∈ Ω, u x ≠ 0)
    (hw : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f →
      (∫ x in Ω, inner ℝ (gradient u x) (gradient f x)) =
        sInf (quotients Ω) * ∫ x in Ω, u x * f x) :
    (∃ x ∈ frontier Ω, IsMaxOn u (closure Ω) x) ∧
    (∃ x ∈ frontier Ω, IsMinOn u (closure Ω) x) ∧
    ∀ x ∈ Ω, ¬ IsMaxOn u (closure Ω) x ∧ ¬ IsMinOn u (closure Ω) x := by
  have h := no_critical_point ho hb hc hs ht hg hn hw
  have he (x : Plane) (hx : x ∈ Ω) :
      ¬ IsMaxOn u (closure Ω) x ∧ ¬ IsMinOn u (closure Ω) x := by
    have hc' : closure Ω ∈ 𝓝 x := mem_of_superset (ho.mem_nhds hx) subset_closure
    constructor
    · intro hm
      apply h x hx
      simp [gradient,(hm.isLocalMax hc').fderiv_eq_zero]
    · intro hm
      apply h x hx
      simp [gradient,(hm.isLocalMin hc').fderiv_eq_zero]
  obtain ⟨a,ha,hmax⟩ := hb.isCompact_closure.exists_isMaxOn hne.closure ht
  obtain ⟨b,hb',hmin⟩ := hb.isCompact_closure.exists_isMinOn hne.closure ht
  rw [frontier,ho.interior_eq]
  exact ⟨⟨a,⟨ha,fun hx => (he a hx).1 hmax⟩,hmax⟩,
    ⟨b,⟨hb',fun hx => (he b hx).2 hmin⟩,hmin⟩,he⟩

end PlanarHotspotsExclusiveProof
end
