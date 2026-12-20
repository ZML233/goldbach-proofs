import Conjectures.Erdos.P114.M0323
import Conjectures.Erdos.P114.M0194
noncomputable section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem source_flow_lemniscate_image (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    Φ β '' lemniscate (F 0) = (F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1) := by
  have hfib (v : ℂ) (hv : ‖v‖ = 1) :
      Φ β '' {z | (F 0).eval z = v} = {z | (F β).eval z = mobius β v} := by
    apply image_fiber_of_roots_map
    · rw [(hF 0 (mem_ball_self hR)).2]; omega
    · rw [(hF β hβ).2]; omega
    · exact mobius_source_fiber_roots n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj β hβ v
        (by simpa only [hv, mul_one] using hR1)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hv : ‖(F 0).eval z‖ = 1 := hz
    refine ⟨(F 0).eval z, by simpa only [mem_sphere, dist_zero_right] using hv, ?_⟩
    exact (hcomp z (by simpa only [hv, mul_one] using hR1) β hβ).symm
  · rintro ⟨v, hv, heq⟩
    have hv' : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hv
    have hw : w ∈ {z | (F β).eval z = mobius β v} := heq.symm
    rw [← hfib v hv'] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    refine ⟨z, ?_, rfl⟩
    change ‖(F 0).eval z‖ = 1
    rw [show (F 0).eval z = v from hz, hv']
theorem source_flow_length_formula (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
      ∫⁻ z in lemniscate (F 0), (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  rw [← source_flow_lemniscate_image n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp hinj β hβ]
  have hdom (z : ℂ) (hz : z ∈ lemniscate (F 0)) : R * ‖(F 0).eval z‖ < 1 := by
    rw [show ‖(F 0).eval z‖ = 1 from hz, mul_one]
    exact hR1
  apply lemniscate_image_length (F 0) (by rw [(hF 0 (mem_ball_self hR)).2]; omega)
    (Φ β) (deriv (Φ β)) ((hinj β hβ).mono (by intro z hz; exact hdom z hz))
  · intro z hz
    exact (hanalytic β hβ z (hdom z hz)).hasStrictDerivAt
  · intro z hz
    exact source_family_derivative_ne_zero n hn F R hR Φ hF hder hΦ0 hΦ hcomp
      hanalytic β z hβ (hdom z hz)
end EHP
