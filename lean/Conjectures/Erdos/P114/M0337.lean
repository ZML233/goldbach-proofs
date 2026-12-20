import Conjectures.Erdos.P114.M0329
noncomputable section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem exists_mobius_deformation (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ F : ℂ → ℂ[X], ∃ Φ : ℂ → ℂ → ℂ,
      F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      (∀ z, R * ‖p.eval z‖ < 1 → Φ 0 z = z) ∧
      (∀ z, R * ‖p.eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) ∧
      (∀ z, R * ‖p.eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        (F β).eval (Φ β z) = mobius β (p.eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ β) {z | R * ‖p.eval z‖ < 1}) ∧
      (∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖p.eval z‖ < 1}) ∧
      (∀ β ∈ ball (0 : ℂ) R, ∀ z, R * ‖p.eval z‖ < 1 → deriv (Φ β) z ≠ 0) ∧
      (∀ β ∈ ball (0 : ℂ) R,
        Φ β '' lemniscate p = (F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) ∧
      (∀ β ∈ ball (0 : ℂ) R,
        μH[1] ((F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
          ∫⁻ z in lemniscate p, (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) := by
  obtain ⟨F, hF0, hF, hder⟩ := exists_global_mobius_polynomial_flow n hn p hp hd hc hcv
  obtain ⟨Φ, hΦ0, hΦ, hcomp, han, hinj⟩ := exists_univalent_source_flow_on_ball
    n hn F hF hder (by simpa only [hF0]) R hR hR1
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩
  have hder' := fun j β hβ => hder j β (hsub hβ)
  refine ⟨F, Φ, hF0, hF, hder, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hF0] using hΦ0
  · simpa only [hF0] using hΦ
  · simpa only [hF0] using hcomp
  · simpa only [hF0] using han
  · simpa only [hF0] using hinj
  · intro β hβ z hz
    exact source_family_derivative_ne_zero n hn F R hR Φ hF' hder' hΦ0 hΦ hcomp
      han β z hβ (by simpa only [hF0] using hz)
  · intro β hβ
    simpa only [hF0] using source_flow_lemniscate_image n hn F R hR hR1 Φ hF' hder'
      hΦ0 hΦ hcomp hinj β hβ
  · intro β hβ
    simpa only [hF0] using source_flow_length_formula n hn F R hR hR1 Φ hF' hder'
      hΦ0 hΦ hcomp han hinj β hβ
end EHP
