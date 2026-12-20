import Conjectures.Erdos.P114.M0138
import Conjectures.Erdos.P114.M0337
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem normalized_mobius_flow_spec (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) :
    let q := circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)
    q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧
      ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ = 1 := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hnorm : ‖β‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hβ
  obtain ⟨ha, hpow⟩ := circleNormalizationScale_spec n (by omega) β hnorm
  dsimp only
  refine ⟨circleNormalizedPolynomial_monic (F β) (hF β hβ).1
      (by rw [(hF β hβ).2.1]; omega) β _ ha.ne',
    (circleNormalizedPolynomial_natDegree (F β) β _ ha.ne').trans (hF β hβ).2.1,
    circleNormalizedPolynomial_centered (F β) (hF β hβ).2.2
      (by rw [(hF β hβ).2.1]; exact hn) β _ ha.ne', ?_⟩
  rw [← (hF β hβ).2.1]
  apply circleNormalizedPolynomial_critical_on_unit_circle (F β)
    (by rw [(hF β hβ).2.1]; omega) β hnorm
  intro ζ hζ
  obtain ⟨w, hw, he⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht w hw => mobius_denominator_ne_zero (by simpa using ht)
      (hcv w ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega))).mp hw)).le)
    β hβ ζ hζ
  refine ⟨(F 0).eval w, ?_, he.symm⟩
  simpa only [mem_sphere, dist_zero_right] using hcv w hw
theorem normalized_source_flow_length (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    length (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)) =
      ENNReal.ofReal (circleNormalizationScale n β) *
        ∫⁻ z in lemniscate (F 0), (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hnorm : ‖β‖ < 1 := (show ‖β‖ < R by simpa using hβ).trans hR1
  obtain ⟨ha, hpow⟩ := circleNormalizationScale_spec n (by omega) β hnorm
  rw [circleNormalizedPolynomial_length (F β) β hnorm _ ha
    (by simpa only [(hF β hβ).2] using hpow)]
  rw [source_flow_length_formula n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp han hinj β hβ]
theorem circleNormalizationScale_circleMap (n : ℕ) (r θ : ℝ) (hr : 0 ≤ r) :
    circleNormalizationScale n (circleMap 0 r θ) =
      (1 - r ^ 2) ^ ((n : ℝ)⁻¹) := by
  have hm : ‖circleMap 0 r θ‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_nonneg hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ)
  simp only [circleNormalizationScale, hm]
theorem normalized_angular_average (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X])
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hd : ∀ θ : ℝ, (F (circleMap 0 r θ)).natDegree = n) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi),
        length (circleNormalizedPolynomial (F (circleMap 0 r θ)) (circleMap 0 r θ)
          (circleNormalizationScale n (circleMap 0 r θ))) =
    ENNReal.ofReal ((1 - r ^ 2) ^ ((n : ℝ)⁻¹)) *
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * Real.pi), μH[1]
          ((F (circleMap 0 r θ)).eval ⁻¹' (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1))) := by
  have hnorm (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_nonneg hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ)
  have he (θ : ℝ) :
      length (circleNormalizedPolynomial (F (circleMap 0 r θ)) (circleMap 0 r θ)
        (circleNormalizationScale n (circleMap 0 r θ))) =
      ENNReal.ofReal ((1 - r ^ 2) ^ ((n : ℝ)⁻¹)) * μH[1]
        ((F (circleMap 0 r θ)).eval ⁻¹' (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1)) := by
    obtain ⟨ha, hpow⟩ := circleNormalizationScale_spec n hn (circleMap 0 r θ)
      (by rw [hnorm]; exact hr1)
    rw [circleNormalizedPolynomial_length _ _ (by rw [hnorm]; exact hr1) _ ha
      (by rw [hd θ]; exact hpow), circleNormalizationScale_circleMap n r θ hr]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_left_comm _ _ _
end EHP
