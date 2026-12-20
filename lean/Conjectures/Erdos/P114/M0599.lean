import Conjectures.Erdos.P114.M0363
import Conjectures.Erdos.P114.M0329
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Conjectures.Erdos.P114.M0433
import Conjectures.Erdos.P114.M0590
section
noncomputable section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem source_averaged_length_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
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
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) :
    ∃ H : lemniscate (F 0) → ℂ → ℂ,
      (∀ z, H z 0 = 1) ∧
      (∀ z, AnalyticOnNhd ℂ (H z) (ball (0 : ℂ) R)) ∧
      (∀ z β, β ∈ ball (0 : ℂ) R → H z β ^ 2 = deriv (Φ β) z) ∧
      (∀ z, deriv (H z) 0 = (deformationQuotient (F 0)).derivative.eval (z : ℂ) / 2) ∧
      (∀ k : ℕ, Measurable (fun z => iteratedDeriv k (H z) 0 / (k.factorial : ℂ))) ∧
      (∀ r : ℝ, 0 < r → r < R →
        (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi),
            μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
              (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1)) =
        ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
          ∫⁻ z : lemniscate (F 0),
            ENNReal.ofReal (‖iteratedDeriv k (H z) 0 / (k.factorial : ℂ)‖ ^ 2)
            ∂((μH[1] : Measure ℂ).comap Subtype.val)) := by
  have hdom (z : lemniscate (F 0)) : R * ‖(F 0).eval (z : ℂ)‖ < 1 := by
    rw [show ‖(F 0).eval (z : ℂ)‖ = 1 from z.property, mul_one]
    exact hR1
  choose H hH0 hHa hpow hParseval hfirst using
    (fun z : lemniscate (F 0) =>
      source_parameter_parseval n hn F R hR Φ hF hder hΦ0 hΦ hcomp han z (hdom z))
  let J : lemniscate (F 0) → ℂ → ℂ := fun z β => deriv (Φ β) z
  have hJa (z : lemniscate (F 0)) : AnalyticOnNhd ℂ (J z) (ball (0 : ℂ) R) :=
    source_jacobian_analyticOnNhd n hn F R Φ hF hder hΦ hcomp han z (hdom z)
  have hJm (β : ℂ) (_hβ : β ∈ ball (0 : ℂ) R) : Measurable (fun z => J z β) :=
    (measurable_deriv (Φ β)).comp measurable_subtype_coe
  have hmcoeff (k : ℕ) : Measurable (fun z => iteratedDeriv k (H z) 0 / (k.factorial : ℂ)) :=
    (measurable_normalized_sqrt_deriv J H R hR hJa hJm hHa hH0 hpow k).div_const _
  refine ⟨H, hH0, hHa, hpow, hfirst, hmcoeff, ?_⟩
  have hn0 : 0 < (F 0).natDegree := by rw [(hF 0 (mem_ball_self hR)).2]; omega
  have hs : MeasurableSet (lemniscate (F 0)) := (isCompact_lemniscate (F 0) hn0).measurableSet
  let μ : Measure (lemniscate (F 0)) := (μH[1] : Measure ℂ).comap Subtype.val
  have hμfinite : μ univ < ∞ := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (lemniscate (F 0)))) from
      comap_subtype_coe_apply hs _ univ]
    simpa only [image_univ, Subtype.range_coe, length] using length_lt_top (F 0) hn0
  let : IsFiniteMeasure μ := ⟨hμfinite⟩
  intro r hr hrR
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hl (θ : ℝ) :
      μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
        (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1)) =
      ∫⁻ z : lemniscate (F 0), ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ := by
    rw [source_flow_length_formula n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp han hinj
      _ (hcircle θ)]
    dsimp only [J, μ]
    simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using!
      (lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
        (fun z : ℂ => ENNReal.ofReal ‖deriv (Φ (circleMap 0 r θ)) z‖)).symm
  have HP := integrated_normalized_sqrt_parseval μ J H R r hr hrR hJa hJm hHa hH0 hpow
  rw [← HP]
  congr 1
  apply lintegral_congr
  exact hl
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set MeasureTheory Complex
open scoped Topology ENNReal
namespace EHP
theorem source_polynomial_coefficient_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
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
    (r : ℝ) (hr : 0 < r) (hrR : r < R) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi),
        μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
          (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1)) =
    ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
      ∫⁻ z in lemniscate (F 0), ENNReal.ofReal
        (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  obtain ⟨H, hH0, hHa, hpow, _hfirst, _hcoeff, hP⟩ :=
    source_averaged_length_parseval n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp han hinj
  rw [hP r hr hrR]
  apply tsum_congr
  intro k
  congr 1
  have hs : MeasurableSet (lemniscate (F 0)) := (isClosed_lemniscate (F 0)).measurableSet
  calc
    _ = ∫⁻ z : lemniscate (F 0), ENNReal.ofReal
        (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval (z : ℂ)‖ ^ 2)
        ∂((μH[1] : Measure ℂ).comap Subtype.val) := by
      apply lintegral_congr
      intro z
      have hz : R * ‖(F 0).eval (z : ℂ)‖ < 1 := by
        rw [show ‖(F 0).eval (z : ℂ)‖ = 1 from z.property, mul_one]
        exact hR1
      rw [source_square_root_coefficient n hn F R hR Φ hF hder hΦ0 hΦ hcomp han
        z hz (H z) (hH0 z) (hHa z) (hpow z) k]
    _ = _ := by
      simpa only using! (lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
        (fun z : ℂ => ENNReal.ofReal
          (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)))
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set MeasureTheory Complex
open scoped Topology ENNReal
namespace EHP
theorem circleMap_radius_mul (r θ : ℝ) :
    circleMap (0 : ℂ) r θ = (r : ℂ) * circleMap 0 1 θ := by
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
theorem normalized_coefficient_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal ((1 - r ^ 2) ^ (-(n : ℝ)⁻¹)) *
      (∫⁻ ξ, length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ))) ∂unitCircleProbability) =
    ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
      ∫⁻ z in lemniscate (F 0), ENNReal.ofReal
        (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  obtain ⟨R, hrR, hR1⟩ := exists_between hr1
  have hR : 0 < R := hr.trans hrR
  obtain ⟨Φ, hΦ0, hΦ, hcomp, han, hinj⟩ :=
    exists_univalent_source_flow_on_ball n hn F hF hder (fun ζ hζ => (hcv ζ hζ).le) R hR hR1
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩
  have hnorm (θ : ℝ) : ‖circleMap (0 : ℂ) r θ‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have hP := source_polynomial_coefficient_parseval n hn F R hR hR1 Φ hF'
    (fun j β hβ => hder j β (hsub hβ)) hΦ0 hΦ hcomp han hinj r hr hrR
  rw [lintegral_unitCircleProbability_angle_ae _
    (aemeasurable_normalized_mobius_length n hn F hF hder hcv r hr.le hr1)]
  simp_rw [← circleMap_radius_mul]
  rw [normalized_angular_average n (by omega) F r hr.le hr1
    (fun θ => (hF _ (by simpa only [mem_ball, dist_zero_right, hnorm] using hr1)).2.1), hP]
  have ht : 0 < 1 - r ^ 2 := by nlinarith
  have ha : 0 < (1 - r ^ 2) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos ht _
  rw [Real.rpow_neg ht.le, ENNReal.ofReal_inv_of_pos ha, ← mul_assoc,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr ha)) ENNReal.ofReal_ne_top, one_mul]
theorem normalized_average_lt_top (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫⁻ ξ, length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
      (circleNormalizationScale n ((r : ℂ) * ξ))) ∂unitCircleProbability) < ⊤ := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_real_length_bound n (by omega)
  apply lt_of_le_of_lt (show _ ≤ ∫⁻ _ : ℂ, ENNReal.ofReal C ∂unitCircleProbability from ?_) ?_
  · apply lintegral_mono_ae
    have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
    filter_upwards [ae_unitCircle_pole_free (F 0) (by rw [(hF 0 h0).2.1]; omega) hcv] with ξ hξ
    have hβ : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr, hξ.1, mul_one] using hr1
    obtain ⟨hq, hd, _, _⟩ := normalized_mobius_flow_spec n hn F hF hder hcv _ hβ
    have hf := length_lt_top _ (by rw [hd]; omega)
    exact (ENNReal.toReal_le_toReal hf.ne ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal hC]; exact hbound _ hq hd)
  · simpa only [lintegral_const, measure_univ, mul_one] using ENNReal.ofReal_lt_top
end EHP
end
end
