import Conjectures.Erdos.P114.M0055
import Conjectures.Erdos.P114.M0363
noncomputable section
open Complex Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace EHP
theorem integrated_normalized_sqrt_growth {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J H : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β)
    (β : ℂ) (hβ : ‖β‖ < r) :
    (∫⁻ x, ENNReal.ofReal ‖J x β‖ ∂μ) ≤ μ univ +
      ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r)) *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ) := by
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply closedBall_subset_ball hrR
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hcont (x : X) : Continuous (fun θ => J x (circleMap 0 r θ)) :=
    (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle
  have hjoint : Measurable (Function.uncurry (fun θ x => J x (circleMap 0 r θ))) :=
    measurable_uncurry_of_continuous_of_measurable hcont (fun θ => hm _ (hcircle θ))
  let e := seriesPerturbationFactor (‖β‖ / r)
  have he : 0 ≤ e := seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hr.le)
  have hβR : β ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right] using hβ.trans hrR
  have hnorm (x : X) (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      ‖H x t‖ ^ 2 = ‖J x t‖ := by
    simpa only [norm_pow] using congrArg norm (hpow x t ht)
  have hpoint (x : X) : ENNReal.ofReal ‖J x β‖ ≤ 1 + ENNReal.ofReal e *
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖J x (circleMap 0 r θ)‖) := by
    have Hbound := analytic_square_norm_change_le_mean (H x) r hr
      ((hH x).mono (closedBall_subset_ball hrR)) β hβ
    have hmean : Real.circleAverage (fun w => ‖H x w‖ ^ 2) 0 r =
        Real.circleAverage (fun w => ‖J x w‖) 0 r := by
      apply Real.circleAverage_congr_sphere
      intro w hw
      exact hnorm x w (closedBall_subset_ball hrR
        (sphere_subset_closedBall (by simpa only [abs_of_pos hr] using hw)))
    rw [hmean, hnorm x β hβR, hH0 x, norm_one, one_pow] at Hbound
    have hm0 : 0 ≤ Real.circleAverage (fun w => ‖J x w‖) 0 r :=
      Real.circleAverage_nonneg_of_nonneg fun w _ => norm_nonneg _
    rw [← ofReal_circleAverage_norm (J x) r (hcont x),
      ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg he hm0)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [e]
    nlinarith
  calc
    (∫⁻ x, ENNReal.ofReal ‖J x β‖ ∂μ) ≤ ∫⁻ x, 1 + ENNReal.ofReal e *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖J x (circleMap 0 r θ)‖) ∂μ :=
      lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ (by
          exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos))),
        lintegral_lintegral_swap (hjoint.comp measurable_swap).norm.ennreal_ofReal.aemeasurable]
end EHP
