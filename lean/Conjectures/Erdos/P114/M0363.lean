import Conjectures.Erdos.P114.M0004
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Erdos.P114.M0350
section
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators
namespace EHP
theorem measurable_analytic_taylor_coeff {X : Type*} [MeasurableSpace X]
    (J : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
    Measurable (fun x => iteratedDeriv k (J x) 0 / (k.factorial : ℂ)) := by
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hnz (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
    have H : ‖circleMap 0 r θ‖ = r := by
      simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using
        (circleMap_mem_sphere' (0 : ℂ) r θ)
    intro he
    rw [he, norm_zero] at H
    linarith
  let g : ℝ → X → ℂ := fun θ x => J x (circleMap 0 r θ) / circleMap 0 r θ ^ k
  have hg : Measurable (Function.uncurry g) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      exact ((ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle).div
        ((continuous_circleMap 0 r).pow k) (fun θ => pow_ne_zero k (hnz θ))
    · intro θ
      exact (hm _ (hcircle θ)).div_const _
  have havg : Measurable (fun x => Real.circleAverage (fun β => J x β / β ^ k) 0 r) := by
    simp only [Real.circleAverage, intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
    have hswap : StronglyMeasurable (Function.uncurry (fun x θ => g θ x)) := by
      exact (hg.comp measurable_swap).stronglyMeasurable
    exact hswap.integral_prod_right.measurable.const_smul _
  have he (x : X) := circle_cauchy_coefficient (J x) r hr
    ((ha x).mono (closedBall_subset_ball hrR)) k
  convert havg using 1
  funext x
  exact (he x).symm
theorem measurable_analytic_iterated_deriv {X : Type*} [MeasurableSpace X]
    (J : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
    Measurable (fun x => iteratedDeriv k (J x) 0) := by
  have H := (measurable_analytic_taylor_coeff J R hR ha hm k).mul_const (k.factorial : ℂ)
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simpa only [div_mul_cancel₀ _ hfac] using H
theorem measurable_normalized_sqrt_deriv {X : Type*} [MeasurableSpace X]
    (J H : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β) (m : ℕ) :
    Measurable (fun x => iteratedDeriv m (H x) 0) := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simpa only [iteratedDeriv_zero, hH0] using (measurable_const : Measurable (fun _ : X => (1 : ℂ)))
    | succ k =>
      have he (x : X) :
          iteratedDeriv (k + 1) (H x) 0 =
          (iteratedDeriv (k + 1) (J x) 0 -
            ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2 := by
        have heq : (H x * H x) =ᶠ[𝓝 (0 : ℂ)] J x := by
          filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
          simpa only [Pi.mul_apply, ← pow_two] using hpow x β hβ
        have hmul := iteratedDeriv_mul (n := k + 1)
          ((hH x 0 h0).contDiffAt) ((hH x 0 h0).contDiffAt)
        rw [heq.iteratedDeriv_eq (k + 1), Finset.sum_range_succ, Finset.sum_range_succ'] at hmul
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, iteratedDeriv_zero,
          hH0, mul_one, one_mul, Nat.choose_zero_right, Nat.sub_zero] at hmul
        apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
        linear_combination -hmul
      have hm' : Measurable (fun x =>
          (iteratedDeriv (k + 1) (J x) 0 -
            ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2) := by
        apply Measurable.div_const
        apply (measurable_analytic_iterated_deriv J R hR ha hm (k + 1)).sub
        apply Finset.measurable_sum
        intro i hi
        have hi' : i < k := Finset.mem_range.mp hi
        exact ((ih (i + 1) (by omega)).const_mul _).mul (ih (k + 1 - (i + 1)) (by omega))
      convert hm' using 1
      funext x
      exact he x
end EHP
end
end
section
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem ofReal_circleAverage_norm (f : ℂ → ℂ) (r : ℝ)
    (hc : Continuous (fun θ => f (circleMap 0 r θ))) :
    ENNReal.ofReal (Real.circleAverage (fun β => ‖f β‖) 0 r) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖f (circleMap 0 r θ)‖ := by
  rw [Real.circleAverage, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal (hc.norm.intervalIntegrable 0 (2 * Real.pi)).1]
  exact Filter.Eventually.of_forall (fun θ => norm_nonneg _)
theorem integrated_normalized_sqrt_parseval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J H : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ =
    ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
      ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
  have hR : 0 < R := hr.trans hrR
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hcont (x : X) : Continuous (fun θ => J x (circleMap 0 r θ)) :=
    (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle
  have hjoint : Measurable (Function.uncurry (fun θ x => J x (circleMap 0 r θ))) :=
    measurable_uncurry_of_continuous_of_measurable hcont (fun θ => hm _ (hcircle θ))
  have hmcoeff (k : ℕ) : Measurable
      (fun x => ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2)) :=
    (((measurable_normalized_sqrt_deriv J H R hR ha hm hH hH0 hpow k).div_const _).norm.pow_const 2).ennreal_ofReal
  have hsum (x : X) :
      ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) =
        ∑' k : ℕ, ENNReal.ofReal
          (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k)) := by
    have hs := square_root_circle_parseval (J x) (H x) R r hr hrR (hH x) (hpow x)
    rw [← hs.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable
  rw [lintegral_lintegral_swap hjoint.norm.ennreal_ofReal.aemeasurable]
  rw [← lintegral_const_mul' _ _ (by
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)))]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) ∂μ := by
      apply lintegral_congr
      intro x
      exact (ofReal_circleAverage_norm (J x) r (hcont x)).symm
    _ = ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      apply lintegral_congr
      intro x
      rw [hsum x]
      apply tsum_congr
      intro k
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    _ = ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      rw [lintegral_tsum (fun k => ((hmcoeff k).const_mul _).aemeasurable)]
      apply tsum_congr
      intro k
      exact lintegral_const_mul _ (hmcoeff k)
end EHP
end
end
