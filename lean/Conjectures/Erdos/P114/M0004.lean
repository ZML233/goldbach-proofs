import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.MeanValue
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
namespace EHP
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k
theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, Real.circleAverage, sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp
theorem circleFourierCoeff_zero (f : ℂ → ℂ) (r : ℝ) :
    circleFourierCoeff f r 0 = Real.circleAverage f 0 r := by
  rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, one_div]
theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
  induction k with
  | zero => simp
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, fourier_two_pi_one, pow_succ]
theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add]
    rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp
theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]
theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) =
        Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring
end EHP
