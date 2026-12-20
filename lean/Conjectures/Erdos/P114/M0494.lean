import Conjectures.Erdos.P114.M0232
import Conjectures.Erdos.P114.M0475
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
def rootTriangleDefect {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℝ :=
  (∑ j, ‖1 / (z - ξ j)‖) - ‖∑ j, 1 / (z - ξ j)‖
theorem rootTriangleDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    0 ≤ rootTriangleDefect ξ z := by
  exact sub_nonneg.mpr (norm_sum_le _ _)
theorem measurable_rootTriangleDefect {m : ℕ} (ξ : Fin m → ℂ) :
    Measurable (rootTriangleDefect ξ) := by
  unfold rootTriangleDefect
  fun_prop
theorem integral_absolute_rotated_projection (v : ℂ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      |(Complex.exp ((θ : ℂ) * Complex.I) * v).im|) = 2 * ‖v‖ := by
  have he (θ : ℝ) :
      |(Complex.exp ((θ : ℂ) * Complex.I) * v).im| =
        |(Complex.exp (-(θ : ℂ) * Complex.I) * conj v).im| := by
    have hc : conj (Complex.exp ((θ : ℂ) * Complex.I) * v) =
        Complex.exp (-(θ : ℂ) * Complex.I) * conj v := by
      rw [map_mul, ← Complex.exp_conj]
      simp
    rw [← hc]
    simp only [Complex.conj_im, abs_neg]
  simp_rw [he]
  simpa using integral_absolute_normal_projection (conj v)
theorem integral_projected_triangle_defect {m : ℕ} (v : Fin m → ℂ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      ((∑ j, |(Complex.exp ((θ : ℂ) * Complex.I) * v j).im|) -
        |(Complex.exp ((θ : ℂ) * Complex.I) * ∑ j, v j).im|)) =
      2 * ((∑ j, ‖v j‖) - ‖∑ j, v j‖) := by
  have hi (w : ℂ) : IntervalIntegrable
      (fun θ : ℝ => |(Complex.exp ((θ : ℂ) * Complex.I) * w).im|)
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_sub (by
      apply Continuous.intervalIntegrable
      fun_prop)
    (hi (∑ j, v j)), intervalIntegral.integral_finsetSum (fun j _ => hi (v j))]
  simp_rw [integral_absolute_rotated_projection]
  rw [← Finset.mul_sum]
  ring
theorem lintegral_directionalRootDefect_angles {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi,
      ENNReal.ofReal (directionalRootDefect ξ
        (Complex.exp ((θ : ℂ) * Complex.I)) z)) =
      ENNReal.ofReal (2 * rootTriangleDefect ξ z) := by
  have he (θ : ℝ) :
      directionalRootDefect ξ (Complex.exp ((θ : ℂ) * Complex.I)) z =
        (∑ j, |(Complex.exp ((θ : ℂ) * Complex.I) * (1 / (z - ξ j))).im|) -
          |(Complex.exp ((θ : ℂ) * Complex.I) * ∑ j, 1 / (z - ξ j)).im| := by
    simp only [directionalRootDefect, mul_one_div, Finset.mul_sum]
  have hc : Continuous (fun θ : ℝ =>
      directionalRootDefect ξ (Complex.exp ((θ : ℂ) * Complex.I)) z) := by
    have proj (w : ℂ) : Continuous (fun θ : ℝ =>
        |(Complex.exp ((θ : ℂ) * Complex.I) * w).im|) := by fun_prop
    simp_rw [he]
    exact (continuous_finsetSum Finset.univ (fun j _ => proj (1 / (z - ξ j)))).sub
      (proj (∑ j, 1 / (z - ξ j)))
  have hi := hc.continuousOn.integrableOn_Icc
    (a := (0 : ℝ)) (b := Real.pi) (μ := volume)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun θ => directionalRootDefect_nonneg ξ _ z)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp_rw [he]
  rw [integral_projected_triangle_defect]
  rfl
end EHP
