import Conjectures.Erdos.P114.M0299
import Conjectures.Erdos.P114.M0401
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]
theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]
theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring
theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * Complex.I))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]
def sliceCubic (p : ℂ[X]) (u : ℂ) (h : ℝ) : Cubic ℝ :=
  let S := derivative^[p.natDegree - 3] (realSlice p u h)
  ⟨S.coeff 3, S.coeff 2, S.coeff 1, S.coeff 0⟩
theorem sliceCubic_toPoly (p : ℂ[X]) (u : ℂ) (h : ℝ) (hn : 3 ≤ p.natDegree) :
    (sliceCubic p u h).toPoly = derivative^[p.natDegree - 3] (realSlice p u h) := by
  have hdeg : (derivative^[p.natDegree - 3] (realSlice p u h)).natDegree ≤ 3 := by
    have hi := natDegree_iterate_derivative (realSlice p u h) (p.natDegree - 3)
    have hs := realSlice_natDegree_le p u h
    omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [sliceCubic]
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
theorem sliceCubic_discr_neg_intersection_bound (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hd : (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr < 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  have hh := intersection_count_le_of_cubic_derivative p θ h (p.natDegree - 3)
    (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h) hs
    (sliceCubic_toPoly p _ h hn).symm hd
  have heq : p.natDegree - 3 + 1 = p.natDegree - 2 := by omega
  simpa only [heq] using hh
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit
end EHP
