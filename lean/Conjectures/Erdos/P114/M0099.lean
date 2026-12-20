import Conjectures.Erdos.P114.M0072
import Conjectures.Erdos.P114.M0021
noncomputable section
open Polynomial
namespace EHP
def quarticG (ζ : ℂ) : ℂ[X] :=
  X ^ 4 - C ((4 / 3 : ℂ) * ζ) * X ^ 3 - C 2 * X ^ 2 + C (4 * ζ) * X
theorem quarticG_derivative (ζ : ℂ) :
    (quarticG ζ).derivative = C 4 * (X ^ 2 - 1) * (X - C ζ) := by
  simp only [quarticG, derivative_add, derivative_sub, derivative_C_mul,
    derivative_X_pow, derivative_X, mul_one]
  apply Polynomial.funext
  intro z
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one]
  norm_num
  ring
theorem quarticG_critical_points (ζ z : ℂ) :
    IsCriticalPoint (quarticG ζ) z ↔ z = -1 ∨ z = 1 ∨ z = ζ := by
  rw [IsCriticalPoint, quarticG_derivative]
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one, mul_eq_zero,
    sub_eq_zero, OfNat.ofNat_ne_zero, false_or]
  have he : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
    simpa only [one_pow] using (sq_eq_sq_iff_eq_or_eq_neg (a := z) (b := (1 : ℂ)))
  rw [he]
  tauto
theorem quarticG_value_difference (ζ : ℂ) :
    (quarticG ζ).eval 1 - (quarticG ζ).eval (-1) = 16 * ζ / 3 := by
  simp only [quarticG, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring
theorem quarticG_value_ratio (ζ : ℂ) (hζ : ζ ≠ 0) :
    ((quarticG ζ).eval ζ - (quarticG ζ).eval (-1)) /
      ((quarticG ζ).eval 1 - (quarticG ζ).eval (-1)) =
        (3 - ζ) * (1 + ζ) ^ 3 / (16 * ζ) := by
  rw [quarticG_value_difference]
  simp only [quarticG, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  field_simp
  ring
theorem quartic_ratio_equation (ζ ν : ℂ) (hζ : ζ ≠ 0) :
    (3 - ζ) * (1 + ζ) ^ 3 / (16 * ζ) = ν ↔
      ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * ν - 1) * ζ - 3 = 0 := by
  rw [div_eq_iff (mul_ne_zero (by norm_num) hζ)]
  constructor <;> intro h <;> linear_combination -h
theorem monic_quartic_expansion (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 4) :
    p = X ^ 4 + C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 1) * X + C (p.coeff 0) := by
  have h4 : p.coeff 4 = 1 := by simpa only [hn] using hp.coeff_natDegree
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (show p.natDegree < 5 by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, h4, C_1, one_mul]
  ring
theorem monic_quartic_two_marked_criticals (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 4)
    (hm : IsCriticalPoint p (-1)) (hplus : IsCriticalPoint p 1) :
    p = quarticG (-3 * p.coeff 3 / 4) + C (p.coeff 0) := by
  have hexp := monic_quartic_expansion p hp hn
  have hder : p.derivative = C 4 * X ^ 3 + C (3 * p.coeff 3) * X ^ 2 +
      C (2 * p.coeff 2) * X + C (p.coeff 1) := by
    conv_lhs => rw [hexp]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X_pow,
      derivative_X, mul_one, add_zero, C_mul]
    norm_num
    ring
  change p.derivative.eval (-1) = 0 at hm
  change p.derivative.eval 1 = 0 at hplus
  rw [hder] at hm hplus
  norm_num at hm hplus
  have h2 : p.coeff 2 = -2 := by linear_combination (hplus - hm) / 4
  have h1 : p.coeff 1 = -3 * p.coeff 3 := by linear_combination (hplus + hm) / 2
  conv_lhs => rw [hexp]
  rw [h2, h1]
  apply Polynomial.funext
  intro z
  simp only [quarticG, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring
theorem quarticG_ratio_chart_cover (ζ : ℂ) (hζ : ζ ≠ 0) (ν : ℝ)
    (hν : ν ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hratio : ((quarticG ζ).eval ζ - (quarticG ζ).eval (-1)) /
      ((quarticG ζ).eval 1 - (quarticG ζ).eval (-1)) = (ν : ℂ)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, quarticNu t = ν ∧
      (ζ = (t : ℂ) + quarticU t ∨ ζ = (t : ℂ) - quarticU t ∨
      ζ = -(t : ℂ) + Complex.I * (quarticV t : ℂ) ∨
      ζ = -(t : ℂ) - Complex.I * (quarticV t : ℂ)) := by
  rw [quarticG_value_ratio ζ hζ] at hratio
  exact quartic_parameter_equation_cover ν hν ζ ((quartic_ratio_equation ζ ν hζ).mp hratio)
end EHP
