import Conjectures.Erdos.P114.M0104
import Conjectures.Erdos.P114.M0099
noncomputable section
open Polynomial
namespace EHP
def affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)
theorem affineNormalizedPolynomial_natDegree (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    (affineNormalizedPolynomial p a b).natDegree = p.natDegree := by
  simp [affineNormalizedPolynomial, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
    natDegree_comp, natDegree_C_mul_X a ha]
theorem affineNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (a b : ℂ) (ha : a ≠ 0) : (affineNormalizedPolynomial p a b).Monic := by
  have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
    rw [add_comm, leadingCoeff_add_of_degree_lt
      (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
    one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]
theorem affineNormalizedPolynomial_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).eval z =
      (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, eval_comp]
theorem affineNormalizedPolynomial_derivative_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).derivative.eval z =
      (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, derivative_comp, eval_comp]
  ring
theorem affineNormalizedPolynomial_critical (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
    IsCriticalPoint (affineNormalizedPolynomial p a b) z ↔
      IsCriticalPoint p (a * z + b) := by
  simp only [IsCriticalPoint, affineNormalizedPolynomial_derivative_eval, mul_eq_zero,
    inv_eq_zero, pow_ne_zero _ ha, ha, false_or]
theorem quartic_normalization_at_two_criticals (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 4) (ζ₁ ζ₂ : ℂ) (hneq : ζ₁ ≠ ζ₂)
    (h₁ : IsCriticalPoint p ζ₁) (h₂ : IsCriticalPoint p ζ₂) :
    let a := (ζ₂ - ζ₁) / 2
    let b := (ζ₁ + ζ₂) / 2
    let q := affineNormalizedPolynomial p a b
    a ≠ 0 ∧ q.Monic ∧ q.natDegree = 4 ∧
      ∃ ζ : ℂ, q = quarticG ζ + C (q.coeff 0) := by
  dsimp only
  let a := (ζ₂ - ζ₁) / 2
  let b := (ζ₁ + ζ₂) / 2
  let q := affineNormalizedPolynomial p a b
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hneq.symm) (by norm_num)
  have hq : q.Monic := affineNormalizedPolynomial_monic p hp a b ha
  have hdeg : q.natDegree = 4 := (affineNormalizedPolynomial_natDegree p a b ha).trans hn
  have hm : IsCriticalPoint q (-1) := by
    rw [affineNormalizedPolynomial_critical p a b (-1) ha]
    have heq : a * (-1) + b = ζ₁ := by dsimp [a, b]; ring
    simpa only [heq] using h₁
  have hplus : IsCriticalPoint q 1 := by
    rw [affineNormalizedPolynomial_critical p a b 1 ha]
    have heq : a * 1 + b = ζ₂ := by dsimp [a, b]; ring
    simpa only [heq] using h₂
  exact ⟨ha, hq, hdeg, -3 * q.coeff 3 / 4,
    monic_quartic_two_marked_criticals q hq hdeg hm hplus⟩
end EHP
