import Conjectures.Erdos.P114.M0123
import Conjectures.Erdos.P114.M0155
import Mathlib.Analysis.Analytic.Polynomial
noncomputable section
open Polynomial
namespace EHP
def universalMonic (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem universalMonic_monic (n : ℕ) : (universalMonic n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
    (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_natDegree (n : ℕ) : (universalMonic n).natDegree = n := by
  rw [universalMonic, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
      (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalMonic n).map (MvPolynomial.eval a) = monicFromCoefficients n a := by
  ext j
  by_cases hj : j < n
  · simp [universalMonic, monicFromCoefficients, coeff_X_pow, hj.ne,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · simp [universalMonic, monicFromCoefficients,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def universalNormalizedDerivative (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) * (universalMonic n).derivative
theorem universalNormalizedDerivative_monic (n : ℕ) (hn : 0 < n) :
    (universalNormalizedDerivative n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (universalMonic_monic n).leadingCoeff,
    universalMonic_natDegree, one_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem universalNormalizedDerivative_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalNormalizedDerivative n).map (MvPolynomial.eval a) =
      C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative := by
  simp only [universalNormalizedDerivative, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, ← derivative_map, universalMonic_specialize]
theorem polynomial_mod_C_mul (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  apply congrArg (fun x : ℂ[X] => p - x)
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def universalTargetRemainder (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map MvPolynomial.C).comp (universalMonic n) %ₘ universalNormalizedDerivative n
theorem universalTargetRemainder_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetRemainder n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative := by
  rw [universalTargetRemainder, map_modByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [modByMonic_eq_mod _ hmon]
  exact polynomial_mod_C_mul _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem analytic_targetRemainder_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative).coeff j)
      Set.univ := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((universalTargetRemainder n G).coeff j)
  convert h using 1
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetRemainder_specialize n hn G a)
  simpa only [coeff_map] using he.symm
end EHP
