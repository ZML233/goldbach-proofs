import Conjectures.Kourovka.LaurentElementaryGeneration.Common

noncomputable section

namespace LaurentSteps

open Polynomial
open scoped nonZeroDivisors

/-- A rational polynomial Bézout identity clears to a nonzero integer. -/
theorem constWitness {A B : Poly}
    (h : IsCoprime (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))) :
    ∃ (c : ℤ) (U V : Poly), c ≠ 0 ∧ A * U + B * V = Polynomial.C c := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨c, hc, hu⟩ := IsLocalization.integerNormalization_spec ℤ⁰ u
  obtain ⟨d, hd, hv⟩ := IsLocalization.integerNormalization_spec ℤ⁰ v
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu hv
  refine ⟨c * d, C d * IsLocalization.integerNormalization ℤ⁰ u,
    C c * IsLocalization.integerNormalization ℤ⁰ v,
    mul_ne_zero (nonZeroDivisors.ne_zero hc) (nonZeroDivisors.ne_zero hd), ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective _ _)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, hu, hv, map_C, map_C, map_C, map_mul, map_mul]
  change u * A.map (algebraMap ℤ ℚ) + v * B.map (algebraMap ℤ ℚ) = 1 at huv
  calc
    _ = C (algebraMap ℤ ℚ c) * C (algebraMap ℤ ℚ d) *
        (u * A.map (algebraMap ℤ ℚ) + v * B.map (algebraMap ℤ ℚ)) := by ring
    _ = _ := by rw [huv, mul_one]

/-- Coprimality of the two coefficients makes a linear factor primitive. -/
theorem linearPull {a b : ℤ} (h : IsCoprime a b) {A : Poly}
    (e : (lin a b).map (Int.castRingHom ℚ) ∣ A.map (Int.castRingHom ℚ)) :
    lin a b ∣ A := by
  have hp : (lin a b).IsPrimitive := by
    apply Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro d hd
    have hc := (Polynomial.C_dvd_iff_dvd_coeff d _).mp hd
    apply h.isUnit_of_dvd'
    · have h₁ := hc 1
      rw [lin, coeff_add, coeff_C_mul_X, coeff_C, ite_eq_left rfl,
        ite_eq_right one_ne_zero, add_zero] at h₁
      exact h₁
    · have h₀ := hc 0
      rw [lin, coeff_add, coeff_C_mul_X, coeff_C_zero, ite_eq_right zero_ne_one, zero_add] at h₀
      exact h₀
  exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp).mpr e

end LaurentSteps
