import Conjectures.EmberEdisonNumberTheory.OeisA060748OppositePointDescentValues.OeisA060748RecordPoints
import Conjectures.EmberEdisonNumberTheory.OeisA060748OppositePointDescentValues.OeisA060748ShortCoordinates
import Conjectures.EmberEdisonNumberTheory.OeisA060748OppositePointDescentValues.OeisA060748TangentDescent
import Mathlib.Data.Rat.Cast.Lemmas

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [CharZero F]

def descentOrdinate (m : ℚ) (ω : F) : F :=
  12 * (m : F) * (ω - ω ^ 2)

omit [CharZero F] in
theorem descentOrdinate_sq (m : ℚ) {ω : F} (hω : IsPrimitiveRoot ω 3) :
    descentOrdinate m ω ^ 2 = -432 * (m : F) ^ 2 := by
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ, pow_succ, pow_two, add_assoc] using
      hω.geom_sum_eq_zero (by decide : 1 < 3)
  have hsq : (ω - ω ^ 2) ^ 2 = -3 := by
    linear_combination (ω - 2) * hω.pow_eq_one + hsum
  unfold descentOrdinate
  rw [mul_pow, hsq]
  ring

private theorem cubeSum_affine_equation {m x y : ℚ}
    (h : (cubeSumWeierstrass m).toAffine.Equation x y) :
    y ^ 2 = x ^ 3 - 432 * m ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simpa [cubeSumWeierstrass, sub_eq_add_neg, neg_mul] using h

theorem rational_point_opposite_descent_values {m x y : ℚ} (hm : m ≠ 0)
    {ω : F} (hω : IsPrimitiveRoot ω 3)
    (h : (cubeSumWeierstrass m).toAffine.Equation x y) :
    let j := descentOrdinate m ω
    (y : F) + j ≠ 0 ∧ -(y : F) + j ≠ 0 ∧
      ((y : F) + j) * (-(y : F) + j) = (-(x : F)) ^ 3 := by
  intro j
  have hp := cubeSum_affine_equation h
  have hxF : (x : F) ≠ 0 := by
    exact_mod_cast short_affine_x_ne_zero hm hp
  have hpF : (y : F) ^ 2 = (x : F) ^ 3 - 432 * (m : F) ^ 2 := by
    simpa [Rat.cast_pow] using congrArg (Rat.castHom F) hp
  have hj : j ^ 2 = -432 * (m : F) ^ 2 := descentOrdinate_sq m hω
  have hprod : ((y : F) + j) * (-(y : F) + j) = (-(x : F)) ^ 3 := by
    linear_combination hj - hpF
  have hn : ((y : F) + j) * (-(y : F) + j) ≠ 0 := by
    rw [hprod]
    exact pow_ne_zero 3 (neg_ne_zero.mpr hxF)
  exact ⟨(mul_ne_zero_iff.mp hn).1, (mul_ne_zero_iff.mp hn).2, hprod⟩

end OEIS.A060748
