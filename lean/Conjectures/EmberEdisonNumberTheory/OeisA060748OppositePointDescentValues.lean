import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748OppositePointDescentValues.OeisA060748PointDescentValues

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748OppositePointDescentValues : (∀ (F : Type) [Field F] [CharZero F] (m x y : ℚ) (ω : F),
      m ≠ 0 → IsPrimitiveRoot ω 3 → y ^ 2 = x ^ 3 - 432 * m ^ 2 →
      let j : F := 12 * (m : F) * (ω - ω ^ 2)
      (y : F) + j ≠ 0 ∧ -(y : F) + j ≠ 0 ∧
        ((y : F) + j) * (-(y : F) + j) = (-(x : F)) ^ 3) := by
  intro F _ _ m x y ω hm hω hcurve
  have h : (OEIS.A060748.cubeSumWeierstrass m).toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simpa [OEIS.A060748.cubeSumWeierstrass, sub_eq_add_neg, neg_mul] using hcurve
  exact OEIS.A060748.rational_point_opposite_descent_values hm hω h
