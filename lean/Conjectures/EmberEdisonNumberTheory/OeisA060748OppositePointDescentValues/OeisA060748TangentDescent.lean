import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

variable {F : Type*} [Field F] [CharZero F]

theorem tangent_value_eq_affine_descent {ω x y m : F} (hω : IsPrimitiveRoot ω 3)
    (hs : x + y ≠ 0) :
    36 * m * (x - y) / (x + y) + 12 * m * (ω - ω ^ 2) =
      (-24 * m * (ω - ω ^ 2)) * (ω * (x + ω * y) / (x + y)) := by
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ, pow_succ, pow_two, add_assoc] using
      hω.geom_sum_eq_zero (by decide : 1 < 3)
  have hsquare : (ω - ω ^ 2) ^ 2 = -3 := by
    linear_combination (ω - 2) * hω.pow_eq_one + hsum
  have hnum : 2 * (ω * (x + ω * y)) = -(x + y) + (ω - ω ^ 2) * (x - y) := by
    linear_combination (x + y) * hsum
  apply mul_right_cancel₀ hs
  rw [add_mul, div_mul_cancel₀ _ hs, mul_assoc (-24 * m * (ω - ω ^ 2)),
    div_mul_cancel₀ _ hs]
  linear_combination 12 * m * (ω - ω ^ 2) * hnum + 12 * m * (x - y) * hsquare

theorem product_tangent_values_eq_cube {a b j x₁ x₂ x₃ : F}
    (h₁ : x₁ + x₂ + x₃ = a ^ 2)
    (h₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -2 * a * b)
    (h₃ : x₁ * x₂ * x₃ = b ^ 2 - j ^ 2) :
    (a * x₁ + b + j) * (a * x₂ + b + j) * (a * x₃ + b + j) = (b + j) ^ 3 := by
  linear_combination a * (b + j) ^ 2 * h₁ + a ^ 2 * (b + j) * h₂ + a ^ 3 * h₃

end OEIS.A060748
