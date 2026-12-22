import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748CubicRescaling

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

variable {F : Type*} [Field F]

private theorem cubic_root_relation {ω : F} (hω : IsPrimitiveRoot ω 3) :
    1 + ω + ω ^ 2 = 0 := by
  have h := hω.geom_sum_eq_zero (by decide : 1 < 3)
  simpa [Finset.sum_range_succ, pow_succ, pow_two, add_assoc] using h

theorem cubic_linear_factors {ω : F} (hω : IsPrimitiveRoot ω 3) (x y : F) :
    (x + y) * (x + ω * y) * (x + ω ^ 2 * y) = x ^ 3 + y ^ 3 := by
  have hsum := cubic_root_relation hω
  linear_combination (x ^ 2 * y + x * y ^ 2) * hsum + (x * y ^ 2 + y ^ 3) * hω.pow_eq_one

theorem affine_cubic_gives_diagonal_point {ω m x y : F}
    (hω : IsPrimitiveRoot ω 3) (hm : m ≠ 0) (hxy : x ^ 3 + y ^ 3 = m) :
    let a := ω * (x + ω * y) / (x + y)
    a ≠ 0 ∧ ∀ {L : Type*} [Field L] (f : F →+* L),
      lambdaCubicHasPoint (f a) (f m / f a) := by
  let A := x + y
  let B := x + ω * y
  let C := x + ω ^ 2 * y
  have hm' : A * B * C = m := (cubic_linear_factors hω x y).trans hxy
  have hABC : A * B * C ≠ 0 := fun h => hm (hm'.symm.trans h)
  have hAB : A * B ≠ 0 := (mul_ne_zero_iff.mp hABC).1
  have hA : A ≠ 0 := (mul_ne_zero_iff.mp hAB).1
  have hB : B ≠ 0 := (mul_ne_zero_iff.mp hAB).2
  have hω₀ : ω ≠ 0 := by
    intro h
    simpa [h] using hω.pow_eq_one
  have hsum : A + ω * B + ω ^ 2 * C = 0 := by
    change x + y + ω * (x + ω * y) + ω ^ 2 * (x + ω ^ 2 * y) = 0
    linear_combination (x + y) * cubic_root_relation hω + ω * y * hω.pow_eq_one
  let a := ω * B / A
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero hω₀ hB) hA
  change a ≠ 0 ∧ _
  refine ⟨ha, ?_⟩
  intro L _ f
  refine ⟨1, 1, f (A⁻¹), Or.inl one_ne_zero, ?_⟩
  have hprod : a * (ω ^ 2 * C / A) = m / A ^ 3 := by
    calc
      a * (ω ^ 2 * C / A) = (ω ^ 3 * (B * C)) / (A * A) := by
        dsimp only [a]
        rw [div_mul_div_comm]
        ring
      _ = m / A ^ 3 := by
        rw [hω.pow_eq_one, one_mul, ← hm']
        field_simp [hA] <;> ring
  have hcoeff : (m / a) * A⁻¹ ^ 3 = ω ^ 2 * C / A := by
    apply mul_left_cancel₀ ha
    calc
      a * (m / a * A⁻¹ ^ 3) = m / A ^ 3 := by
        rw [← mul_assoc, mul_div_cancel₀ m ha, inv_pow, div_eq_mul_inv]
      _ = _ := hprod.symm
  have hbase : 1 ^ 3 + a * 1 ^ 3 + (m / a) * A⁻¹ ^ 3 = 0 := by
    rw [hcoeff, one_pow, mul_one]
    change 1 + ω * B / A + ω ^ 2 * C / A = 0
    calc
      _ = (A + ω * B + ω ^ 2 * C) / A := by rw [add_div, add_div, div_self hA]
      _ = 0 := by rw [hsum, zero_div]
  change 1 ^ 3 + f a * 1 ^ 3 + (f m / f a) * f (A⁻¹) ^ 3 = 0
  simpa only [map_add, map_mul, map_pow, map_one, map_div₀, map_zero] using congrArg f hbase

end OEIS.A060748
