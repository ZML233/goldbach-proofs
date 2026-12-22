import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.B03Sites
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A100Affine

/-
SPDX-License-Identifier: Apache-2.0
The test reads only the part of the integer supported on large primes.
Its marginal and joint sums are computed exactly.
-/

open Finset Filter Topology ShiftAffine
open scoped Classical
noncomputable section
namespace TripleDensity

def test : Observation where
  test d _ := if d = 1 then 1 else 0
  bound _ _ _ := by split <;> simp

theorem test_value {X : ℝ} (hx : 0 ≤ X) (n : ℕ) :
    test.value (Real.sqrt X) n = (x X n : ℂ) := by
  by_cases hn : n = 0
  · simp [Observation.value, positivePart, hn, x]
  have h := Nat.pos_of_ne_zero hn
  simp [Observation.value, positivePart, hn, test, rough_iff hx h, x, h]

theorem test_mean {X : ℝ} (hx : 0 ≤ X) :
    test.mean (X/2) (Real.sqrt X) = (((mass X (X/2) : ℝ) / (X/2) : ℝ) : ℂ) := by
  have h : (∑ n ∈ Ioc 0 ⌊X/2⌋₊, ∑ b, test.test (rough (Real.sqrt X) n) b) =
      (2:ℂ) * (mass X (X/2) : ℂ) := by
    unfold mass
    rw [initial, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hp := (mem_Ioc.mp hn).1
    simp [test, rough_iff hx hp, x, hp]
  rw [Observation.mean, h]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]

theorem joint_eq {X : ℝ} (hx : 0 ≤ X) :
    joint slopes shifts (fun _ => test.value (Real.sqrt X)) (fun _ => 1) (band X)
      = (block X : ℂ) := by
  unfold joint block
  rw [Int.cast_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [one_mul, affine_value, test_value hx, Int.cast_mul, Fin.prod_univ_three]
  rfl

theorem marginal_limit :
    Tendsto (fun X : ℝ => test.mean (X/2) (Real.sqrt X)) atTop (𝓝 (s:ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp half_mass).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
  exact (test_mean hx).symm

end TripleDensity
end
