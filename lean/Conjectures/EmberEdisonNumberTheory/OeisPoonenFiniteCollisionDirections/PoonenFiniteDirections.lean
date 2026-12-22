import Conjectures.EmberEdisonNumberTheory.OeisPoonenFiniteCollisionDirections.PoonenFiniteCollisions

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/bombieri_lang_consequences.md
-/

namespace PolynomialMapsFromAlpoge

open MvPolynomial

theorem exists_injective_polynomial_of_finite_collision_directions
    (G : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ)
    (hS : ∀ x y : Fin 2 → ℚ, x ≠ y → G.eval x = G.eval y →
      (x 1 ≠ 0 ∧ x 0 / x 1 ∈ S) ∨ (y 1 ≠ 0 ∧ y 0 / y 1 ∈ S)) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ => f.eval x := by
  obtain ⟨b, hb⟩ := exists_cube_translate_avoiding S
  let lift (x : Fin 2 → ℚ) : Fin 2 → ℚ := ![x 0 ^ 3 + b * x 1 ^ 3, x 1 ^ 3]
  let g : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![X 0 ^ 3 + C b * X 1 ^ 3, X 1 ^ 3]
  have cube_injective : Function.Injective fun x : ℚ => x ^ 3 :=
    (show Odd (3 : ℕ) by decide).pow_injective
  have lift_injective : Function.Injective lift := by
    intro x y hxy
    have h1 : x 1 = y 1 := cube_injective (by simpa [lift] using congrFun hxy 1)
    have h0' : x 0 ^ 3 + b * x 1 ^ 3 = y 0 ^ 3 + b * y 1 ^ 3 := by
      simpa [lift] using congrFun hxy 0
    have h0 : x 0 = y 0 := by
      apply cube_injective
      rw [h1] at h0'
      exact add_right_cancel h0'
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have eval_pullback (x : Fin 2 → ℚ) : (bind₁ g G).eval x = G.eval (lift x) := by
    have hcoords : (fun i => aeval x (g i)) = lift x := by
      funext i
      fin_cases i <;> simp [g, lift, Algebra.algebraMap_self_apply]
    rw [← aeval_eq_eval, aeval_bind₁, hcoords, aeval_eq_eval]
  have avoids (x : Fin 2 → ℚ) (hx : lift x 1 ≠ 0) :
      lift x 0 / lift x 1 ∉ S := by
    have hx1 : x 1 ≠ 0 := by
      intro h
      exact hx (by simp [lift, h])
    have hslope : lift x 0 / lift x 1 = (x 0 / x 1) ^ 3 + b := by
      change (x 0 ^ 3 + b * x 1 ^ 3) / x 1 ^ 3 = (x 0 / x 1) ^ 3 + b
      field_simp [hx1]
    rw [hslope]
    exact hb (x 0 / x 1)
  refine ⟨bind₁ g G, fun x y hxy => lift_injective ?_⟩
  by_contra hne
  change (bind₁ g G).eval x = (bind₁ g G).eval y at hxy
  simp only [eval_pullback] at hxy
  rcases hS (lift x) (lift y) hne hxy with ⟨hx, hxS⟩ | ⟨hy, hyS⟩
  · exact avoids x hx hxS
  · exact avoids y hy hyS

end PolynomialMapsFromAlpoge
