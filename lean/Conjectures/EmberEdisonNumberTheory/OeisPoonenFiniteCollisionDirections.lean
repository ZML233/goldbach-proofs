import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPoonenFiniteCollisionDirections.PoonenFiniteDirections

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/bombieri_lang_consequences.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPoonenFiniteCollisionDirections : (∀ (G : MvPolynomial (Fin 2) ℚ) (S : Finset ℚ),
      (∀ x y : Fin 2 → ℚ, x ≠ y → G.eval x = G.eval y →
        (x 1 ≠ 0 ∧ x 0 / x 1 ∈ S) ∨ (y 1 ≠ 0 ∧ y 0 / y 1 ∈ S)) →
      ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ => f.eval x) := by
  intro G S hS
  exact PolynomialMapsFromAlpoge.exists_injective_polynomial_of_finite_collision_directions G S hS
