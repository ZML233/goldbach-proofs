import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiPrincipalQuotientDimension.LocalAlgebra.PrincipalQuotientDimension

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/LocalAlgebra/PrincipalQuotientDimension.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiPrincipalQuotientDimension : (∀ (k R : Type) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (a : R), a ≠ 0 → ¬ IsUnit a →
      ringKrullDim (R ⧸ Ideal.span {a}) + 1 = ringKrullDim R) := by
  exact OAI.PiExponent.GeometrySupport.PrincipalQuotientDimension.quotient_succ_eq
