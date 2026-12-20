import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiCurveMorphismFinite.Geometry.CurveMorphismFinite

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Geometry/CurveMorphismFinite.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiCurveMorphismFinite : (∀ {X Y : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] [Nontrivial Y] (f : Quiver.Hom X Y)
    [AlgebraicGeometry.IsProper f] [AlgebraicGeometry.IsDominant f],
    topologicalKrullDim X ≤ 1 → AlgebraicGeometry.IsFinite f) := by
  exact OAI.PiExponent.CurveMorphismFinite.isFinite_of_proper_dominant
