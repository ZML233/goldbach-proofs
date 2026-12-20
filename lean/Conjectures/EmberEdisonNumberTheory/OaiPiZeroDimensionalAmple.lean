import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Approximation.FrameTensorPowers
import Conjectures.EmberEdisonNumberTheory.OaiPiZeroDimensionalAmple.Ampleness.ZeroDimensionalAmple

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/ZeroDimensionalAmple.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiZeroDimensionalAmple : (∀ {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsProper p],
    topologicalKrullDim X ≤ 0 →
    ∀ L : OAI.PiExponentSeshadri.Geometry.LineBundle X, OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple X L) := by
  exact OAI.PiExponent.NumericalAmpleness.isAmple_of_proper_dimension_zero
