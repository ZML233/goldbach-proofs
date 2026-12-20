import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing.Ampleness.NoetherianAmpleProjectiveSections
import Conjectures.EmberEdisonNumberTheory.OaiPiProperAmpleDimension.ProperAmpleFiniteDimension

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/ProperAmpleFiniteDimension.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiProperAmpleDimension : (∀ {X : AlgebraicGeometry.Scheme.{0}}
    (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsProper p]
    (H : OAI.PiExponentSeshadri.Geometry.LineBundle X), OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple X H →
      ∃ d : ℕ, topologicalKrullDim X ≤ (d : WithBot ℕ∞)) := by
  exact OAI.PiExponent.ProperAmpleFiniteDimension.exists_dimension_bound_of_proper_ample
