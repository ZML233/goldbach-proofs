import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Ampleness.LineAmpleOperations
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Cohomology.CurveEuler
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleCohomologyFinite.Cohomology.AmpleCohomologyFinite

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Cohomology/AmpleCohomologyFinite.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiAmpleCohomologyFinite : (∀ {X : AlgebraicGeometry.Scheme.{0}} [Nonempty X]
          (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
          [AlgebraicGeometry.IsProper p] (H : OAI.PiExponentSeshadri.Geometry.LineBundle X),
          H.IsAmple → ∀ (M : X.Modules) [M.IsFinitePresentation] (q : ℕ),
          letI := Module.compHom (OAI.PiExponentSeshadri.Geometry.cohomology M q) (OAI.PiExponentSeshadri.Geometry.baseScalars p)
          FiniteDimensional ℂ (OAI.PiExponentSeshadri.Geometry.cohomology M q)) := by
  exact OAI.PiExponent.AmpleCohomologyFinite.cohomology_finite_of_ample
