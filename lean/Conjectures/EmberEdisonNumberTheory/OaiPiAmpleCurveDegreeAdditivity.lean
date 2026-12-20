import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Cohomology.CurveEuler
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Ampleness.LineAmpleOperations
import Conjectures.EmberEdisonNumberTheory.OaiPiCurveDegreeAdditivity
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleCohomologyFinite
import Conjectures.EmberEdisonNumberTheory.OaiPiLineCohomologyDimension
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Geometry.LineBundleCoherent

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Geometry/CurveDegreeLaws.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiAmpleCurveDegreeAdditivity : (∀ {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
          (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
          [AlgebraicGeometry.IsProper p], topologicalKrullDim X ≤ 1 →
          ∀ (H : OAI.PiExponentSeshadri.Geometry.LineBundle X), H.IsAmple →
          ∀ L M : OAI.PiExponentSeshadri.Geometry.LineBundle X,
            OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 (L.tensor M).sheaf -
              OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 M.sheaf =
            OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 L.sheaf -
              OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 (OAI.PiExponentSeshadri.Geometry.structureSheaf X)) := by
  intro X _ p _ hd H hH L M
  refine Conjectures.EmberEdisonNumberTheory.OaiPiCurveDegreeAdditivity p hd H hH ?_ ?_ L M
  · intro N q _
    letI : N.sheaf.IsFinitePresentation :=
      OAI.PiExponent.GeometrySupport.LineBundleCoherent.lineBundle_isFinitePresentation N
    exact Conjectures.EmberEdisonNumberTheory.OaiPiAmpleCohomologyFinite p H hH N.sheaf q
  · intro N
    have hz := Conjectures.EmberEdisonNumberTheory.OaiPiLineCohomologyDimension 1 p H hH N hd 2 (by omega)
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
