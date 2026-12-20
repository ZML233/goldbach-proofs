import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Ampleness.LineAmpleOperations
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Cohomology.CurveEuler
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Geometry.LineBundleProduct
import Conjectures.EmberEdisonNumberTheory.OaiPiCurveDegreeAdditivity.Geometry.CurveDegreeAdditivity

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Geometry/CurveDegreeAdditivity.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiCurveDegreeAdditivity : (∀ {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
          (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
          [AlgebraicGeometry.IsProper p], topologicalKrullDim X ≤ 1 →
          ∀ (H : OAI.PiExponentSeshadri.Geometry.LineBundle X), H.IsAmple →
          (∀ (L : OAI.PiExponentSeshadri.Geometry.LineBundle X) (n : ℕ), n ≤ 1 →
            letI := Module.compHom (OAI.PiExponentSeshadri.Geometry.cohomology L.sheaf n) (OAI.PiExponentSeshadri.Geometry.baseScalars p)
            FiniteDimensional ℂ (OAI.PiExponentSeshadri.Geometry.cohomology L.sheaf n)) →
          (∀ L : OAI.PiExponentSeshadri.Geometry.LineBundle X, Subsingleton (OAI.PiExponentSeshadri.Geometry.cohomology L.sheaf 2)) →
          ∀ L M : OAI.PiExponentSeshadri.Geometry.LineBundle X,
            OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 (L.tensor M).sheaf -
              OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 M.sheaf =
            OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 L.sheaf -
              OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 (OAI.PiExponentSeshadri.Geometry.structureSheaf X)) := by
  exact OAI.PiExponent.CurveDegree.tensor_euler_add
