import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing.Ampleness.NoetherianAmpleProjectiveSections
import Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing.Geometry.PolynomialProjectiveStructure
import Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing.Geometry.ProjectiveSpaceBasics
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleProjectiveEmbedding.Ampleness.AmpleFiniteProjectiveEmbedding

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/AmpleFiniteProjectiveEmbedding.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiAmpleProjectiveEmbedding : (∀ {X : AlgebraicGeometry.Scheme.{0}} [Nonempty X]
    (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsProper p]
    (H : OAI.PiExponentSeshadri.Geometry.LineBundle X), OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple X H →
      ∃ r : ℕ, ∃ i : Quiver.Hom X (OAI.PiExponent.ProjectiveO1.projectiveSpace ℂ (Fin (r + 1))),
        AlgebraicGeometry.IsClosedImmersion i ∧
          CategoryTheory.CategoryStruct.comp i (OAI.PiExponent.polynomialProjectiveProjection ℂ (Fin (r + 1))) = p) := by
  exact OAI.PiExponent.NumericalAmpleness.ample_finite_projective_embedding
