import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Ampleness.LineAmpleOperations
import Conjectures.EmberEdisonNumberTheory.OaiPiSectionZeroSupport.Approximation.SectionZeroSupport
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleSectionWithZero.NonzeroAmpleSection

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/AmpleCurveDegreePositive.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiAmpleSectionWithZero : (∀ {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X],
      topologicalKrullDim X = 1 → ∀ (L : OAI.PiExponentSeshadri.Geometry.LineBundle X), L.IsAmple →
        ∃ n : ℕ, 0 < n ∧ ∃ s : OAI.PiExponentSeshadri.Geometry.GlobalSections X (L.pow n).sheaf,
          s ≠ 0 ∧ ∃ y : X, y ∉ OAI.PiExponentSeshadri.Geometry.sectionOpen X s) := by
  exact OAI.PiExponent.CurveDegree.ample_section_vanishing_at_a_point
