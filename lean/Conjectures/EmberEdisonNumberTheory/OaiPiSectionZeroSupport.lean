import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Geometry.LineBundleTensor
import Conjectures.EmberEdisonNumberTheory.OaiPiSectionZeroSupport.Approximation.SectionZeroSupport

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Approximation/SectionZeroSupport.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiSectionZeroSupport : (∀ {X : AlgebraicGeometry.Scheme.{0}} (L : OAI.PiExponentSeshadri.Geometry.LineBundle X)
    (s : OAI.PiExponentSeshadri.Geometry.GlobalSections X L.sheaf),
    ∃ I : X.IdealSheafData, (I.support : Set X) =
      ((OAI.PiExponentSeshadri.Geometry.sectionOpen X s : Set X)ᶜ)) := by
  intro X L s
  exact ⟨OAI.PiExponent.SectionZeroIdeal.zeroIdeal L s, OAI.PiExponent.SectionZeroIdeal.zeroIdeal_support L s⟩
