import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiBlowupJetAffineRecovery.BlowupJetReesReduction
import Conjectures.EmberEdisonNumberTheory.OaiPiBlowupJetSurjectivity.Ampleness.BlowupJetSurjectivityComplete

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/BlowupJetSurjectivityComplete.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiBlowupJetSurjectivity : (∀ {X : AlgebraicGeometry.Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
    (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of R))) [AlgebraicGeometry.IsProper p]
    (I : X.IdealSheafData) (A : OAI.PiExponentSeshadri.Geometry.LineBundle X),
    OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple (OAI.PiExponentSeshadri.BlowupGluing.scheme I)
      ((OAI.PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I).tensor (A.pullback (OAI.PiExponentSeshadri.BlowupGluing.projection I))) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Function.Surjective (OAI.PiExponent.BlowupJetSurjectivity.jetRestriction I A n)) := by
  exact OAI.PiExponent.BlowupJetSurjectivity.eventual_blowup_jetRestriction_surjective
