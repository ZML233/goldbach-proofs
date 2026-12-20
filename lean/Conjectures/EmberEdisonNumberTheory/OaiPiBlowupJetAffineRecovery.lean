import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiGlobalReesRecoveryComparison.Ampleness.BlowupProperIntegral
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Ampleness.ExceptionalRecoveryMap
import Conjectures.EmberEdisonNumberTheory.OaiPiJetRestrictionOfH1Zero.Ampleness.ArchivedJetLifting
import Conjectures.EmberEdisonNumberTheory.OaiPiBlowupJetAffineRecovery.BlowupJetReesReduction

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/BlowupJetReesReduction.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiBlowupJetAffineRecovery : (∀ {X : AlgebraicGeometry.Scheme.{0}} {R : Type}
    [CommRing R] [IsNoetherianRing R]
    (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of R))) [AlgebraicGeometry.IsProper p]
    [AlgebraicGeometry.IsLocallyNoetherian X]
    (I : X.IdealSheafData) (A : OAI.PiExponentSeshadri.Geometry.LineBundle X),
    OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple (OAI.PiExponentSeshadri.BlowupGluing.scheme I)
      ((OAI.PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I).tensor (A.pullback (OAI.PiExponentSeshadri.BlowupGluing.projection I))) →
    (∀ U : X.affineOpens, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Function.Bijective ((OAI.PiExponent.GeometrySupport.ExceptionalRecoveryMap.ordinaryMap (OAI.PiExponentSeshadri.BlowupGluing.projection I)
        I (OAI.PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I)
        (OAI.PiExponentSeshadri.BlowupGluing.exceptionalInclusion I) (OAI.PiExponentSeshadri.BlowupGluing.exceptional_presents I) n).app U.1)) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Function.Surjective (OAI.PiExponent.BlowupJetSurjectivity.jetRestriction I A n)) := by
  exact OAI.PiExponent.BlowupJetSurjectivity.eventual_blowup_jetRestriction_surjective_of_affine_recovery
