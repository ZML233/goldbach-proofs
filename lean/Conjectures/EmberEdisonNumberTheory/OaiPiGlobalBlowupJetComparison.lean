import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiGlobalReesRecoveryComparison.Ampleness.BlowupProperIntegral
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Geometry.LineBundleProduct
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleClosure.Cohomology.CechH1Transfer
import Conjectures.EmberEdisonNumberTheory.OaiPiJetRestrictionOfH1Zero.Ampleness.ArchivedJetLifting
import Conjectures.EmberEdisonNumberTheory.OaiPiGlobalBlowupJetComparison.BlowupJetComparison

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/GlobalBlowupJetSurjectivity.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiGlobalBlowupJetComparison : (∀ {X : AlgebraicGeometry.Scheme.{0}} {R : Type}
  [CommRing R] [IsNoetherianRing R]
  (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of R))) [AlgebraicGeometry.IsProper p]
  (I : X.IdealSheafData) (A : OAI.PiExponentSeshadri.Geometry.LineBundle X),
  let B := OAI.PiExponentSeshadri.BlowupGluing.scheme I
  let f := OAI.PiExponentSeshadri.BlowupGluing.projection I
  let F := (OAI.PiExponentSeshadri.BlowupGluing.exceptionalLineBundle I).tensor (A.pullback f)
  OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple B F →
  ∀ {J : Type} (U : J → X.Opens) (hU : ∀ j, AlgebraicGeometry.IsAffineOpen (U j))
    (hcover : iSup U = ⊤),
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nonempty
      (OAI.PiExponent.GeometrySupport.CechH1Transfer.SectionComparison U (fun j => (TopologicalSpace.Opens.map f.base).obj (U j))
        (OAI.PiExponent.BlowupJetSurjectivity.twistedIdeal I A n) (OAI.PiExponentSeshadri.Geometry.modulePow B F.sheaf n))) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Function.Surjective (OAI.PiExponent.BlowupJetSurjectivity.jetRestriction I A n)) := by
  exact OAI.PiExponent.BlowupJetSurjectivity.eventual_blowup_jetRestriction_surjective_of_section_comparison
