import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiJetRestrictionOfH1Zero.Ampleness.ArchivedJetLifting
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleClosure.Cohomology.CechH1Transfer
import Conjectures.EmberEdisonNumberTheory.OaiPiSerreSectionLifting.SerreSectionLifting
import Conjectures.EmberEdisonNumberTheory.OaiPiJetRestrictionAmpleComparison.AmpleComparison

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/BlowupJetSurjectivity.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiJetRestrictionAmpleComparison : (∀ {X B : AlgebraicGeometry.Scheme.{0}} {R : Type}
  [CommRing R] [IsNoetherianRing R] [AlgebraicGeometry.IsNoetherian X]
  (f : Quiver.Hom B X) (p : Quiver.Hom B (AlgebraicGeometry.Spec (CommRingCat.of R)))
  [AlgebraicGeometry.IsProper p]
  (I : X.IdealSheafData) (A : OAI.PiExponentSeshadri.Geometry.LineBundle X)
  (F : OAI.PiExponentSeshadri.Geometry.LineBundle B) (hF : OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple B F)
  {J : Type} (U : J → X.Opens) (hU : ∀ j, AlgebraicGeometry.IsAffineOpen (U j))
  (hcover : iSup U = ⊤),
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nonempty
    (OAI.PiExponent.GeometrySupport.CechH1Transfer.SectionComparison U (fun j => (TopologicalSpace.Opens.map f.base).obj (U j))
      (OAI.PiExponent.BlowupJetSurjectivity.twistedIdeal I A n) (OAI.PiExponentSeshadri.Geometry.modulePow B F.sheaf n))) →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Function.Surjective (OAI.PiExponent.BlowupJetSurjectivity.jetRestriction I A n)) := by
  exact OAI.PiExponent.BlowupJetSurjectivity.eventual_jetRestriction_surjective_of_ample_comparison
