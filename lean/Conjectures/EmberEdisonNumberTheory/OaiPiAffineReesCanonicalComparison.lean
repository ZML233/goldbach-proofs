import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Geometry.CanonicalRecoveryProperties
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Ampleness.BlowupIdeal
import Conjectures.EmberEdisonNumberTheory.OaiPiAffineReesCanonicalComparison.Approximation.CanonicalAffineRecovery

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Approximation/CanonicalAffineRecovery.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiAffineReesCanonicalComparison : (∀ {R : Type} [CommRing R] {Y : AlgebraicGeometry.Scheme.{0}}
  (I : Ideal R) (f : Quiver.Hom Y (AlgebraicGeometry.Spec (CommRingCat.of R)))
  [AlgebraicGeometry.QuasiCompact f]
  (L : OAI.PiExponentSeshadri.Geometry.LineBundle Y) (ι : Quiver.Hom L.sheaf (OAI.PiExponentSeshadri.Geometry.structureSheaf Y))
  (hL : OAI.PiExponentSeshadri.Geometry.PresentsPullbackIdeal (OAI.PiExponentSeshadri.IdealPullback.specIdeal I) f L ι)
  (r : ↥I → L.sheaf.val.obj (Opposite.op (⊤ : Y.Opens))),
  (∀ a : ↥I, ι.app ⊤ (r a) =
    f.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of R)).inv a.val)) →
  (Function.Bijective r ↔
    Function.Bijective ((OAI.PiExponent.GeometrySupport.IdealPullbackMap.comap f (OAI.PiExponentSeshadri.IdealPullback.specIdeal I)).app ⊤))) := by
  exact OAI.PiExponent.CanonicalAffineRecovery.bijective_iff_comap
