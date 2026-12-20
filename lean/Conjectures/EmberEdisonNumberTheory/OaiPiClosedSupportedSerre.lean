import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing.Approximation.ClosedImmersionSerreTransfer
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Approximation.ProjectionFormula
import Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing.Cohomology.NoetherianAmpleSerreVanishing
import Conjectures.EmberEdisonNumberTheory.OaiPiClosedSupportedSerre.ClosedSupportedSerre

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Approximation/ClosedSupportedSerre.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiClosedSupportedSerre : (∀ {X Y : AlgebraicGeometry.Scheme.{0}} {R : Type}
  [CommRing R] [IsNoetherianRing R]
  (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of R))) [AlgebraicGeometry.IsProper p]
  (i : Quiver.Hom Y X) [AlgebraicGeometry.IsClosedImmersion i]
  (L : OAI.PiExponentSeshadri.Geometry.LineBundle X) (hL : OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple Y (L.pullback i))
  (M : X.Modules) (N : Y.Modules) [N.IsFinitePresentation]
  (e : CategoryTheory.Iso M ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj N)),
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ q : ℕ, 0 < q →
    ∀ x : OAI.PiExponentSeshadri.Geometry.cohomology ((OAI.PiExponentSeshadri.Geometry.moduleTwistFunctor L n).obj M) q, x = 0) := by
  intro X Y R _ _ p _ i _ L hL M N _ e
  exact OAI.PiExponentSeshadri.Geometry.eventual_twist_ext_zero_of_closed_pushforward p i L hL M N e
