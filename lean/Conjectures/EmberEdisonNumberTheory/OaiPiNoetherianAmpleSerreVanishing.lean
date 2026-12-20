import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Cohomology.CurveEuler
import Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing.Cohomology.NoetherianAmpleSerreVanishing

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Cohomology/NoetherianAmpleSerreVanishing.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing : (∀ {X : AlgebraicGeometry.Scheme.{0}} {R : Type}
  [CommRing R] [IsNoetherianRing R]
  (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of R))) [AlgebraicGeometry.IsProper p]
  (L : OAI.PiExponentSeshadri.Geometry.LineBundle X)
  (hL : OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple X L),
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, 0 < q →
    ∀ x : OAI.PiExponentSeshadri.Geometry.cohomology
      (OAI.PiExponentSeshadri.Geometry.modulePow X L.sheaf n) q, x = 0) := by
  exact OAI.PiExponent.GeometrySupport.NoetherianAmpleSerreVanishing.ample_power_cohomology_zero
