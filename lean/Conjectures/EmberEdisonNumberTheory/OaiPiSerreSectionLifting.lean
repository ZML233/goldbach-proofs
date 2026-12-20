import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing.Cohomology.NoetherianAmpleSerreVanishing
import Conjectures.EmberEdisonNumberTheory.OaiPiSerreSectionLifting.SerreSectionLifting

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Approximation/SerreSectionLifting.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiSerreSectionLifting : (∀ {X : AlgebraicGeometry.Scheme.{0}} {R : Type}
  [CommRing R] [IsNoetherianRing R]
  (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of R))) [AlgebraicGeometry.IsProper p]
  (L : OAI.PiExponentSeshadri.Geometry.LineBundle X)
  (hL : OAI.PiExponentSeshadri.Geometry.LineBundle.IsAmple X L)
  (S : CategoryTheory.ShortComplex X.Modules) (hS : S.ShortExact) [S.X₁.IsFinitePresentation],
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Function.Surjective (fun s : OAI.PiExponentSeshadri.Geometry.GlobalSections X ((OAI.PiExponentSeshadri.Geometry.moduleTwistFunctor L n).obj S.X₂) =>
      CategoryTheory.CategoryStruct.comp s ((OAI.PiExponentSeshadri.Geometry.moduleTwistFunctor L n).map S.g))) := by
  exact OAI.PiExponent.GeometrySupport.SerreSectionLifting.eventual_twist_globalSections_surjective
