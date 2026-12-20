import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Cohomology.CurveEuler
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Polynomials.FrameCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiPiZeroDimensionalAmple.Geometry.FiniteCurveZeros
import Conjectures.EmberEdisonNumberTheory.OaiPiCartierDegreeLength.Geometry.CartierDegreeLength

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Geometry/CartierDegreeLength.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiCartierDegreeLength : (∀ {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
          (p : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsProper p]
          (hd : topologicalKrullDim X ≤ 1)
          (M N : OAI.PiExponentSeshadri.Geometry.LineBundle X) (φ : Quiver.Hom M.sheaf N.sheaf) [CategoryTheory.Mono φ]
          (I : X.IdealSheafData) (hI : I ≠ ⊥)
          (heq : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
            ∃ e : CategoryTheory.Iso (M.sheaf.restrict U.1.ι) (OAI.PiExponentSeshadri.Frames.O U.1.toScheme),
            ∃ d : CategoryTheory.Iso (N.sheaf.restrict U.1.ι) (OAI.PiExponentSeshadri.Frames.O U.1.toScheme),
              I.ideal U = Ideal.span (Set.singleton (U.1.topIso.hom
                (OAI.PiExponentSeshadri.Frames.endValue (CategoryTheory.CategoryStruct.comp e.inv
                  (CategoryTheory.CategoryStruct.comp ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.1.ι).map φ) d.hom))))))
          (hfiniteM : ∀ n ≤ 1,
            letI := Module.compHom (OAI.PiExponentSeshadri.Geometry.cohomology M.sheaf n) (OAI.PiExponentSeshadri.Geometry.baseScalars p)
            FiniteDimensional ℂ (OAI.PiExponentSeshadri.Geometry.cohomology M.sheaf n))
          (hfiniteN : ∀ n ≤ 1,
            letI := Module.compHom (OAI.PiExponentSeshadri.Geometry.cohomology N.sheaf n) (OAI.PiExponentSeshadri.Geometry.baseScalars p)
            FiniteDimensional ℂ (OAI.PiExponentSeshadri.Geometry.cohomology N.sheaf n))
          [Subsingleton (OAI.PiExponentSeshadri.Geometry.cohomology M.sheaf 2)],
          letI : Finite I.subscheme := OAI.PiExponentSeshadri.Geometry.finite_subscheme_of_curve p hd I hI
          letI : Fintype I.subscheme := Fintype.ofFinite _
          OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 N.sheaf -
            OAI.PiExponentSeshadri.Geometry.eulerCharacteristic p 1 M.sheaf =
              Finset.sum Finset.univ (fun x : I.subscheme =>
                ((Module.length (I.subscheme.presheaf.stalk x)
                  (I.subscheme.presheaf.stalk x)).toNat : ℤ))) := by
  exact OAI.PiExponent.CartierDegreeLength.cartier_euler_difference_eq_sum_local_lengths
