import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Ampleness.ExceptionalRecoveryMap
import Conjectures.EmberEdisonNumberTheory.OaiPiCanonicalRecoveryProperties.Geometry.LineBundleProduct
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleClosure.Cohomology.CechH1Transfer
import Conjectures.EmberEdisonNumberTheory.OaiPiFiniteReesSectionComparison.Ampleness.FiniteReesComparison

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/FiniteReesComparison.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiFiniteReesSectionComparison : (∀ {X Y : AlgebraicGeometry.Scheme.{0}} (f : Quiver.Hom Y X)
  [AlgebraicGeometry.QuasiCompact f] (I : X.IdealSheafData)
  (E : OAI.PiExponentSeshadri.Geometry.LineBundle Y) (ι : Quiver.Hom E.sheaf (OAI.PiExponentSeshadri.Geometry.structureSheaf Y))
  (hE : OAI.PiExponentSeshadri.Geometry.PresentsPullbackIdeal I f E ι) [CompactSpace X] [X.IsSeparated]
  (A : OAI.PiExponentSeshadri.Geometry.LineBundle X),
  (∀ U : X.affineOpens, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Function.Bijective ((OAI.PiExponent.GeometrySupport.ExceptionalRecoveryMap.ordinaryMap f I E ι hE n).app U.1)) →
  ∃ k : ℕ, ∃ U : Fin k → X.affineOpens, iSup (fun i => (U i).1) = ⊤ ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nonempty
      (OAI.PiExponent.GeometrySupport.CechH1Transfer.SectionComparison (fun i => (U i).1) (fun i => (TopologicalSpace.Opens.map f.base).obj (U i).1)
        ((OAI.PiExponentSeshadri.Geometry.moduleTwistFunctor A n).obj (OAI.PiExponentSeshadri.IdealModule.closedModule (I ^ n)))
        ((E.tensor (A.pullback f)).pow n).sheaf)) := by
  exact OAI.PiExponent.GeometrySupport.ExceptionalRecoveryMap.eventual_comparison_of_affine_recovery
