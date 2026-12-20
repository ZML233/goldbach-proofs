import Conjectures.EmberEdisonNumberTheory.OaiPiJetRestrictionOfH1Zero.Ampleness.ArchivedJetLifting
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleClosure.Cohomology.CechH1Transfer
import Conjectures.EmberEdisonNumberTheory.OaiPiSerreSectionLifting.SerreSectionLifting
import Conjectures.EmberEdisonNumberTheory.OaiPiCompactJetIdeal.Jets.CompactJetIdealCoherent

/-
SPDX-License-Identifier: Apache-2.0
Reuse the archived jet restriction definition, affine-cover comparison, and ample Serre vanishing.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Ampleness/BlowupJetSurjectivity.lean
-/

namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport

variable {X B : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem eventual_jetRestriction_surjective_of_ample_comparison
    [IsNoetherian X]
    (f : B ⟶ X) (p : B ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (F : LineBundle B) (hF : LineBundle.IsAmple B F)
    {J : Type} (U : J → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : (⨆ i, U i) = ⊤)
    (hcomparison : ∃ N, ∀ n, N ≤ n → Nonempty
      (CechH1Transfer.SectionComparison U (fun i => f ⁻¹ᵁ U i)
        (twistedIdeal I A n) (modulePow B F.sheaf n))) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  obtain ⟨N₁, hN₁⟩ := NoetherianAmpleSerreVanishing.ample_power_cohomology_zero p F hF
  obtain ⟨N₂, hN₂⟩ := hcomparison
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  apply jetRestriction_surjective_of_h1_zero I A n
  let : (PiExponentSeshadri.IdealModule.closedModule (I ^ n)).IsFinitePresentation :=
    CompactJetIdeal.closedModule_isFinitePresentation (I ^ n)
  let : (twistedIdeal I A n).IsFinitePresentation :=
    FiniteGlobalPresentation.moduleTwist_isFinitePresentation A n _
  let : (twistedIdeal I A n).IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (twistedIdeal I A n)).choose.isQuasicoherent
  obtain ⟨P⟩ := hN₂ n ((le_max_right _ _).trans hn)
  apply P.cohomology_one_zero hU hcover _ (hN₁ n ((le_max_left _ _).trans hn) 1 (by decide))
  exact f.iSup_preimage_eq_top hcover

end
end PiExponent.BlowupJetSurjectivity

end OAI
