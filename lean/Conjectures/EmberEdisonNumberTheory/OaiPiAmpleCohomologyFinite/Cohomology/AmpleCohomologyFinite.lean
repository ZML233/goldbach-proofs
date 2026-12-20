import Conjectures.EmberEdisonNumberTheory.OaiPiNoetherianAmpleSerreVanishing.Ampleness.NoetherianAmpleProjectiveSections
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleCohomologyFinite.Geometry.ProjectiveFiniteCoordinates

/-
SPDX-License-Identifier: Apache-2.0
Adapt supporting results for the cohomology of line bundles.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Cohomology/AmpleCohomologyFinite.lean
-/

namespace OAI

noncomputable section
namespace PiExponent.AmpleCohomologyFinite
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
local instance gradedAlgebraCohomologyAmpleCohomologyFinite {S I : Type*} [CommSemiring S] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule I S) :=
  MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}

theorem projectiveBase_eq_polynomialProjectiveProjection
    {R σ : Type} [CommRing R] :
    projectiveBase (K := R) (σ := σ) = polynomialProjectiveProjection R σ := by
  rfl

theorem cohomology_finite_of_ample [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  obtain ⟨d, hd, σ, hσ, s, hs, hclosed⟩ := H.ample_projective_sections_noetherian p hH
  let : Fintype σ := hσ
  have : Nonempty σ := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    have hx : x ∈ (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) := by
      rw [hs]
      trivial
    obtain ⟨i, -⟩ := Opens.mem_iSup.mp hx
    exact ⟨i⟩
  let k : ℂ →+* Γ(X, ⊤) := baseScalars p
  let i : X ⟶ ProjectiveO1.projectiveSpace ℂ σ := sectionsMorphism k s hs
  have : IsClosedImmersion i := hclosed
  have hover : i ≫ polynomialProjectiveProjection ℂ σ = p := by
    rw [← projectiveBase_eq_polynomialProjectiveProjection]
    exact (sectionsMorphism_over k s hs).trans (toSpec_scalarMap p)
  exact ProjectiveFiniteCoordinates.projectiveOver_cohomology_finite p i hover M q

end PiExponent.AmpleCohomologyFinite

end

end OAI
