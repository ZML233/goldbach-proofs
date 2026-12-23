import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.DedekindDomain.Different
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M039
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M045
import Conjectures.Erdos.MerelMaximalWeil.M048
import Conjectures.Erdos.MerelMaximalWeil.M049

section Src_DotTwoActualChevalleyRestrictionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.MarkedChevalleyActionDraft
noncomputable section
universe u

namespace ActualChevalley

variable {k : Type u} [Field k] {G : CG k} (E : ActualChevalley G)

variable (hzero : ∀ f : G ⟶ G,
  (E.inclusion.hom.hom.hom ≫ f.hom.hom.hom) ≫ E.projection.hom.hom.hom = 1)

def restrictUnderlying (f : G ⟶ G) : E.affine.X ⟶ E.affine.X :=
  Classical.choose ((E.kernelPoints E.affine.X _).mp (hzero f))

theorem restrictUnderlying_fac (f : G ⟶ G) :
    E.restrictUnderlying hzero f ≫ E.inclusion.hom.hom.hom =
      E.inclusion.hom.hom.hom ≫ f.hom.hom.hom :=
  Classical.choose_spec ((E.kernelPoints E.affine.X _).mp (hzero f))

def restrictEnd (f : G ⟶ G) : E.affine ⟶ E.affine := by
  let j := E.inclusion.hom.hom.hom
  let w := f.hom.hom.hom
  let v := E.restrictUnderlying hzero f
  have hv : v ≫ j = j ≫ w := E.restrictUnderlying_fac hzero f
  let _ : IsClosedImmersion j.left := E.inclusion_closed
  let _ : Mono j := Over.mono_of_mono_left j
  let _ : IsMonHom v := by
    constructor
    · apply (cancel_mono j).mp
      rw [Category.assoc, hv, ← Category.assoc, IsMonHom.one_hom j,
        IsMonHom.one_hom w]
    · apply (cancel_mono j).mp
      calc
        (μ[E.affine.X] ≫ v) ≫ j = μ[E.affine.X] ≫ (j ≫ w) := by rw [Category.assoc, hv]
        _ = ((j ≫ w) ⊗ₘ (j ≫ w)) ≫ μ[G.X] := IsMonHom.mul_hom _
        _ = ((v ≫ j) ⊗ₘ (v ≫ j)) ≫ μ[G.X] := by rw [hv]
        _ = (v ⊗ₘ v) ≫ ((j ⊗ₘ j) ≫ μ[G.X]) := by
          rw [← tensorHom_comp_tensorHom, Category.assoc]
        _ = ((v ⊗ₘ v) ≫ μ[E.affine.X]) ≫ j := by rw [Category.assoc, IsMonHom.mul_hom j]
  exact InducedCategory.homMk (Grp.homMk v)

theorem restrictEnd_fac (f : G ⟶ G) :
    (E.restrictEnd hzero f).hom.hom.hom ≫ E.inclusion.hom.hom.hom =
      E.inclusion.hom.hom.hom ≫ f.hom.hom.hom :=
  E.restrictUnderlying_fac hzero f

theorem restrictEnd_id : E.restrictEnd hzero (𝟙 G) = 𝟙 E.affine := by
  apply CommGrp.hom_ext
  let _ : IsClosedImmersion E.inclusion.hom.hom.hom.left := E.inclusion_closed
  let _ : Mono E.inclusion.hom.hom.hom := Over.mono_of_mono_left _
  apply (cancel_mono E.inclusion.hom.hom.hom).mp
  rw [E.restrictEnd_fac]
  change E.inclusion.hom.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ E.inclusion.hom.hom.hom
  simp

theorem restrictEnd_comp (f g : G ⟶ G) :
    E.restrictEnd hzero (f ≫ g) = E.restrictEnd hzero f ≫ E.restrictEnd hzero g := by
  apply CommGrp.hom_ext
  let _ : IsClosedImmersion E.inclusion.hom.hom.hom.left := E.inclusion_closed
  let _ : Mono E.inclusion.hom.hom.hom := Over.mono_of_mono_left _
  apply (cancel_mono E.inclusion.hom.hom.hom).mp
  rw [E.restrictEnd_fac]
  change E.inclusion.hom.hom.hom ≫ (f.hom.hom.hom ≫ g.hom.hom.hom) =
    ((E.restrictEnd hzero f).hom.hom.hom ≫ (E.restrictEnd hzero g).hom.hom.hom) ≫
      E.inclusion.hom.hom.hom
  rw [Category.assoc, E.restrictEnd_fac]
  simp only [← Category.assoc, E.restrictEnd_fac]

theorem restrictEnd_add (f g : G ⟶ G) :
    E.restrictEnd hzero (pointwiseTorusProduct f g) =
      pointwiseTorusProduct (E.restrictEnd hzero f) (E.restrictEnd hzero g) := by
  apply CommGrp.hom_ext
  let _ : IsClosedImmersion E.inclusion.hom.hom.hom.left := E.inclusion_closed
  let _ : Mono E.inclusion.hom.hom.hom := Over.mono_of_mono_left _
  apply (cancel_mono E.inclusion.hom.hom.hom).mp
  rw [E.restrictEnd_fac, pointwiseTorusProduct_hom, pointwiseTorusProduct_hom,
    MonObj.mul_comp, MonObj.comp_mul, E.restrictEnd_fac, E.restrictEnd_fac]

end ActualChevalley

end
end DotTwoMerel.MarkedChevalleyActionDraft

end Src_DotTwoActualChevalleyRestrictionDraft

section Src_DotTwoActualFrobeniusTateDraft

open CategoryTheory AlgebraicGeometry Polynomial

namespace DotTwoActualFrobeniusTate

open DotTwoFrobeniusKernel DotTwoActualFrobeniusResultant

theorem exists_tateCharpoly
    {K : Type} [Field K] [Fintype K] {A : Over (Spec (.of K))}
    (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ A))
    (hA : MerelFD.IsAV A G) {g : ℕ} (hg : 1 ≤ g)
    (hdim : topologicalKrullDim A.left = g) (F : A ⟶ A)
    (hF : FrobLocal.FrobOnPoints F) (y : A.left)
    (p ℓ : ℕ) [CharP K p] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) :
    let _ := G (MerelFD.testObj K)
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2 * g ∧
      ∃ u : AddMonoid.End (MerelFD.testObj K ⟶ A),
        (∀ (i : ℕ) (x : MerelFD.testObj K ⟶ A), x ≫ (End.of F ^ i).asHom = (u ^ i) x) ∧
        Nonempty (Module.Basis (Fin (2 * g)) ℤ_[ℓ]
          (TateModule ℓ (MerelFD.testObj K ⟶ A))) ∧
        ∀ b : Module.Basis (Fin (2 * g)) ℤ_[ℓ] (TateModule ℓ (MerelFD.testObj K ⟶ A)),
          ((DotTwoTateCharpoly.endMatrix b u).map (PadicInt.Coe.ringHom (p := ℓ))).charpoly =
            (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ]) := by
  classical
  let _ := G (MerelFD.testObj K)
  let _ := G A
  letI : IsProper A.hom := hA.1
  letI : GeometricallyConnected A.hom := hA.2.2.1
  letI : Smooth A.hom := hA.2.1
  letI : AlgebraicGeometry.IsReduced A.left :=
    MerelFD.Rigidity.reduced_of_smooth A.hom (fun R _ _ _ => FrobLocal.smooth_reduced K R)
  let law : MerelFD.Intersection.PointLaw A := ⟨G, hA.2.2.2⟩
  have hstalk := MerelFD.Intersection.frobeniusOnStalks_of_affine F
    (fun j _ => FrobLocal.affine_frob F hF j)
  have hpull : MerelFD.HasPullbackData G g F y :=
    MerelFD.Intersection.normalized_degree (AlgebraicClosure K) law hdim F
      (fun I hI n => MerelFD.Intersection.comap_frobenius_pow_baseChange F hstalk I hI n _)
      y (MerelFD.Cube.has_polarization (AlgebraicClosure K) law)
  obtain ⟨d, hp, hq⟩ := FiniteField.card K p
  have hcard (n : ℕ) :
      Nat.card (Stacks.TorsionCount.tors (MerelFD.testObj K ⟶ A) (ℓ ^ n)) =
        (ℓ ^ n) ^ (2 * g) := by
    have hn : (ℓ ^ n).Coprime (Fintype.card K) := by
      rw [hq]
      exact Nat.coprime_pow_primes n d (Fact.out : ℓ.Prime) hp hpℓ.symm
    exact geom_torsion_card G hA F hF y hpull (ℓ ^ n) hn
  have hBasis : Nonempty (Module.Basis (Fin (2 * g)) ℤ_[ℓ]
      (TateModule ℓ (MerelFD.testObj K ⟶ A))) :=
    TateModule.nonempty_basis_of_card_torsionBy ℓ (2 * g) hcard
  obtain ⟨P, hm, hd, u, hu, hk⟩ := exists_kernel_eq_resultant G hA hg hdim F hF y p
  refine ⟨P, hm, hd, u, hu, hBasis, fun b => ?_⟩
  let χ := P.map (Int.castRingHom ℚ)
  have hχ : χ.Monic := hm.map _
  have hχg : χ.natDegree = 2 * g :=
    (Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) P).trans hd
  have hker (R : ℤ[X]) (hR : ¬ (p : ℤ) ∣ R.coeff 0) :
      (Nat.card (aeval u R).ker : ℚ) = Stacks.Polynomial.normForm χ R := by
    rw [Stacks.Polynomial.normForm_eq_resultant hχ]
    exact hk R hR
  exact DotTwoTateCharpoly.charpoly_eq_of_kernel_normForm b hcard u p hp hpℓ χ hχ hχg hker

end DotTwoActualFrobeniusTate

end Src_DotTwoActualFrobeniusTateDraft

section Src_DotTwoCofiniteUnramifiedDraft

open NumberField IsDedekindDomain

namespace DotTwoFrobeniusDensity

theorem finrank_eq_one_of_cofinite_unramified_degree_one (K L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hU : ∀ b : HeightOneSpectrum (𝓞 L), b.under (𝓞 K) ∉ S →
      Algebra.IsUnramifiedAt (𝓞 K) b.asIdeal)
    (hR : ∀ b : HeightOneSpectrum (𝓞 L), b.under (𝓞 K) ∉ S →
      b.asIdeal.inertiaDeg (𝓞 K) = 1) : Module.finrank K L = 1 := by
  refine finrank_eq_one_of_cofinite_split K L S ?_ hR
  intro a ha
  letI : a.asIdeal.IsPrime := a.isPrime
  letI : a.asIdeal.IsMaximal := a.isMaximal
  obtain ⟨Q, hQ, hQa⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) a.asIdeal
  letI : Q.IsMaximal := hQ
  letI : Q.IsPrime := hQ.isPrime
  letI : Q.LiesOver a.asIdeal := hQa
  let b : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot a.ne_bot Q⟩
  have hb : b.under (𝓞 K) = a := HeightOneSpectrum.ext hQa.over.symm
  have hb' : b.under (𝓞 K) ∉ S := by rwa [hb]
  letI : Algebra.IsUnramifiedAt (𝓞 K) Q := hU b hb'
  have hdeg : Q.inertiaDeg (𝓞 K) = 1 := hR b hb'
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    a.asIdeal (𝓞 L) (L ≃ₐ[K] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx a.asIdeal Q (L ≃ₐ[K] L),
    Ideal.inertiaDegIn_eq_inertiaDeg a.asIdeal Q (L ≃ₐ[K] L),
    Ideal.ramificationIdx_eq_one Q (𝓞 K), hdeg, one_mul, mul_one,
    IsGalois.card_aut_eq_finrank K L] at h
  exact h

end DotTwoFrobeniusDensity

end Src_DotTwoCofiniteUnramifiedDraft

section Src_DotTwoEndDivision

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators
namespace DotTwoMerel
universe v u

section
variable {C : Type u} [Category.{v} C] {B X : C} [HasBinaryProduct B X]
variable (J : ∀ T : C, AddCommGroup (T ⟶ X))
variable (hn : ∀ (T U : C) (a : T ⟶ U) (x y : U ⟶ X),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

theorem naturalEndDivision_of_frozen_rank_epi (n : ℕ) (hnpos : 0 < n)
    (h : ∀ j : ℕ, (∃ F : Fin j → NaturalAdditivePointFamily B X J,
      ∀ c : Fin j → ℤ, (∀ T : C, ∀ (p : T ⟶ B) (x : T ⟶ X), let _ := J T
        (∑ i, c i • (F i).1.1 T p x) = 0) → ∀ i, c i = 0) ↔ j ≤ n)
    (hE : ∀ z : ↥(naturalAdditiveEndSubring (B := B) J hn), z ≠ 0 →
      Epi (naturalEndGeomMap J hn z)) :
    let _ := J (B ⨯ X)
    let M := ↥(naturalAdditiveEndSubring (B := B) J hn)
    ∃ D : DivisionRing (ℚ ⊗[ℤ] M), D.toRing = (inferInstance : Ring (ℚ ⊗[ℤ] M)) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] M) = n := by
  let _ := J (B ⨯ X)
  let M := ↥(naturalAdditiveEndSubring (B := B) J hn)
  obtain ⟨hr, hfin⟩ := naturalEndRing_rationalRank_of_frozen_tests J hn n h
  have hrc : Module.rank ℤ M = (n : Cardinal) :=
    (TensorProduct.isBaseChange ℤ M ℚ).rank_eq.symm.trans hr
  let _ : CharZero M := charZero_of_pos_integer_rank (by rw [hrc]; exact_mod_cast hnpos)
  let _ : IsDomain M := naturalEndRing_domain_of_epi J hn hE
  let _ : Module.IsTorsionFree ℤ M := MerelRationalDivision.intTorsionFreeOfCharZeroDomain M
  exact ⟨MerelRationalDivision.divisionRingRatTensorOfRank M hr,
    MerelRationalDivision.divisionRingRatTensorOfRank_toRing M hr, hfin⟩

end
end DotTwoMerel

end Src_DotTwoEndDivision

section Src_DotTwoNativePowerBaseChangeDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.NativePowerBaseChangeDraft
noncomputable section
universe u

open FlatImagePropertiesDraft


def nativePower {S : Scheme.{u}} (H : (CommGrp (Over (S)))) (n : ℕ) : H ⟶ H := by
  letI : IsCommMonObj H.toGrp.X := H.comm
  exact InducedCategory.homMk ((𝟙 H.toGrp) ^ n)

theorem nativePower_hom {S : Scheme.{u}} (H : (CommGrp (Over (S)))) (n : ℕ) :
    (nativePower H n).hom.hom.hom = (𝟙 H.X) ^ n := by
  change (((𝟙 H.toGrp) ^ n).hom).hom = _
  rw [Grp.Hom.hom_pow, Mon.Hom.hom_pow]
  rfl

theorem nativePower_point {S : Scheme.{u}} (H : (CommGrp (Over (S)))) (n : ℕ)
    {T : Over S} (x : T ⟶ H.X) :
    x ≫ (nativePower H n).hom.hom.hom = x ^ n := by
  rw [nativePower_hom, MonObj.comp_pow, Category.comp_id]

theorem nativePower_fibreMap {S U : Scheme.{u}} (t : U ⟶ S)
    (H : (CommGrp (Over (S)))) (n : ℕ) :
    (nativePower ((Over.pullback t).mapCommGrp.obj H) n).hom.hom.hom.left =
      fibreMap H.X.hom H.X.hom t (nativePower H n).hom.hom.hom.left
        (Over.w (nativePower H n).hom.hom.hom) := by
  let F := Over.pullback t
  let J := F.mapCommGrp.obj H
  let _ : GrpObj (F.obj H.X) := J.grp
  have hh : (nativePower J n).hom.hom.hom = F.map (nativePower H n).hom.hom.hom := by
    rw [nativePower_hom, nativePower_hom]
    change (𝟙 (F.obj H.X)) ^ n = F.map ((𝟙 H.X) ^ n)
    have h := (F.homMonoidHom (X := H.X) (M := H.X)).map_pow (𝟙 H.X) n
    change F.map ((𝟙 H.X) ^ n) = (F.map (𝟙 H.X)) ^ n at h
    rw [F.map_id] at h
    exact h.symm
  exact congrArg (fun a : J.X ⟶ J.X => a.left) hh

end
end DotTwoMerel.NativePowerBaseChangeDraft

end Src_DotTwoNativePowerBaseChangeDraft

section Src_DotTwoNeronPort252

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_finite_cohomology_pi_FD

universe u

noncomputable section

open Finset Function MvPolynomial

end
end ProjSpaceCech_GradedModule_finite_cohomology_pi_FD
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_finite_cohomology_pi_FD
universe u
open Finset Function MvPolynomial
theorem ProjSpaceCech.GradedModule.finite_cohomology_pi_FD (R : Type u) [CommRing R] (n :
    ℕ) {ι : Type} [Fintype ι] (d₀ : ι → ℤ) (i : ℕ) :
    Module.Finite R (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.pi (fun k =>
      ProjSpaceCech.GradedModule.FD R n (d₀ k))) i) :=
  by
  have : ∀ k, Module.Finite R (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.FD R n (d₀
    k)) i) :=
    fun k => ProjSpaceCech.GradedModule.finite_cohomology_FD R n (d₀ k) i
  obtain ⟨e⟩ := ProjSpaceCech.GradedModule.nonempty_HEquiv_pi (fun k =>
    ProjSpaceCech.GradedModule.FD R n (d₀ k)) i
  exact Module.Finite.equiv e.symm
end
end ProofImplementation

end Src_DotTwoNeronPort252

section Src_DotTwoNeronPort294

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace AbelianSchemePropertyBundle_baseChange_of_field

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

end AbelianSchemePropertyBundle_baseChange_of_field
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.AbelianSchemes
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs.AbelianSchemePropertyBundle_baseChange_of_field
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.baseChange_of_field
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) {k : Type u} [Field k]
    (ι : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    AbelianSchemePropertyBundle k (pullback.snd f ι) := by
  refine ⟨(smooth_isStableUnderBaseChange).of_isPullback
      (IsPullback.of_hasPullback f ι) hA.smooth,
    (IsProper.isStableUnderBaseChange).of_isPullback
      (IsPullback.of_hasPullback f ι) hA.proper, fun s => ?_,
    hA.hasGroupLaw.map fun G => G.baseChange ι⟩
  have hGI : GeometricallyIntegral f :=
    (GeometricallyIntegral.iff_geometricallyIntegral_fiber f).2 fun s =>
      (abelianSchemePropertyBundle_fibreStr hA s).geometricallyIntegral
  have hInt : IsIntegral (pullback f ι) :=
    pullback_of_geometrically hGI.geometrically_isIntegral k ι
  have huniv : (pullback.snd f ι).base ⁻¹' {s} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim (α := PrimeSpectrum k) _ _
  rw [huniv]
  exact (IrreducibleSpace.isIrreducible_univ _).isConnected
end

end Src_DotTwoNeronPort294

section Src_DotTwoNilpotentReciprocalBaseChangeDraft

open Polynomial
open scoped TensorProduct
namespace DotTwoMerel

theorem nilpotent_eq_zero_of_reciprocal_kernel_charpoly_of_extension
    {K E V : Type*} [Field K] [CharZero K] [Field E] [CharZero E] [IsAlgClosed E] [Algebra K E] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (q g d : ℕ) (hq1 : 1 < q) (U : Module.End K V) (F : V ≃ₗ[K] V)
    (hU : IsNilpotent U)
    (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (hH : U.ker ≤ U.ker.comap F.symm.toLinearMap)
    (hConj : F.toLinearMap * U * F.symm.toLinearMap = (1 + U) ^ q - 1)
    (hDetF : F.toLinearMap.det = (q : K) ^ g)
    (hDetK : (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)).det = (q : K) ^ d)
    (hDimV : Module.finrank K V = 2 * g) (hDimK : Module.finrank K U.ker = 2 * d)
    (P : ℤ[X]) (hCP : (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)).charpoly = P.map (Int.castRingHom K))
    (hRec : ∀ a : E, a ≠ 0 → aeval a P = 0 →
      IsIntegral ℤ ((q : E) / a)) : U = 0 := by
  let UE : Module.End E (E ⊗[K] V) := U.baseChange E
  let FE : (E ⊗[K] V) ≃ₗ[E] (E ⊗[K] V) := F.baseChange K E V V
  obtain ⟨hUE, hFE, hHE, hConjE⟩ := flatBaseChange_unipotent_setup (E := E) U F hF q hU hH hConj
  obtain ⟨hDetFE, hDetKE, hDimVE, hDimKE⟩ :=
    flatBaseChange_kernel_det_rank (E := E) U F hF q g d hDetF hDetK hDimV hDimK hFE
  obtain ⟨e, hCE⟩ := exists_flat_baseChange_kernel_conj (E := E) U F hF hFE
  let A : Module.End K ↥U.ker := F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)
  have hZero : UE = 0 :=
    unipotent_eq_zero_of_tensor_reciprocal_kernel (K := K) (E := E) (W := ↥U.ker) (M := E ⊗[K] V)
      q g d hq1 UE FE hUE hFE hConjE hDetFE hDetKE hDimVE hDimKE A e hCE P hCP hRec
  exact flatBaseChange_end_eq_zero (E := E) U hZero

theorem nilpotent_eq_zero_of_reciprocal_kernel_charpoly
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (q g d : ℕ) (hq1 : 1 < q) (U : Module.End K V) (F : V ≃ₗ[K] V)
    (hU : IsNilpotent U)
    (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (hH : U.ker ≤ U.ker.comap F.symm.toLinearMap)
    (hConj : F.toLinearMap * U * F.symm.toLinearMap = (1 + U) ^ q - 1)
    (hDetF : F.toLinearMap.det = (q : K) ^ g)
    (hDetK : (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)).det = (q : K) ^ d)
    (hDimV : Module.finrank K V = 2 * g) (hDimK : Module.finrank K U.ker = 2 * d)
    (P : ℤ[X]) (hCP : (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)).charpoly = P.map (Int.castRingHom K))
    (hRec : ∀ a : AlgebraicClosure K, a ≠ 0 → aeval a P = 0 →
      IsIntegral ℤ ((q : AlgebraicClosure K) / a)) : U = 0 := by
  exact nilpotent_eq_zero_of_reciprocal_kernel_charpoly_of_extension (E := AlgebraicClosure K) q g d hq1 U F hU hF hH hConj hDetF hDetK hDimV hDimK P hCP hRec
end DotTwoMerel

end Src_DotTwoNilpotentReciprocalBaseChangeDraft

section Src_DotTwoNumberFieldValuedCompletionPacketDraft

open IsLocalRing
open scoped NumberField

namespace DotTwoMerel
noncomputable section

def NumberFieldValuedCompletion.toCompletedDVR
    {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)} {p : ℕ}
    (V : NumberFieldValuedCompletion L P p) : NumberFieldCompletedDVR L P p := by
  letI : Field V.F := V.fField
  let v := V.v
  let R := v.valuationSubring
  letI : IsDiscreteValuationRing R := V.vDVR
  letI : IsAdicComplete (maximalIdeal R) R := V.vAdic
  letI : HenselianLocalRing R := V.vHenselLocal
  letI : IsFractionRing R V.F := (Valuation.valuationSubring.integers (v := v)).isFractionRing
  letI : CharZero V.F := V.fCharZero
  letI : CharP (ResidueField R) p := V.vResChar
  letI : Finite (ResidueField R) := V.vResFinite
  exact { R := R, F := V.F, embed := V.embed, residueEquiv := V.residueEquiv }

end
end DotTwoMerel

end Src_DotTwoNumberFieldValuedCompletionPacketDraft

section Src_DotTwoTorsionReceiver

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel

universe u

theorem relative_torsion_points_eq_of_residue
    {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    [LocallyOfFiniteType f]
    (G : RelativeGroupLaw R f)
    (hc : ∀ {U : Scheme.{u}} (t : U ⟶ Spec (CommRingCat.of R))
      (x y : SchemeHomOver t f), G.mul t x y = G.mul t y x)
    (t : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (hn : IsUnit (n : R)) (x y : SchemeHomOver t f)
    (hx : G.IsTorsionPoint t n x) (hy : G.IsTorsionPoint t n y)
    (hres : Spec.map (CommRingCat.ofHom (IsLocalRing.residue S)) ≫ x.1 =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue S)) ≫ y.1) : x = y := by
  let _ : FormallyUnramified (G.schemeNsmul n) :=
    G.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing hc n hn
  let _ : LocallyOfFiniteType (G.schemeNsmul n) := by
    have _ : LocallyOfFiniteType (G.schemeNsmul n ≫ f) := by
      rw [G.schemeNsmul_over]
      infer_instance
    exact locallyOfFiniteType_of_comp _ f
  have hcomp (z : SchemeHomOver t f) :
      z.1 ≫ G.schemeNsmul n = (G.nsmul t n z).1 := by
    have h := G.nsmul_natural f t z.1 z.2 n RelativeGroupLaw.idPoint
    have hz : GoodReductionJacobian.schemeHomOverComp z.1 z.2
        (RelativeGroupLaw.idPoint (f := f)) = z :=
      Subtype.ext (Category.comp_id _)
    rw [hz] at h
    exact congrArg Subtype.val h
  apply Subtype.ext
  apply scheme_homs_eq_of_agree_on_residue (G.schemeNsmul n) x.1 y.1 _ hres
  rw [hcomp x, hcomp y, show G.nsmul t n x = G.one t from hx,
    show G.nsmul t n y = G.one t from hy]

end DotTwoMerel

end Src_DotTwoTorsionReceiver
