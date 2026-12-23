import Conjectures.Erdos.MerelFrobeniusDegree
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Valuation.Extension
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034

section Src_DotTwoChevalleyPort033

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial MvPolynomial Algebra IntermediateField IsLocalRing
open IntermediateField.algebraAdjoinAdjoin TensorProduct

universe u

namespace AlgebraicCurve.CurveModel

noncomputable def freeSubmersivePresentation (R : Type u) [CommRing R] (ι : Type) :
    SubmersivePresentation R (MvPolynomial ι R) ι (PEmpty : Type) where
  __ := Generators.mvPolynomial R ι
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    simp only [Set.range_eq_empty, Ideal.span_empty, Generators.ker_mvPolynomial]
  map := PEmpty.elim
  map_inj := fun a => a.elim
  jacobian_isUnit := by
    rw [PreSubmersivePresentation.jacobian, LinearMap.det_eq_one_of_subsingleton, map_one]
    exact isUnit_one

scoped instance isStandardSmoothOfRelativeDimension_polynomial (R : Type u) [CommRing R] :
    IsStandardSmoothOfRelativeDimension 1 R R[X] := by
  have h : IsStandardSmoothOfRelativeDimension 1 R (MvPolynomial PUnit R) :=
    (freeSubmersivePresentation R PUnit).isStandardSmoothOfRelativeDimension
      (by simp only [Presentation.dimension, Nat.card_unique, Nat.card_of_isEmpty, Nat.sub_zero])
  exact IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) (R := R)
    (S := MvPolynomial PUnit R) (MvPolynomial.uniqueAlgEquiv R PUnit)

variable (K : Type u) [Field K]

theorem smoothOfRelativeDimension_one_Spec_polynomial :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K K[X]))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    (algebraMap K K[X])
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
      (isStandardSmoothOfRelativeDimension_polynomial K))

variable {L : Type u} [Field L] [Algebra K L]

section Coordinate

variable {A : Type u} [CommRing A] [IsDedekindDomain A] [Algebra K A]

theorem exists_mem_and_maximalIdeal_eq_span (𝔪 : Ideal A) [𝔪.IsPrime] (h𝔪 : 𝔪 ≠ ⊥) :
    ∃ u : A, u ∈ 𝔪 ∧ u ≠ 0 ∧
      maximalIdeal (Localization.AtPrime 𝔪) =
        Ideal.span {algebraMap A (Localization.AtPrime 𝔪) u} := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A h𝔪
    (Localization.AtPrime 𝔪)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime 𝔪)
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj 𝔪.primeCompl ϖ
  have hbu : IsUnit (algebraMap A (Localization.AtPrime 𝔪) (b : A)) := IsLocalization.map_units _ b
  have hirr : Irreducible (algebraMap A (Localization.AtPrime 𝔪) a) := by
    rw [← hab]
    exact (irreducible_mul_isUnit hbu).mpr hϖ
  refine ⟨a, ?_, ?_, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔪) 𝔪 a).mp
      ((mem_maximalIdeal _).mpr hirr.not_isUnit)
  · rintro rfl
    exact hirr.ne_zero (map_zero _)

variable [IsDomain A] in
omit [IsDedekindDomain A] in
theorem transcendental_of_mem {𝔪 : Ideal A} (hne : 𝔪 ≠ ⊤) {u : A} (hu : u ∈ 𝔪) (h0 : u ≠ 0) :
    Transcendental K u := by
  intro halg
  have hint : IsIntegral K u := halg.isIntegral
  have hc : (minpoly K u).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint h0
  have h := minpoly.aeval K u
  rw [← (minpoly K u).X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
  have key : algebraMap K A ((minpoly K u).coeff 0) =
      -(u * Polynomial.aeval u (minpoly K u).divX) :=
    eq_neg_of_add_eq_zero_right h
  exact hne (𝔪.eq_top_of_isUnit_mem (key ▸ 𝔪.neg_mem (𝔪.mul_mem_right _ hu))
    ((IsUnit.mk0 _ hc).map _))

end Coordinate

instance chartRing_finitePresentation [CharZero K] (s : L) [FiniteDimensional K⟮s⟯ L] :
    FinitePresentation K (chartRing K ({s} : Set L)) :=
  (Algebra.FinitePresentation.of_finiteType (R := K)).mp inferInstance

noncomputable local instance localQuotientField {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] :
    Field (R ⧸ I) :=
  Ideal.Quotient.field I

set_option synthInstance.maxHeartbeats 120000 in
theorem formallySmooth_chartRing_localization_closed [CharZero K]
    (s : L) [FiniteDimensional K⟮s⟯ L] (hs : Transcendental K s)
    (𝔪 : Ideal (chartRing K ({s} : Set L))) [𝔪.IsPrime] (h𝔪 : 𝔪 ≠ ⊥) :
    Algebra.FormallySmooth K (Localization.AtPrime 𝔪) := by
  have _ := hs
  have h𝔪max : 𝔪.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔪
  obtain ⟨u, hu𝔪, hu0, hspan⟩ := exists_mem_and_maximalIdeal_eq_span 𝔪 h𝔪
  have hu : Transcendental K u := transcendental_of_mem K h𝔪max.ne_top hu𝔪 hu0
  let alg : Algebra K[X] (chartRing K ({s} : Set L)) :=
    (Polynomial.aeval u : K[X] →ₐ[K] chartRing K ({s} : Set L)).toRingHom.toAlgebra
  have halg : ∀ f : K[X], algebraMap K[X] (chartRing K ({s} : Set L)) f = Polynomial.aeval u f :=
    fun _ => rfl
  have : IsScalarTower K K[X] (chartRing K ({s} : Set L)) :=
    IsScalarTower.of_algebraMap_eq fun k => ((Polynomial.aeval u).commutes k).symm
  have : IsScalarTower K K[X] (Localization.AtPrime 𝔪) :=
    IsScalarTower.of_algebraMap_eq fun k => by
      rw [IsScalarTower.algebraMap_apply K (chartRing K ({s} : Set L)) (Localization.AtPrime 𝔪),
        IsScalarTower.algebraMap_apply K[X] (chartRing K ({s} : Set L)) (Localization.AtPrime 𝔪),
        IsScalarTower.algebraMap_apply K K[X] (chartRing K ({s} : Set L))]
  have : Module.IsTorsionFree K[X] (chartRing K ({s} : Set L)) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (transcendental_iff_injective.mp hu)
  have : Module.Flat K[X] (chartRing K ({s} : Set L)) := inferInstance
  have : Algebra.FiniteType K[X] (chartRing K ({s} : Set L)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K K[X] (chartRing K ({s} : Set L))
  have : Algebra.FinitePresentation K[X] (chartRing K ({s} : Set L)) :=
    (Algebra.FinitePresentation.of_finiteType).mp ‹_›
  have hXp : (X : K[X]) ∈ 𝔪.under K[X] := by
    change algebraMap K[X] (chartRing K ({s} : Set L)) X ∈ 𝔪
    rwa [halg, Polynomial.aeval_X]
  have : (𝔪.under K[X]).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance fun h =>
      Polynomial.X_ne_zero ((Submodule.eq_bot_iff _).mp h X hXp)
  let := Localization.AtPrime.algebraOfLiesOver (𝔪.under K[X]) 𝔪
  have : CharZero (K[X] ⧸ 𝔪.under K[X]) :=
    charZero_of_injective_algebraMap (algebraMap K (K[X] ⧸ 𝔪.under K[X])).injective
  have : Module.Finite K (chartRing K ({s} : Set L) ⧸ 𝔪) :=
    finite_of_finite_type_of_isJacobsonRing K _
  have : Module.Finite (K[X] ⧸ 𝔪.under K[X]) (chartRing K ({s} : Set L) ⧸ 𝔪) :=
    Module.Finite.of_restrictScalars_finite K _ _
  have : Algebra.IsAlgebraic (K[X] ⧸ 𝔪.under K[X]) (chartRing K ({s} : Set L) ⧸ 𝔪) :=
    Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsSeparable (K[X] ⧸ 𝔪.under K[X]) (chartRing K ({s} : Set L) ⧸ 𝔪) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.IsUnramifiedAt K[X] 𝔪 := by
    rw [Algebra.isUnramifiedAt_iff_map_eq (p := 𝔪.under K[X])]
    refine ⟨inferInstance, le_antisymm ?_ ?_⟩
    · refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
      rw [Ideal.mem_comap,
        IsScalarTower.algebraMap_apply K[X] (chartRing K ({s} : Set L)) (Localization.AtPrime 𝔪)]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔪) 𝔪 _).mpr hf
    · rw [hspan, Ideal.span_le, Set.singleton_subset_iff]
      have : algebraMap (chartRing K ({s} : Set L)) (Localization.AtPrime 𝔪) u =
          algebraMap K[X] (Localization.AtPrime 𝔪) X := by
        rw [IsScalarTower.algebraMap_apply K[X] (chartRing K ({s} : Set L))
          (Localization.AtPrime 𝔪), halg, Polynomial.aeval_X]
      rw [SetLike.mem_coe, this]
      exact Ideal.mem_map_of_mem _ hXp
  have : Algebra.IsEtaleAt K[X] 𝔪 := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat 𝔪
  have : Algebra.FormallySmooth K[X] (Localization.AtPrime 𝔪) := inferInstance
  exact Algebra.FormallySmooth.comp K K[X] (Localization.AtPrime 𝔪)

theorem formallySmooth_chartRing_localization_bot [CharZero K]
    (s : L) [FiniteDimensional K⟮s⟯ L] :
    FormallySmooth K (Localization.AtPrime (⊥ : Ideal (chartRing K ({s} : Set L)))) := by
  let A := chartRing K ({s} : Set L)
  have heq : (⊥ : Ideal A).primeCompl = nonZeroDivisors A := by
    exact Ideal.primeCompl_bot
  have : IsLocalization (⊥ : Ideal A).primeCompl L :=
    heq.symm ▸ (inferInstance : IsFractionRing A L)
  let e : L ≃ₐ[K] Localization.AtPrime (⊥ : Ideal A) :=
    (IsLocalization.algEquiv (⊥ : Ideal A).primeCompl L _).restrictScalars K
  have : PerfectField K := .ofCharZero
  have : EssFiniteType (↥A) L :=
    EssFiniteType.of_isLocalization (S := L) (nonZeroDivisors (A : Type u))
  have : EssFiniteType K L := EssFiniteType.comp K (↥A) L
  exact FormallySmooth.of_equiv e

theorem chartRing_isSmoothAt [CharZero K] (s : L) [FiniteDimensional K⟮s⟯ L]
    (hs : Transcendental K s) (𝔭 : Ideal (chartRing K ({s} : Set L))) [𝔭.IsPrime] :
    IsSmoothAt K 𝔭 := by
  rcases eq_or_ne 𝔭 ⊥ with rfl | h𝔭
  · exact formallySmooth_chartRing_localization_bot K s
  · exact formallySmooth_chartRing_localization_closed K s hs 𝔭 h𝔭

theorem isStandardSmoothOfRelativeDimension_adjoin_single (s : L) (hs : Transcendental K s) :
    IsStandardSmoothOfRelativeDimension 1 K (Algebra.adjoin K {s}) := by
  have e : K[X] ≃ₐ[K] Algebra.adjoin K ({s} : Set L) :=
    (AlgEquiv.ofInjective (Polynomial.aeval (R := K) s)
      (transcendental_iff_injective.mp hs)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval K s).symm)
  exact IsStandardSmoothOfRelativeDimension.of_algEquiv 1 e

theorem rank_kaehler_eq_of_formallyEtale (B C : Type u) [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
    (M : Submonoid B) (hM : M ≤ nonZeroDivisors B) [IsLocalization M C] :
    Module.rank B Ω[B⁄K] = Module.rank C Ω[C⁄K] := by
  have : FormallyEtale B C := FormallyEtale.of_isLocalization (Rₘ := C) M
  have : IsLocalizedModule M ((KaehlerDifferential.map K K B C).restrictScalars B) :=
    (isLocalizedModule_iff_isBaseChange M C _).mpr
      (KaehlerDifferential.isBaseChange_of_formallyEtale K B C)
  rw [← IsLocalizedModule.rank_eq M hM ((KaehlerDifferential.map K K B C).restrictScalars B)]
  exact (IsLocalization.rank_eq C M hM).symm

theorem rank_kaehler_intermediateField_adjoin_single (s : L) (hs : Transcendental K s) :
    Module.rank K⟮s⟯ Ω[K⟮s⟯⁄K] = 1 := by
  have := isStandardSmoothOfRelativeDimension_adjoin_single K s hs
  have h1 : Module.rank (Algebra.adjoin K ({s} : Set L)) Ω[(Algebra.adjoin K ({s} : Set L))⁄K]
      = 1 := IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1
  rw [← rank_kaehler_eq_of_formallyEtale K (Algebra.adjoin K ({s} : Set L)) (↥K⟮s⟯)
    (nonZeroDivisors _) le_rfl]
  exact_mod_cast h1

theorem rank_kaehler_eq_one_of_finite_adjoin [CharZero K]
    (s : L) (hs : Transcendental K s) [FiniteDimensional K⟮s⟯ L] :
    Module.rank L Ω[L⁄K] = 1 := by
  have : CharZero K⟮s⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮s⟯).injective
  have : Algebra.IsSeparable K⟮s⟯ L := Algebra.IsSeparable.of_integral K⟮s⟯ L
  have : FormallyEtale (↥K⟮s⟯) L := FormallyEtale.of_isSeparable (↥K⟮s⟯) L
  have e := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (↥K⟮s⟯) L).symm
  rw [e.rank_eq, Module.rank_baseChange, rank_kaehler_intermediateField_adjoin_single K s hs,
    Cardinal.lift_one]

theorem rank_kaehler_chartRing_localization_away_eq_one [CharZero K]
    (s : L) [FiniteDimensional K⟮s⟯ L] (hs : Transcendental K s)
    (t : chartRing K ({s} : Set L)) (ht : t ≠ 0) :
    Module.rank (Localization.Away t) Ω[(Localization.Away t)⁄K] = 1 := by
  have htnzd := powers_le_nonZeroDivisors_of_noZeroDivisors ht
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away t) htnzd
  let : Algebra (Localization.Away t) L :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away t) L
      (Submonoid.powers t) (nonZeroDivisors _) htnzd
  have : IsScalarTower (chartRing K ({s} : Set L)) (Localization.Away t) L :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away t) L
      (Submonoid.powers t) (nonZeroDivisors _) htnzd
  have : IsScalarTower K (Localization.Away t) L :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := Localization.Away t) (A := L) fun a => by
      rw [IsScalarTower.algebraMap_apply K (↥(chartRing K ({s} : Set L))) L,
        IsScalarTower.algebraMap_apply (↥(chartRing K ({s} : Set L))) (Localization.Away t) L,
        ← IsScalarTower.algebraMap_apply K (↥(chartRing K ({s} : Set L))) (Localization.Away t)]
  have : IsFractionRing (Localization.Away t) L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers t) (Localization.Away t) L
  rw [rank_kaehler_eq_of_formallyEtale K (Localization.Away t) L (nonZeroDivisors _) le_rfl]
  exact_mod_cast rank_kaehler_eq_one_of_finite_adjoin K s hs

theorem formallySmooth_chartRing [CharZero K]
    (s : L) [FiniteDimensional K⟮s⟯ L] (hs : Transcendental K s) :
    FormallySmooth K (chartRing K ({s} : Set L)) := by
  rw [← smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  exact fun 𝔭 => chartRing_isSmoothAt K s hs 𝔭.asIdeal

theorem locally_isStandardSmoothOfRelativeDimension_one_chartRing [CharZero K]
    (s : L) [FiniteDimensional K⟮s⟯ L] (hs : Transcendental K s) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap K (chartRing K ({s} : Set L))) := by
  have : Algebra.Smooth K (chartRing K ({s} : Set L)) :=
    { formallySmooth := formallySmooth_chartRing K s hs
      finitePresentation := chartRing_finitePresentation K s }
  obtain ⟨σ, hσ, hstd⟩ :=
    Algebra.Smooth.exists_span_eq_top_isStandardSmooth K (chartRing K ({s} : Set L))
  refine ⟨σ \ {0}, by rw [Ideal.span_sdiff_singleton_zero]; exact hσ, fun t ht => ?_⟩
  obtain ⟨htσ, ht0⟩ := ht; simp only [Set.mem_singleton_iff] at ht0
  change RingHom.IsStandardSmoothOfRelativeDimension 1
    ((algebraMap _ (Localization.Away t)).comp (algebraMap K (chartRing K ({s} : Set L))))
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have := hstd t htσ
  have : IsDomain (Localization.Away t) := IsLocalization.isDomain_of_le_nonZeroDivisors
    (Localization.Away t) (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)
  exact (IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth 1).mpr
    (rank_kaehler_chartRing_localization_away_eq_one K s hs t ht0)

theorem smoothOfRelativeDimension_one_Spec_chartRing [CharZero K]
    (s : L) [FiniteDimensional K⟮s⟯ L] (hs : Transcendental K s) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({s} : Set L))))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact locally_isStandardSmoothOfRelativeDimension_one_chartRing K s hs

end AlgebraicCurve.CurveModel

end

end Src_DotTwoChevalleyPort033

section Src_DotTwoFrobeniusKernelDraft

open CategoryTheory AlgebraicGeometry Polynomial
open scoped BigOperators

namespace DotTwoFrobeniusKernel

noncomputable section

variable {K : Type} [Field K] [Fintype K] {X : Over (Spec (.of K))}
  (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))

def pullAdd (hX : MerelFD.IsAV X G) {Y Z : Over (Spec (.of K))} (x : Y ⟶ Z) :
    let _ := G Y
    let _ := G Z
    (Z ⟶ X) →+ (Y ⟶ X) := by
  let _ := G Y
  let _ := G Z
  exact AddMonoidHom.mk' (fun f => x ≫ f) (hX.2.2.2 Y Z x)

def geomEval (F : X ⟶ X) (R : ℤ[X]) : X ⟶ X := by
  let _ := G X
  exact ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i • (End.of F ^ i).asHom

def geomTail (F : X ⟶ X) (R : ℤ[X]) : X ⟶ X := by
  let _ := G X
  exact ∑ i ∈ Finset.range R.natDegree, R.coeff (i + 1) • (End.of F ^ (i + 1)).asHom

theorem geomEval_split (F : X ⟶ X) (R : ℤ[X]) :
    let _ := G X
    geomEval G F R = R.coeff 0 • (𝟙 X : X ⟶ X) + geomTail G F R := by
  let _ := G X
  unfold geomEval geomTail
  rw [Finset.sum_range_succ', pow_zero, End.one_asHom, add_comm]

theorem tail_infConstant (hX : MerelFD.IsAV X G) (F : X ⟶ X)
    (hF : FrobLocal.FrobOnPoints F) (R : ℤ[X]) :
    MerelFD.InfConstant (geomTail G F R) := by
  intro A B φ hs hk v x y hxy
  let _ := G X
  let _ := G (Over.mk v)
  let px := pullAdd G hX x
  let py := pullAdd G hX y
  change px (geomTail G F R) = py (geomTail G F R)
  unfold geomTail
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  exact congrArg (fun a : Over.mk v ⟶ X => R.coeff (i + 1) • a)
    (MerelFD.infConstantFrobPow G hX F hF i φ hs hk x y hxy)

theorem geomEval_finiteEtale_pos (hX : MerelFD.IsAV X G) (F : X ⟶ X)
    (hF : FrobLocal.FrobOnPoints F) (R : ℤ[X]) (a : ℕ)
    (hR : R.coeff 0 = (a : ℤ)) (ha : a.Coprime (Fintype.card K)) :
    IsFinite (geomEval G F R).left ∧ Etale (geomEval G F R).left := by
  let _ := G X
  have hneg : MerelFD.InfConstant (-geomTail G F R) := by
    intro A B φ hs hk v x y hxy
    let _ := G (Over.mk v)
    let px := pullAdd G hX x
    let py := pullAdd G hX y
    change px (-geomTail G F R) = py (-geomTail G F R)
    rw [map_neg, map_neg]
    exact congrArg Neg.neg (tail_infConstant G hX F hF R φ hs hk x y hxy)
  have hunit : IsUnit (a : K) := by
    apply (ha.cast (R := K)).isUnit_of_dvd
    rw [FiniteField.cast_card_eq_zero K]
    exact dvd_zero _
  rw [geomEval_split, hR, natCast_zsmul, ← sub_neg_eq_add]
  exact MerelFD.mulSubFiniteEtaleOfUnit G hX _ hneg a hunit

theorem geomEval_point (hX : MerelFD.IsAV X G) (F : X ⟶ X) (R : ℤ[X]) :
    let _ := G (MerelFD.testObj K)
    ∀ u : AddMonoid.End (MerelFD.testObj K ⟶ X),
      (∀ (i : ℕ) (x : MerelFD.testObj K ⟶ X), x ≫ (End.of F ^ i).asHom = (u ^ i) x) →
      ∀ x : MerelFD.testObj K ⟶ X, x ≫ geomEval G F R = (aeval u R) x := by
  let _ := G X
  let _ := G (MerelFD.testObj K)
  intro _ u hU x
  let px := pullAdd G hX x
  let ex : AddMonoid.End (MerelFD.testObj K ⟶ X) →+ (MerelFD.testObj K ⟶ X) := AddMonoidHom.eval x
  change px (geomEval G F R) = ex (aeval u R)
  rw [geomEval, Polynomial.aeval_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  exact congrArg (fun z : MerelFD.testObj K ⟶ X => R.coeff i • z) (hU i x)

private theorem natCard_of_encard_eq {A : Type*} (s : Set A) (d : ℕ)
    (hs : s.encard = (d : ENat)) : Nat.card s = d := by
  letI : Finite s := (Set.finite_of_encard_eq_coe hs).to_subtype
  rw [Set.encard, ENat.card_eq_coe_natCard] at hs
  exact Nat.cast_injective (R := ENat) hs

private theorem encard_preimage_const {A B : Type*} (f : A → B) (s : Set B) (a : ℕ)
    (hf : ∀ z : B, Set.encard {x : A | f x = z} = (a : ENat)) (hs : s.Finite) :
    (f ⁻¹' s).encard = s.encard * a := by
  have hd : s.PairwiseDisjoint (fun z ↦ {x | f x = z}) := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr fun x hx hy ↦ huv ((show f x = u from hx).symm.trans hy)
  have hu : f ⁻¹' s = ⋃ z ∈ s, {x | f x = z} := by
    ext x
    simp
  rw [hu, hs.encard_biUnion hd, finsum_mem_eq_finite_toFinset_sum _ hs,
    Finset.sum_congr rfl (fun z _ ↦ hf z), Finset.sum_const, nsmul_eq_mul,
    hs.encard_eq_coe_toFinset_card]

theorem kernel_card (hX : MerelFD.IsAV X G) (F : X ⟶ X) (y : X.left) :
    let _ := G (MerelFD.testObj K)
    ∀ u : AddMonoid.End (MerelFD.testObj K ⟶ X),
      (∀ (i : ℕ) (x : MerelFD.testObj K ⟶ X), x ≫ (End.of F ^ i).asHom = (u ^ i) x) →
      ∀ R : ℤ[X], IsFinite (geomEval G F R).left ∧ Etale (geomEval G F R).left →
      Nat.card (aeval u R).ker = (geomEval G F R).left.finrank y := by
  let _ := G (MerelFD.testObj K)
  intro _ u hU R hfin
  let M := MerelFD.testObj K ⟶ X
  let s : Set M := {x | x ≫ geomEval G F R = (0 : M)}
  have E : (↥s) ≃ (aeval u R).ker := Equiv.subtypeEquivRight fun x => by
    change (x ≫ geomEval G F R = (0 : M)) ↔ (aeval u R) x = (0 : M)
    have hx := geomEval_point G hX F R u hU x
    exact ⟨fun h => hx.symm.trans h, fun h => hx.trans h⟩
  have hs := MerelFD.pointRank hX.2.2.1 (geomEval G F R) hfin y (0 : M)
  exact (Nat.card_congr E).symm.trans (natCard_of_encard_eq s _ hs)

theorem geom_rank_mul (hX : MerelFD.IsAV X G) (F : X ⟶ X) (y : X.left) :
    let _ := G (MerelFD.testObj K)
    ∀ u : AddMonoid.End (MerelFD.testObj K ⟶ X),
      (∀ (i : ℕ) (x : MerelFD.testObj K ⟶ X), x ≫ (End.of F ^ i).asHom = (u ^ i) x) →
      ∀ R S : ℤ[X],
      (IsFinite (geomEval G F R).left ∧ Etale (geomEval G F R).left) →
      (IsFinite (geomEval G F S).left ∧ Etale (geomEval G F S).left) →
      (IsFinite (geomEval G F (R * S)).left ∧ Etale (geomEval G F (R * S)).left) →
      (geomEval G F (R * S)).left.finrank y =
        (geomEval G F R).left.finrank y * (geomEval G F S).left.finrank y := by
  let _ := G (MerelFD.testObj K)
  intro _ u hU R S hR hS hRS
  let M := MerelFD.testObj K ⟶ X
  let s : Set M := {x | x ≫ geomEval G F R = (0 : M)}
  have hsr : s.encard = ((geomEval G F R).left.finrank y : ENat) :=
    MerelFD.pointRank hX.2.2.1 (geomEval G F R) hR y (0 : M)
  have hf (z : M) : Set.encard {x : M | x ≫ geomEval G F S = z} =
      ((geomEval G F S).left.finrank y : ENat) :=
    MerelFD.pointRank hX.2.2.1 (geomEval G F S) hS y z
  have hb := MerelFD.pointRank hX.2.2.1 (geomEval G F (R * S)) hRS y (0 : M)
  have es : {x : M | x ≫ geomEval G F (R * S) = (0 : M)} =
      (fun x : M => x ≫ geomEval G F S) ⁻¹' s := by
    ext x
    change (x ≫ geomEval G F (R * S) = 0) ↔ ((x ≫ geomEval G F S) ≫ geomEval G F R = 0)
    simp only [geomEval_point G hX F _ u hU, map_mul] <;> rfl
  apply Nat.cast_injective (R := ENat)
  rw [Nat.cast_mul, ← hb, es, encard_preimage_const _ _ _ hf (Set.finite_of_encard_eq_coe hsr), hsr]

theorem geom_torsion_card (hX : MerelFD.IsAV X G) (F : X ⟶ X)
    (hF : FrobLocal.FrobOnPoints F) {g : ℕ} (y : X.left)
    (hpull : MerelFD.HasPullbackData G g F y) (a : ℕ) (ha : a.Coprime (Fintype.card K)) :
    let _ := G (MerelFD.testObj K)
    Nat.card (Stacks.TorsionCount.tors (MerelFD.testObj K ⟶ X) a) = a ^ (2 * g) := by
  let _ := G X
  let _ := G (MerelFD.testObj K)
  let M := MerelFD.testObj K ⟶ X
  let f : X ⟶ X := a • (𝟙 X : X ⟶ X)
  have hfin := MerelFD.mulFiniteEtale G hX a ha
  have hr : f.left.finrank y = a ^ (2 * g) :=
    (MerelFD.degreeOfPullbackData G hX F hF y hpull).1 a ha
  have hx (x : M) : x ≫ f = a • x := by
    change pullAdd G hX x (a • (𝟙 X : X ⟶ X)) = _
    rw [map_nsmul]
    rfl
  let s : Set M := {x | x ≫ f = (0 : M)}
  have E : (↥s) ≃ Stacks.TorsionCount.tors M a := Equiv.subtypeEquivRight fun x => by
    change (x ≫ f = 0) ↔ x ∈ Stacks.TorsionCount.tors M a
    rw [hx, Stacks.TorsionCount.mem_tors]
  have hs : s.encard = (f.left.finrank y : ENat) := MerelFD.pointRank hX.2.2.1 f hfin y (0 : M)
  exact (Nat.card_congr E).symm.trans ((natCard_of_encard_eq s _ hs).trans hr)

theorem geomEval_neg (F : X ⟶ X) (R : ℤ[X]) :
    let _ := G X
    geomEval G F (-R) = -geomEval G F R := by
  let _ := G X
  simp only [geomEval, Polynomial.natDegree_neg, Polynomial.coeff_neg, neg_smul,
    Finset.sum_neg_distrib]

theorem finiteEtale_neg (hX : MerelFD.IsAV X G) (f : X ⟶ X)
    (hf : IsFinite f.left ∧ Etale f.left) :
    let _ := G X
    IsFinite (-f).left ∧ Etale (-f).left := by
  let _ := G X
  let P : MerelFD.Intersection.PointLaw X := ⟨G, hX.2.2.2⟩
  change IsFinite (-f).left ∧ Etale (-f).left
  rw [← MerelFD.Polarization.inversion_apply P f]
  letI : IsFinite f.left := hf.1
  letI : Etale f.left := hf.2
  exact ⟨inferInstance, inferInstance⟩

theorem geomEval_finiteEtale (hX : MerelFD.IsAV X G) (F : X ⟶ X)
    (hF : FrobLocal.FrobOnPoints F) (p : ℕ) [CharP K p] (R : ℤ[X])
    (hR : ¬ (p : ℤ) ∣ R.coeff 0) :
    IsFinite (geomEval G F R).left ∧ Etale (geomEval G F R).left := by
  let _ := G X
  let a := (R.coeff 0).natAbs
  obtain ⟨d, hp, hq⟩ := FiniteField.card K p
  have ha : a.Coprime (Fintype.card K) := by
    rw [hq]
    exact hp.coprime_pow_of_not_dvd (fun hd => hR (Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hd)))
  rcases Int.natAbs_eq (R.coeff 0) with hc | hc
  · exact geomEval_finiteEtale_pos G hX F hF R a hc ha
  · have hn : (-R).coeff 0 = (a : ℤ) := by rw [coeff_neg, hc, neg_neg]
    have hf := finiteEtale_neg G hX (geomEval G F (-R))
      (geomEval_finiteEtale_pos G hX F hF (-R) a hn ha)
    change IsFinite (-geomEval G F (-R)).left ∧ Etale (-geomEval G F (-R)).left at hf
    rw [← geomEval_neg G F (-R), neg_neg] at hf
    exact hf

theorem geomEval_ofFn (F : X ⟶ X) (n : ℕ) (a : Fin (n + 1) → ℤ) :
    let _ := G X
    geomEval G F (Polynomial.ofFn (n + 1) a) =
      ∑ i : Fin (n + 1), a i • (End.of F ^ (i : ℕ)).asHom := by
  let _ := G X
  let R := Polynomial.ofFn (n + 1) a
  have hd : R.natDegree < n + 1 := Polynomial.ofFn_natDegree_lt (Nat.succ_pos n) a
  calc
    _ = ∑ i ∈ Finset.range (n + 1), R.coeff i • (End.of F ^ i).asHom := by
      unfold geomEval
      refine Finset.sum_subset ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_of_lt hd))
      · intro i _ hi
        rw [Finset.mem_range, not_lt] at hi
        rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi), zero_smul]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => R.coeff i • (End.of F ^ i).asHom)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.ofFn_coeff_eq_val_of_lt a i.isLt]

theorem geomEval_C (F : X ⟶ X) (a : ℤ) :
    let _ := G X
    geomEval G F (C a) = a • (𝟙 X : X ⟶ X) := by
  let _ := G X
  simp [geomEval_split, geomTail]

theorem geomEval_line (F : X ⟶ X) (a : ℕ) :
    let _ := G X
    geomEval G F (Polynomial.X - Polynomial.C (a : ℤ)) = -(a • (𝟙 X : X ⟶ X) - F) := by
  let _ := G X
  rw [geomEval_split]
  unfold geomTail
  rw [Polynomial.natDegree_X_sub_C, Finset.sum_range_one]
  simp [Polynomial.coeff_sub, natCast_zsmul, neg_sub] <;> abel

theorem degreeFn_mul_pos (hX : MerelFD.IsAV X G) (F : X ⟶ X)
    (hF : FrobLocal.FrobOnPoints F) (y : X.left) (Dg : (X ⟶ X) → ℚ)
    (hD : ∀ f : X ⟶ X, IsFinite f.left ∧ Etale f.left → Dg f = (f.left.finrank y : ℚ))
    (R S : ℤ[X]) (a b : ℕ) (hRa : R.coeff 0 = (a : ℤ)) (hSb : S.coeff 0 = (b : ℤ))
    (ha : a.Coprime (Fintype.card K)) (hb : b.Coprime (Fintype.card K)) :
    Dg (geomEval G F (R * S)) = Dg (geomEval G F R) * Dg (geomEval G F S) := by
  let _ := G (MerelFD.testObj K)
  obtain ⟨u, hu⟩ := MerelFD.frobActs G hX (End.of F) hF
  have hR := geomEval_finiteEtale_pos G hX F hF R a hRa ha
  have hS := geomEval_finiteEtale_pos G hX F hF S b hSb hb
  have hRS0 : (R * S).coeff 0 = ((a * b : ℕ) : ℤ) := by
    rw [Polynomial.mul_coeff_zero, hRa, hSb, Nat.cast_mul]
  have hRS := geomEval_finiteEtale_pos G hX F hF (R * S) (a * b) hRS0 (ha.mul_left hb)
  rw [hD _ hRS, hD _ hR, hD _ hS, geom_rank_mul G hX F y u hu R S hR hS hRS, Nat.cast_mul]

theorem degreeFn_line (hX : MerelFD.IsAV X G) (F : X ⟶ X)
    (hF : FrobLocal.FrobOnPoints F) (y : X.left) (Dg : (X ⟶ X) → ℚ)
    (hD : ∀ f : X ⟶ X, IsFinite f.left ∧ Etale f.left → Dg f = (f.left.finrank y : ℚ))
    (P : ℤ[X]) :
    let _ := G X
    (∀ f : X ⟶ X, Dg (-f) = Dg f) →
    (∀ a : ℕ, a.Coprime (Fintype.card K) →
      P.eval (a : ℤ) = ((a • (𝟙 X : X ⟶ X) - F).left.finrank y : ℤ)) →
    ∀ a : ℕ, a.Coprime (Fintype.card K) →
      Dg (geomEval G F (Polynomial.X - C (a : ℤ))) = ((P.eval (a : ℤ) : ℤ) : ℚ) := by
  let _ := G X
  intro _ hEven hP a ha
  have hf : IsFinite (a • (𝟙 X : X ⟶ X) - F).left ∧ Etale (a • (𝟙 X : X ⟶ X) - F).left := by
    simpa using MerelFD.mulSubPowFiniteEtale G hX F hF 0 a ha
  rw [geomEval_line, hEven, hD _ hf, hP a ha, Int.cast_natCast]

theorem degreeFn_kernel (hX : MerelFD.IsAV X G) (F : X ⟶ X)
    (hF : FrobLocal.FrobOnPoints F) (y : X.left) (Dg : (X ⟶ X) → ℚ)
    (hD : ∀ f : X ⟶ X, IsFinite f.left ∧ Etale f.left → Dg f = (f.left.finrank y : ℚ))
    (p : ℕ) [CharP K p] :
    let _ := G (MerelFD.testObj K)
    ∀ u : AddMonoid.End (MerelFD.testObj K ⟶ X),
      (∀ (i : ℕ) (x : MerelFD.testObj K ⟶ X), x ≫ (End.of F ^ i).asHom = (u ^ i) x) →
      ∀ R : ℤ[X], ¬ (p : ℤ) ∣ R.coeff 0 →
        (Nat.card (aeval u R).ker : ℚ) = Dg (geomEval G F R) := by
  let _ := G (MerelFD.testObj K)
  intro _ u hU R hR
  have hf := geomEval_finiteEtale G hX F hF p R hR
  rw [kernel_card G hX F y u hU R hf, hD _ hf]

end
end DotTwoFrobeniusKernel

end Src_DotTwoFrobeniusKernelDraft

section Src_DotTwoNeronPort115

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace HenselianLocalRing_of_moduleFinite_of_isLocalRing

universe u v

namespace HensFinAux

open IsLocalRing Polynomial
open scoped Polynomial
open HenselianLocalRing
  (exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite)

theorem main (R : Type u) [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S]
    (f : Polynomial S) (hf : f.Monic) (a₀ : S) (h₁ : f.eval a₀ ∈ maximalIdeal S)
    (h₂ : IsUnit (f.derivative.eval a₀)) : ∃ a : S, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal S := by
  classical
  have : Module.Finite S (AdjoinRoot f) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hf).basis
  have : Module.Finite R (AdjoinRoot f) := Module.Finite.trans S (AdjoinRoot f)
  have hroot : f.eval₂ (residue S) (residue S a₀) = 0 := by
    rw [Polynomial.eval₂_at_apply]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr h₁
  set φ : AdjoinRoot f →+* ResidueField S := AdjoinRoot.lift (residue S) (residue S a₀) hroot with
    hφ
  have hφof : ∀ s : S, φ (AdjoinRoot.of f s) = residue S s := fun s => by
    rw [hφ, AdjoinRoot.lift_of]
  have hφroot : φ (AdjoinRoot.root f) = residue S a₀ := by rw [hφ, AdjoinRoot.lift_root]
  have hφsurj : Function.Surjective φ := fun x => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨AdjoinRoot.of f s, hφof s⟩
  have hm₀max : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφsurj
  set m₀ : MaximalSpectrum (AdjoinRoot f) := ⟨RingHom.ker φ, hm₀max⟩ with hm₀
  obtain ⟨hfin, e, hce, hnot, -, hloc⟩ :=
    exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite
      (R := R) (S := AdjoinRoot f)
  set e₀ : AdjoinRoot f := e m₀ with he₀
  have he₀idem : e₀ * e₀ = e₀ := (hce.idem m₀).eq
  have he₀not : e₀ ∉ RingHom.ker φ := hnot m₀
  have hC₀loc : IsLocalRing (AdjoinRoot f ⧸ Ideal.span {1 - e₀}) := hloc m₀
  set J : Ideal (AdjoinRoot f) := Ideal.span {1 - e₀} with hJ
  set π : AdjoinRoot f →+* AdjoinRoot f ⧸ J := Ideal.Quotient.mk J with hπ
  set ι : S →+* AdjoinRoot f ⧸ J := π.comp (AdjoinRoot.of f) with hι
  set x₀ : AdjoinRoot f ⧸ J := π (AdjoinRoot.root f) with hx₀
  have hιalg : ∀ s : S, ι s = algebraMap S (AdjoinRoot f ⧸ J) s := fun s => rfl
  have h1e : 1 - e₀ ∈ RingHom.ker φ := by
    have hz : e₀ * (1 - e₀) = 0 := by rw [mul_sub, mul_one, he₀idem, sub_self]
    have : e₀ * (1 - e₀) ∈ RingHom.ker φ := by rw [hz]; exact Ideal.zero_mem _
    exact ((hm₀max.isPrime.mem_or_mem this).resolve_left he₀not)
  have hJle : J ≤ RingHom.ker φ := by
    rw [hJ, Ideal.span_le, Set.singleton_subset_iff]; exact h1e
  set φ₀ : AdjoinRoot f ⧸ J →+* ResidueField S := Ideal.Quotient.lift J φ (fun c hc =>
    RingHom.mem_ker.mp (hJle hc)) with hφ₀
  have hφ₀π : ∀ c, φ₀ (π c) = φ c := fun c => by rw [hφ₀, hπ, Ideal.Quotient.lift_mk]
  have hunit : ∀ c : AdjoinRoot f, c ∉ RingHom.ker φ → IsUnit (π c) := by
    intro c hc
    by_contra hnu
    have hmem : π c ∈ maximalIdeal (AdjoinRoot f ⧸ J) := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hφ₀surj : Function.Surjective φ₀ := fun x => by
      obtain ⟨c, rfl⟩ := hφsurj x; exact ⟨π c, hφ₀π c⟩
    have hker : RingHom.ker φ₀ = maximalIdeal (AdjoinRoot f ⧸ J) :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ₀ hφ₀surj)
    rw [← hker, RingHom.mem_ker, hφ₀π] at hmem
    exact hc hmem
  set q : Polynomial S := f /ₘ (Polynomial.X - Polynomial.C a₀) with hq
  have hfq : f = Polynomial.C (f.eval a₀) + (Polynomial.X - Polynomial.C a₀) * q := by
    have := Polynomial.modByMonic_add_div f (Polynomial.X - Polynomial.C a₀)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
    exact this.symm
  have hqa₀ : q.eval a₀ = f.derivative.eval a₀ := by
    have hd : f.derivative = q + (Polynomial.X - Polynomial.C a₀) * q.derivative := by
      conv_lhs => rw [hfq]
      rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          one_mul]
    rw [hd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero]
  have hqunit : IsUnit (π (AdjoinRoot.mk f q)) := by
    apply hunit
    intro hmem
    rw [RingHom.mem_ker, hφ, AdjoinRoot.lift_mk, Polynomial.eval₂_at_apply, hqa₀,
      IsLocalRing.residue_eq_zero_iff] at hmem
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem h₂
  have hfx₀ : ι (f.eval a₀) + (x₀ - ι a₀) * π (AdjoinRoot.mk f q) = 0 := by
    have h0 : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
    have : AdjoinRoot.mk f f = AdjoinRoot.of f (f.eval a₀) + (AdjoinRoot.root f - AdjoinRoot.of f
      a₀) * AdjoinRoot.mk f q := by
      have h' : AdjoinRoot.mk f (Polynomial.C (f.eval a₀) + (Polynomial.X - Polynomial.C a₀) * q) =
          AdjoinRoot.of f (f.eval a₀) + (AdjoinRoot.root f - AdjoinRoot.of f a₀) * AdjoinRoot.mk f
            q := by
        rw [map_add, map_mul, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      rwa [← hfq] at h'
    rw [h0] at this
    have := congrArg π this.symm
    rwa [map_zero, map_add, map_mul, map_sub] at this
  obtain ⟨u, hu⟩ := hqunit
  have hx₀a₀ : x₀ - ι a₀ = ι (f.eval a₀) * (-(↑u⁻¹ : AdjoinRoot f ⧸ J)) := by
    have : (x₀ - ι a₀) * ↑u = -ι (f.eval a₀) := by
      rw [hu]; exact eq_neg_of_add_eq_zero_right hfx₀ |> fun h =>
        by rw [add_comm] at hfx₀; exact eq_neg_of_add_eq_zero_left hfx₀
    calc x₀ - ι a₀ = (x₀ - ι a₀) * ↑u * ↑u⁻¹ := by rw [Units.mul_inv_cancel_right]
      _ = ι (f.eval a₀) * (-(↑u⁻¹ : AdjoinRoot f ⧸ J)) := by rw [this]; ring
  have : Module.Finite S (AdjoinRoot f ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ S J).toLinearMap (Ideal.Quotient.mkₐ_surjective
      S J)
  have hsurj : Function.Surjective ι := by
    set N : Submodule S (AdjoinRoot f ⧸ J) := LinearMap.range (Algebra.linearMap S (AdjoinRoot f ⧸
      J)) with hN
    have key : (⊤ : Submodule S (AdjoinRoot f ⧸ J)) ≤ N ⊔ (maximalIdeal S) • ⊤ := by
      rintro c -
      obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c'
      obtain ⟨h, hh⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a₀) (p := p)
      have hdec : (Ideal.Quotient.mk J) (AdjoinRoot.mk f p) =
          ι (p.eval a₀) + ι (f.eval a₀) * (-(↑u⁻¹ : AdjoinRoot f ⧸ J) * π (AdjoinRoot.mk f h)) := by
        have : AdjoinRoot.mk f p = AdjoinRoot.of f (p.eval a₀) + (AdjoinRoot.root f - AdjoinRoot.of
          f a₀) * AdjoinRoot.mk f h := by
          have hp : p = Polynomial.C (p.eval a₀) + (Polynomial.X - Polynomial.C a₀) * h := by rw [← hh]; ring
          conv_lhs => rw [hp]
          rw [map_add, map_mul, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
        rw [show (Ideal.Quotient.mk J) (AdjoinRoot.mk f p) = π (AdjoinRoot.mk f p) from rfl, this,
          map_add, map_mul, map_sub]
        change ι (p.eval a₀) + (x₀ - ι a₀) * π (AdjoinRoot.mk f h) = _
        rw [hx₀a₀]; ring
      rw [hdec]
      refine Submodule.add_mem_sup ⟨p.eval a₀, rfl⟩ ?_
      rw [hιalg, Algebra.algebraMap_eq_smul_one, smul_mul_assoc]
      exact Submodule.smul_mem_smul h₁ Submodule.mem_top
    have hle := Submodule.le_of_le_smul_of_le_jacobson (N := N) (N' := ⊤) Module.Finite.fg_top
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge key
    intro c
    obtain ⟨s, hs⟩ := hle (Submodule.mem_top : c ∈ ⊤)
    exact ⟨s, hs⟩
  have hinj : Function.Injective ι := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro s hs
    have hsJ : AdjoinRoot.of f s ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hs
    have hse : s • e₀ = 0 := by
      rw [hJ, Ideal.mem_span_singleton'] at hsJ
      obtain ⟨c, hc⟩ := hsJ
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, ← hc, mul_assoc, sub_mul, one_mul, he₀idem,
        sub_self, mul_zero]
    set B := (AdjoinRoot.powerBasis' hf).basis with hB
    have hcoord : ∀ i, s * B.repr e₀ i = 0 := fun i => by
      have := congrArg (fun v => B.repr v i) hse
      simp only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply,
        smul_eq_mul] at this
      exact this
    have hex : ∃ i, B.repr e₀ i ∉ maximalIdeal S := by
      by_contra hall
      push Not at hall
      apply he₀not
      rw [← B.sum_repr e₀]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def]
      refine Ideal.mul_mem_right _ _ ?_
      rw [RingHom.mem_ker, AdjoinRoot.algebraMap_eq, hφof, IsLocalRing.residue_eq_zero_iff]
      exact hall i
    obtain ⟨i, hi⟩ := hex
    have hu' : IsUnit (B.repr e₀ i) := by
      by_contra hnu; exact hi ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    exact (hu'.mul_right_eq_zero.mp (by rw [mul_comm]; exact hcoord i))
  obtain ⟨a, ha⟩ := hsurj x₀
  refine ⟨a, ?_, ?_⟩
  · change f.eval a = 0
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_at_apply, ha, hx₀, hι, ← Polynomial.hom_eval₂,
      AdjoinRoot.eval₂_root,
      map_zero]
  · obtain ⟨t, ht⟩ := hsurj (-(↑u⁻¹ : AdjoinRoot f ⧸ J))
    have : ι (a - a₀ - f.eval a₀ * t) = 0 := by
      rw [map_sub, map_sub, map_mul, ha, ht, ← hx₀a₀, sub_self]
    have h0 : a - a₀ - f.eval a₀ * t = 0 := hinj (this.trans (map_zero ι).symm)
    rw [sub_eq_zero] at h0
    rw [h0]
    exact Ideal.mul_mem_right _ _ h₁

end HensFinAux

end HenselianLocalRing_of_moduleFinite_of_isLocalRing
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HenselianLocalRing_of_moduleFinite_of_isLocalRing
universe u v
open HensFinAux in

theorem HenselianLocalRing.of_moduleFinite_of_isLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S] :
    HenselianLocalRing S := by
  exact { is_henselian := fun f hf a₀ h₁ h₂ => HensFinAux.main R f hf a₀ h₁ h₂ }
end
end ProofImplementation

end Src_DotTwoNeronPort115

section Src_DotTwoNeronPort209

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Opposite TopologicalSpace

structure Scheme.OrderedAffineCover (V : Scheme.{u}) where

  ι : Type u

  [instFintype : Fintype ι]

  [instLinearOrder : LinearOrder ι]

  U : ι → V.Opens

  isAffineOpen : ∀ i, IsAffineOpen (U i)

  iSup_eq_top : ⨆ i, U i = ⊤

instance Scheme.OrderedAffineCover.instFintype_inst {V : Scheme.{u}} (K : V.OrderedAffineCover) :
    Fintype K.ι := K.instFintype

instance Scheme.OrderedAffineCover.instLinearOrder_inst {V : Scheme.{u}} (K : V.OrderedAffineCover) :
    LinearOrder K.ι := K.instLinearOrder

namespace Scheme.OrderedAffineCover

def ofCompact (X : Scheme.{u}) [CompactSpace X] : X.OrderedAffineCover :=
  let 𝒰 := X.affineCover.finiteSubcover
  { ι := 𝒰.I₀
    instFintype := inferInstance
    instLinearOrder := LinearOrder.lift' (Fintype.equivFin 𝒰.I₀) (Fintype.equivFin 𝒰.I₀).injective
    U := fun i => (𝒰.f i).opensRange
    isAffineOpen := fun i => isAffineOpen_opensRange (𝒰.f i)
    iSup_eq_top := 𝒰.iSup_opensRange }

variable {V : Scheme.{u}} (K : V.OrderedAffineCover)

def Idx (i : ℕ) : Type u := {s : Fin (i + 1) → K.ι // StrictMono s}

instance instFintypeIdx (i : ℕ) : Fintype (K.Idx i) := Subtype.fintype _

instance instDecidableEqIdx (i : ℕ) : DecidableEq (K.Idx i) := Classical.decEq _

def inter {i : ℕ} (s : K.Idx i) : V.Opens := ⨅ j, K.U (s.1 j)

def face {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) : K.Idx i :=
  ⟨s.1 ∘ Fin.succAbove j, s.2.comp (Fin.strictMono_succAbove j)⟩

theorem face_val {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) :
    (K.face s j).1 = s.1 ∘ Fin.succAbove j :=
  rfl

theorem inter_le {i : ℕ} (s : K.Idx i) (j : Fin (i + 1)) : K.inter s ≤ K.U (s.1 j) := iInf_le _ j

theorem inter_le_inter_face {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) :
    K.inter s ≤ K.inter (K.face s j) :=
  le_iInf fun k => iInf_le _ (j.succAbove k)

variable (V) in

def ofAffine [IsAffine V] : V.OrderedAffineCover where
  ι := PUnit.{u + 1}
  U _ := ⊤
  isAffineOpen _ := isAffineOpen_top V
  iSup_eq_top := iSup_const

theorem ofAffine_U [IsAffine V] (i : PUnit.{u + 1}) : (ofAffine V).U i = ⊤ := rfl

end Scheme.OrderedAffineCover

namespace Scheme.TwoAffineOpenCover

variable {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)

def toOrderedAffineCover : X.OrderedAffineCover where
  ι := ULift.{u} (Fin 2)
  instLinearOrder := LinearOrder.lift' ULift.down ULift.down_injective
  U i := ![𝒱.U0, 𝒱.U1] i.down
  isAffineOpen i := by
    rcases i with ⟨i⟩
    fin_cases i
    · exact 𝒱.isAffineOpen_U0
    · exact 𝒱.isAffineOpen_U1
  iSup_eq_top := by
    rw [eq_top_iff, ← 𝒱.sup_eq_top]
    exact sup_le (le_iSup (fun i : ULift.{u} (Fin 2) => ![𝒱.U0, 𝒱.U1] i.down) ⟨0⟩)
      (le_iSup (fun i : ULift.{u} (Fin 2) => ![𝒱.U0, 𝒱.U1] i.down) ⟨1⟩)

theorem toOrderedAffineCover_ι : 𝒱.toOrderedAffineCover.ι = ULift.{u} (Fin 2) := rfl
theorem toOrderedAffineCover_U_zero : 𝒱.toOrderedAffineCover.U ⟨0⟩ = 𝒱.U0 := rfl
theorem toOrderedAffineCover_U_one : 𝒱.toOrderedAffineCover.U ⟨1⟩ = 𝒱.U1 := rfl
theorem toOrderedAffineCover_U (i : ULift.{u} (Fin 2)) :
    𝒱.toOrderedAffineCover.U i = ![𝒱.U0, 𝒱.U1] i.down := rfl

end Scheme.TwoAffineOpenCover

structure OModulePresheaf {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) where

  obj : V.Opens → Type u

  [addCommGroup : ∀ U, AddCommGroup (obj U)]

  [module : ∀ U, Module R (obj U)]

  [moduleSections : ∀ U, Module Γ(V, U) (obj U)]

  [isScalarTower : ∀ U, letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
    IsScalarTower R Γ(V, U) (obj U)]

  res : ∀ {U U' : V.Opens}, U ≤ U' → obj U' →ₗ[R] obj U

  res_smul : ∀ {U U' : V.Opens} (h : U ≤ U') (a : Γ(V, U')) (x : obj U'),
    res h (a • x) = (V.presheaf.map (homOfLE h).op).hom a • res h x

  res_refl : ∀ U, res (le_refl U) = LinearMap.id

  res_comp : ∀ {U U' U'' : V.Opens} (h : U ≤ U') (h' : U' ≤ U''), res (h.trans h') = res h ∘ₗ res h'

instance OModulePresheaf.addCommGroup_inst {R : Type u} [CommRing R] {V : Scheme.{u}}
    {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π) (U : V.Opens) : AddCommGroup (F.obj U) :=
  F.addCommGroup U

instance OModulePresheaf.module_inst {R : Type u} [CommRing R] {V : Scheme.{u}}
    {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π) (U : V.Opens) : Module R (F.obj U) :=
  F.module U

instance OModulePresheaf.moduleSections_inst {R : Type u} [CommRing R] {V : Scheme.{u}}
    {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π) (U : V.Opens) : Module Γ(V, U) (F.obj U) :=
  F.moduleSections U

instance OModulePresheaf.isScalarTower_inst {R : Type u} [CommRing R] {V : Scheme.{u}}
    {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π) (U : V.Opens) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
    IsScalarTower R Γ(V, U) (F.obj U) :=
  F.isScalarTower U

namespace OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (K : V.OrderedAffineCover)

theorem res_refl_apply (U : V.Opens) (x : F.obj U) : F.res (le_refl U) x = x := by
  rw [F.res_refl]; rfl

theorem res_res {U U' U'' : V.Opens} (h : U ≤ U') (h' : U' ≤ U'') (x : F.obj U'') :
    F.res h (F.res h' x) = F.res (h.trans h') x := by
  rw [F.res_comp h h']; rfl

abbrev cochain (i : ℕ) : Type u := ∀ s : K.Idx i, F.obj (K.inter s)

def d (i : ℕ) : F.cochain K i →ₗ[R] F.cochain K (i + 1) :=
  LinearMap.pi fun s => ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((F.res (K.inter_le_inter_face s j)).comp (LinearMap.proj (K.face s j)))

theorem d_apply (i : ℕ) (c : F.cochain K i) (s : K.Idx (i + 1)) :
    F.d K i c s = ∑ j : Fin (i + 2),
      ((-1 : ℤ) ^ (j : ℕ)) • F.res (K.inter_le_inter_face s j) (c (K.face s j)) := by
  simp only [d, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

abbrev H0 : Submodule R (F.cochain K 0) := LinearMap.ker (F.d K 0)

abbrev HSucc (i : ℕ) : Type u :=
  LinearMap.ker (F.d K (i + 1)) ⧸
    (LinearMap.range (F.d K i)).comap (LinearMap.ker (F.d K (i + 1))).subtype

def CechFinite : Prop := Module.Finite R (F.H0 K) ∧ ∀ i, Module.Finite R (F.HSucc K i)

theorem cechFinite_iff :
    F.CechFinite K ↔ Module.Finite R (F.H0 K) ∧ ∀ i, Module.Finite R (F.HSucc K i) :=
  Iff.rfl

def IsCoherent : Prop := ∀ U : V.affineOpens, Module.Finite Γ(V, U.1) (F.obj U.1)

theorem isCoherent_iff :
    F.IsCoherent ↔ ∀ U : V.affineOpens, Module.Finite Γ(V, U.1) (F.obj U.1) := Iff.rfl

def IsQuasicoherent : Prop :=
  ∀ (U : V.affineOpens) (f : Γ(V, U.1)),
    (∀ x : F.obj (V.basicOpen f), ∃ (n : ℕ) (y : F.obj U.1),
        F.res (V.basicOpen_le f) y =
          (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n) • x)
      ∧ (∀ y : F.obj U.1, F.res (V.basicOpen_le f) y = 0 → ∃ n : ℕ, (f ^ n : Γ(V, U.1)) • y = 0)

theorem isQuasicoherent_iff : F.IsQuasicoherent ↔
    ∀ (U : V.affineOpens) (f : Γ(V, U.1)),
      (∀ x : F.obj (V.basicOpen f), ∃ (n : ℕ) (y : F.obj U.1),
          F.res (V.basicOpen_le f) y =
            (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n) • x)
        ∧ (∀ y : F.obj U.1, F.res (V.basicOpen_le f) y = 0 →
          ∃ n : ℕ, (f ^ n : Γ(V, U.1)) • y = 0) :=
  Iff.rfl

def SupportedIn (Y : Closeds V) : Prop :=
  ∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Y = ∅ → Subsingleton (F.obj U)

theorem supportedIn_iff (Y : Closeds V) :
    F.SupportedIn Y ↔
      ∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Y = ∅ → Subsingleton (F.obj U) :=
  Iff.rfl

variable (π) in

def unit : OModulePresheaf π where
  obj U := Γ(V, U)
  addCommGroup _ := inferInstance
  module U := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule
  moduleSections _ := Semiring.toModule
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    exact IsScalarTower.right
  res {U U'} h :=
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U'
    (Scheme.TwoAffineOpenCover.restrictAlgHom π h).toLinearMap
  res_smul h a x := by
    change (V.presheaf.map (homOfLE h).op).hom (a * x)
      = (V.presheaf.map (homOfLE h).op).hom a * (V.presheaf.map (homOfLE h).op).hom x
    exact map_mul _ a x
  res_refl U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    refine LinearMap.ext fun x => ?_
    change (V.presheaf.map (homOfLE (le_refl U)).op).hom x = x
    rw [Subsingleton.elim (homOfLE (le_refl U)).op (𝟙 (op U)), V.presheaf.map_id]; rfl
  res_comp {U U' U''} h h' := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U''
    refine LinearMap.ext fun x => ?_
    change (V.presheaf.map (homOfLE (h.trans h')).op).hom x
      = (V.presheaf.map (homOfLE h).op).hom ((V.presheaf.map (homOfLE h').op).hom x)
    rw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]; rfl

theorem unit_obj (U : V.Opens) : (unit π).obj U = Γ(V, U) := rfl

theorem unit_res_apply {U U' : V.Opens} (h : U ≤ U') (x : Γ(V, U')) :
    (unit π).res h (show (unit π).obj U' from x) = (V.presheaf.map (homOfLE h).op).hom x :=
  rfl

theorem unit_smul (U : V.Opens) (a x : Γ(V, U)) :
    a • (show (unit π).obj U from x) = (show (unit π).obj U from a * x) := rfl

theorem unit_algebraMap_smul (U : V.Opens) (r : R) (x : Γ(V, U)) :
    r • (show (unit π).obj U from x)
      = (show (unit π).obj U from (Scheme.TwoAffineOpenCover.algebraOfHom π U).algebraMap r * x) :=
  rfl

section TwoChart

variable (𝒱 : V.TwoAffineOpenCover)

def twoChartSections : TwoChartCech.Sections (𝒱.cover π) :=
  letI : Module (𝒱.cover π).A0 (F.obj 𝒱.U0) := inferInstanceAs (Module Γ(V, 𝒱.U0) (F.obj 𝒱.U0))
  letI : Module (𝒱.cover π).A1 (F.obj 𝒱.U1) := inferInstanceAs (Module Γ(V, 𝒱.U1) (F.obj 𝒱.U1))
  letI : Module (𝒱.cover π).A01 (F.obj (𝒱.U0 ⊓ 𝒱.U1)) :=
    inferInstanceAs (Module Γ(V, 𝒱.U0 ⊓ 𝒱.U1) (F.obj (𝒱.U0 ⊓ 𝒱.U1)))
  haveI : IsScalarTower R (𝒱.cover π).A0 (F.obj 𝒱.U0) := F.isScalarTower 𝒱.U0
  haveI : IsScalarTower R (𝒱.cover π).A1 (F.obj 𝒱.U1) := F.isScalarTower 𝒱.U1
  haveI : IsScalarTower R (𝒱.cover π).A01 (F.obj (𝒱.U0 ⊓ 𝒱.U1)) := F.isScalarTower (𝒱.U0 ⊓ 𝒱.U1)
  { M0 := F.obj 𝒱.U0
    M1 := F.obj 𝒱.U1
    M01 := F.obj (𝒱.U0 ⊓ 𝒱.U1)
    r0 := F.res inf_le_left
    r1 := F.res inf_le_right
    r0_smul := fun a m => F.res_smul inf_le_left a m
    r1_smul := fun a m => F.res_smul inf_le_right a m }

theorem twoChartSections_M0 : (F.twoChartSections 𝒱).M0 = F.obj 𝒱.U0 := rfl
theorem twoChartSections_M1 : (F.twoChartSections 𝒱).M1 = F.obj 𝒱.U1 := rfl
theorem twoChartSections_M01 : (F.twoChartSections 𝒱).M01 = F.obj (𝒱.U0 ⊓ 𝒱.U1) := rfl
theorem twoChartSections_r0_apply (x : F.obj 𝒱.U0) :
    (F.twoChartSections 𝒱).r0 (show (F.twoChartSections 𝒱).M0 from x) = F.res inf_le_left x := rfl
theorem twoChartSections_r1_apply (x : F.obj 𝒱.U1) :
    (F.twoChartSections 𝒱).r1 (show (F.twoChartSections 𝒱).M1 from x) = F.res inf_le_right x := rfl

end TwoChart

end OModulePresheaf

end AlgebraicGeometry

end

end Src_DotTwoNeronPort209

section Src_DotTwoNeronPort246

section ProofImplementation

open ProjSpaceCech
open ProjSpaceCech.GradedModule
open scoped ProjSpaceCech.GradedModule
open ProjSpaceCech.GradedModule.Presentation
open scoped ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation
namespace AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_Presentation_ker_isFG

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech

section KerFG

variable {R : Type u} [CommRing R] {n : ℕ} {D : GradedModule R n}
variable (σ : GradedModule.Presentation D)


namespace GradedModule
end GradedModule
scoped instance GradedModule.F_module : Module (MvPolynomial (Fin (n + 1)) R) σ.F.M :=
  inferInstanceAs (Module (MvPolynomial (Fin (n + 1)) R) (σ.J → (MvPolynomial (Fin (n + 1)) R)))

scoped instance GradedModule.F_scalarTower : IsScalarTower R (MvPolynomial (Fin (n + 1)) R) σ.F.M :=
  inferInstanceAs (IsScalarTower R (MvPolynomial (Fin (n + 1)) R) (σ.J → (MvPolynomial (Fin (n + 1)) R)))

scoped instance GradedModule.FD_module (d : ℤ) : Module (MvPolynomial (Fin (n + 1)) R) (GradedModule.FD R n d).M :=
  inferInstanceAs (Module (MvPolynomial (Fin (n + 1)) R) (MvPolynomial (Fin (n + 1)) R))

scoped instance GradedModule.ker_module : Module (MvPolynomial (Fin (n + 1)) R) σ.ker.M :=
  GradedModule.F_module σ

theorem GradedModule.F_xMul_eq_smul (j : Fin (n + 1)) (m : σ.F.M) :
    σ.F.xMul j m = (X j : (MvPolynomial (Fin (n + 1)) R)) • m := by
  funext k; rfl


abbrev GradedModule.Kgr : Submodule R σ.F.M :=
  ⨆ d : ℤ, σ.F.grade d ⊓ σ.K

theorem GradedModule.Kgr_xMul_stable (j : Fin (n + 1)) :
    ∀ m ∈ GradedModule.Kgr σ, σ.F.xMul j m ∈ GradedModule.Kgr σ := by
  have hmap : (GradedModule.Kgr σ).map (σ.F.xMul j) ≤ GradedModule.Kgr σ := by
    rw [GradedModule.Kgr, Submodule.map_iSup]
    refine iSup_le fun d => le_trans ?_ (le_iSup _ (d + 1))
    rintro _ ⟨m, ⟨hg, hK⟩, rfl⟩
    exact ⟨σ.F.xMul_mem_grade j d m hg, GradedModule.Presentation.K_xMul_stable σ j m hK⟩
  intro m hm; exact hmap ⟨m, hm, rfl⟩


def GradedModule.KgrS : Submodule (MvPolynomial (Fin (n + 1)) R) σ.F.M where
  carrier := GradedModule.Kgr σ; add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' := fun p m hm => by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have : (C r : (MvPolynomial (Fin (n + 1)) R)) • m = r • m := by
        funext k; exact MvPolynomial.C_mul'
      rw [this]; exact Submodule.smul_mem _ r hm
    | add p q hp hq =>
      rw [add_smul]; exact Submodule.add_mem _ hp hq
    | mul_X p j hp =>
      rw [mul_comm, mul_smul, ← GradedModule.F_xMul_eq_smul σ j]
      exact GradedModule.Kgr_xMul_stable σ j _ hp

theorem GradedModule.mem_F_grade (d : ℤ) (m : σ.F.M) :
    m ∈ σ.F.grade d ↔ ∀ k, m k ∈ GradedModule.freeGrade R n (d + σ.d₀ k) := by
  exact ⟨fun h k => h k (Set.mem_univ k), fun h k _ => h k⟩

theorem GradedModule.K_smul_stable (c : (MvPolynomial (Fin (n + 1)) R)) : ∀ m ∈ σ.K, c • m ∈ σ.K := by
  intro m hm
  induction c using MvPolynomial.induction_on with
  | C r =>
    have : (C r : (MvPolynomial (Fin (n + 1)) R)) • m = r • m := funext fun k => MvPolynomial.C_mul'
    rw [this]; exact Submodule.smul_mem _ r hm
  | add p q hp hq => rw [add_smul]; exact Submodule.add_mem _ hp hq
  | mul_X p j hp =>
    rw [mul_comm, mul_smul, ← GradedModule.F_xMul_eq_smul σ j]
    exact GradedModule.Presentation.K_xMul_stable σ j _ hp

theorem GradedModule.freeGrade_smul_mem_grade {a e : ℤ} {c : (MvPolynomial (Fin (n + 1)) R)}
    (hc : c ∈ GradedModule.freeGrade R n a) {m : σ.F.M} (hm : m ∈ σ.F.grade e) :
    c • m ∈ σ.F.grade (e + a) := by
  rcases le_or_gt 0 a with ha | ha
  · rw [GradedModule.freeGrade_of_nonneg R n ha, mem_homogeneousSubmodule] at hc
    rw [GradedModule.mem_F_grade]
    intro k
    have hmk := (GradedModule.mem_F_grade σ e m).mp hm k
    have hsmul : (c • m) k = c • m k := rfl
    rcases le_or_gt 0 (e + σ.d₀ k) with he | he
    · rw [GradedModule.freeGrade_of_nonneg R n he] at hmk
      have hmk' : (m k).IsHomogeneous (e + σ.d₀ k).toNat := hmk
      rw [GradedModule.freeGrade_of_nonneg R n (by linarith : (0:ℤ) ≤ e + a + σ.d₀ k)]
      have hgoal : (c • m k).IsHomogeneous (a.toNat + (e + σ.d₀ k).toNat) := hc.mul hmk'
      rw [show (e + a + σ.d₀ k).toNat = a.toNat + (e + σ.d₀ k).toNat from by omega]
      exact hsmul ▸ hgoal
    · have hmk0 : m k = (0 : (GradedModule.FD R n (σ.d₀ k)).M) := by
        have hbot : GradedModule.freeGrade R n (e + σ.d₀ k) = ⊥ := by
          simp [GradedModule.freeGrade, not_le.mpr he]
        exact (hbot ▸ hmk : m k ∈ (⊥ : Submodule R (MvPolynomial (Fin (n + 1)) R)))
      rw [hsmul, hmk0, smul_zero]; exact Submodule.zero_mem _
  · simp only [GradedModule.freeGrade, not_le.mpr ha, ite_false, Submodule.mem_bot] at hc
    rw [hc, zero_smul]; exact Submodule.zero_mem _


def GradedModule.FProj (d : ℤ) : σ.F.M →ₗ[R] σ.F.M where
  toFun m k := if 0 ≤ d + σ.d₀ k then
    (homogeneousComponent (d + σ.d₀ k).toNat (m k) :
      (GradedModule.FD R n (σ.d₀ k)).M) else 0
  map_add' m₁ m₂ := funext fun k => by
    by_cases h : 0 ≤ d + σ.d₀ k
    · exact (ite_eq_left h).trans ((map_add _ _ _).trans
        (congrArg₂ (· + ·) (ite_eq_left h).symm (ite_eq_left h).symm))
    · exact (ite_eq_right h).trans
        ((zero_add 0).symm.trans (congrArg₂ (· + ·) (ite_eq_right h).symm (ite_eq_right h).symm))
  map_smul' r m := funext fun k => by
    by_cases h : 0 ≤ d + σ.d₀ k
    · exact (ite_eq_left h).trans ((map_smul _ _ _).trans (congrArg (r • ·) (ite_eq_left h).symm))
    · exact (ite_eq_right h).trans ((smul_zero r).symm.trans (congrArg (r • ·) (ite_eq_right
      h).symm))

theorem GradedModule.FProj_apply (d : ℤ) (m : σ.F.M) (k : σ.J) :
    GradedModule.FProj σ d m k
      = if 0 ≤ d + σ.d₀ k then
          (homogeneousComponent (d + σ.d₀ k).toNat (m k) :
            (GradedModule.FD R n (σ.d₀ k)).M) else 0 := by
  rfl

theorem GradedModule.FProj_apply_of_mem_grade (d e : ℤ) {m : σ.F.M}
    (hm : m ∈ σ.F.grade e) :
    GradedModule.FProj σ d m = if d = e then m else 0 := by
  funext k
  rw [GradedModule.FProj_apply]
  have hmk := (GradedModule.mem_F_grade σ e m).mp hm k
  by_cases hd : 0 ≤ d + σ.d₀ k
  · rw [ite_eq_left hd]
    by_cases he : 0 ≤ e + σ.d₀ k
    · rw [GradedModule.freeGrade_of_nonneg R n he] at hmk
      rw [homogeneousComponent_of_mem hmk]
      by_cases hde : d = e
      · erw [ite_eq_left (show (d + σ.d₀ k).toNat = (e + σ.d₀ k).toNat from
        by omega), ite_eq_left hde]
      · erw [ite_eq_right (show (d + σ.d₀ k).toNat ≠ (e + σ.d₀ k).toNat from fun h => hde (
        by omega)),
          ite_eq_right hde]; rfl
    · have hmk0 : m k = 0 := by
        simp only [GradedModule.freeGrade, he, ite_false] at hmk
        exact hmk
      rw [hmk0, ite_eq_right (show d ≠ e from fun h => he (h ▸ hd))]
      exact map_zero _
  · rw [ite_eq_right hd]
    by_cases hde : d = e
    · subst hde
      have hmk0 : m k = 0 := by
        simp only [GradedModule.freeGrade, hd, ite_false] at hmk
        exact hmk
      rw [ite_eq_left rfl]; exact hmk0.symm
    · rw [ite_eq_right hde]; rfl

namespace GradedModule
namespace Presentation
end Presentation
end GradedModule
theorem GradedModule.Presentation.ker_isFG' [IsNoetherianRing R] : GradedModule.IsFG σ.ker := by
  classical
  have : IsNoetherianRing (MvPolynomial (Fin (n + 1)) R) := MvPolynomial.isNoetherianRing
  have : IsNoetherian (MvPolynomial (Fin (n + 1)) R) σ.F.M := inferInstanceAs (IsNoetherian (MvPolynomial (Fin (n + 1)) R) (σ.J → (MvPolynomial (Fin (n + 1)) R)))
  obtain ⟨N, gen, hgen⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp
      (IsNoetherian.noetherian (GradedModule.KgrS σ))
  have hdec : ∀ i : Fin N, ∃ p : ℤ →₀ σ.F.M,
      (∀ d, p d ∈ σ.F.grade d ⊓ σ.K) ∧ (p.sum fun _ x => x) = gen i := by
    intro i
    have hgm : gen i ∈ GradedModule.Kgr σ :=
      (hgen ▸ Submodule.subset_span (Set.mem_range_self i) :
        gen i ∈ (GradedModule.KgrS σ : Set σ.F.M))
    obtain ⟨p, hp, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hgm
    refine ⟨p, fun d => ?_, hsum⟩
    by_cases hd : d ∈ p.support
    · exact hp d
    · rw [Finsupp.notMem_support_iff.mp hd]; exact Submodule.zero_mem _
  choose pc hpc_mem hpc_sum using hdec
  let T : Type := Σ i : Fin N, (pc i).support
  let de : T → ℤ := fun t => (t.2 : ℤ)
  let pv : T → σ.F.M := fun t => pc t.1 t.2
  have hpv : ∀ t, pv t ∈ σ.F.grade (de t) ⊓ σ.K := fun t => hpc_mem t.1 (de t)
  have hgen_eq : ∀ i : Fin N, gen i = ∑ d ∈ (pc i).support, pc i d := fun i =>
    (hpc_sum i).symm.trans (Finsupp.sum_of_support_subset _ subset_rfl _ fun _ _ => rfl)
  let toS : (GradedModule.pi fun k => GradedModule.FD R n (-de k)).M → (T → (MvPolynomial (Fin (n + 1)) R)) :=
    fun f => f
  let homL : (GradedModule.pi fun k => GradedModule.FD R n (-de k)).M →ₗ[R] σ.F.M :=
    { toFun := fun f => ∑ t : T, toS f t • pv t
      map_add' := fun f g => by
        have h : ∀ t, toS (f + g) t = toS f t + toS g t := fun t => rfl
        simp only [h, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        have h : ∀ t, toS (r • f) t = r • toS f t := fun t => rfl
        simp only [h, smul_assoc, ← Finset.smul_sum, RingHom.id_apply] }
  refine ⟨{
    J := T
    fJ := inferInstance
    d₀ := fun t => -de t
    hom := {
      toLinearMap := homL
      mem_grade := ?_
      xMul_comm := ?_ }
    surj := ?_ }⟩
  · intro d f hf
    change (∑ t : T, toS f t • pv t) ∈ σ.ker.grade d
    refine Submodule.sum_mem _ fun t _ => ?_
    have hft : toS f t ∈ GradedModule.freeGrade R n (d - de t) := by
      have := hf t (Set.mem_univ t)
      simp only at this
      exact this
    refine ⟨?_, GradedModule.K_smul_stable σ _ _ (hpv t).2⟩
    have := GradedModule.freeGrade_smul_mem_grade σ hft (hpv t).1
    simp only [show de t + (d - de t) = d from by ring] at this
    exact this
  · intro j
    refine LinearMap.ext fun f => ?_
    have hxm : ∀ t, toS ((GradedModule.pi
        fun k => GradedModule.FD R n (-de k)).xMul j f) t = (X j : (MvPolynomial (Fin (n + 1)) R)) * toS f t :=
      fun t => rfl
    change (∑ t : T, toS (_) t • pv t) = σ.F.xMul j (∑ t : T, toS f t • pv t)
    simp only [hxm, GradedModule.F_xMul_eq_smul σ j, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_smul (X j) (toS f t) (pv t)
  · intro d m hm
    have hmS : m ∈ Submodule.span (MvPolynomial (Fin (n + 1)) R) (Set.range gen) :=
      hgen ▸ (le_iSup (fun e => σ.F.grade e ⊓ σ.K) d hm :
        m ∈ (GradedModule.KgrS σ : Set σ.F.M))
    obtain ⟨c, hc_eq⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (R := (MvPolynomial (Fin (n + 1)) R)) (M := σ.F.M) (v := gen)).mp hmS
    have hmT : m = ∑ t : T, c t.1 • pv t := by
      have hsig : (∑ t : T, c t.1 • pv t : σ.F.M)
          = ∑ i : Fin N, ∑ e ∈ (pc i).support, c i • pc i e := by
        have hT : (Finset.univ : Finset T)
            = (Finset.univ : Finset (Fin N)).sigma (fun _ => Finset.univ) :=
          Finset.univ_sigma_univ.symm
        rw [hT, Finset.sum_sigma]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_attach (pc i).support (fun e => c i • pc i e)
      rw [hsig, ← hc_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgen_eq i, Finset.smul_sum]
    have hmT' : m = ∑ t : T, ∑ a ∈ Finset.range ((c t.1).totalDegree + 1),
        homogeneousComponent a (c t.1) • pv t := by
      simp only [← Finset.sum_smul, sum_homogeneousComponent, ← hmT]
    have hproj : m = ∑ t : T,
        (if 0 ≤ d - de t then homogeneousComponent (d - de t).toNat (c t.1) else 0) • pv t := by
      have h1 := (GradedModule.FProj_apply_of_mem_grade σ d d hm.1).trans (ite_eq_left rfl)
      rw [← h1, hmT', map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_sum]
      have hstep : ∀ a : ℕ, GradedModule.FProj σ d
          (homogeneousComponent a (c t.1) • pv t)
          = if d = de t + a then homogeneousComponent a (c t.1) • pv t else 0 := by
        intro a
        refine GradedModule.FProj_apply_of_mem_grade σ d (de t + a)
          (GradedModule.freeGrade_smul_mem_grade σ (a := (a : ℤ)) ?_ (hpv t).1)
        rw [GradedModule.freeGrade_of_nonneg R n (by exact_mod_cast Nat.zero_le a),
          show ((a : ℤ)).toNat = a from by omega, mem_homogeneousSubmodule]
        exact homogeneousComponent_isHomogeneous a (c t.1)
      simp only [hstep]
      rcases le_or_gt 0 (d - de t) with hdt | hdt
      · rw [ite_eq_left hdt]
        rcases lt_or_ge (d - de t).toNat ((c t.1).totalDegree + 1) with hlt | hge
        · rw [Finset.sum_eq_single (d - de t).toNat
            (fun a _ ha => ite_eq_right (fun h => ha (by omega)))
            (fun hnm => absurd (Finset.mem_range.mpr hlt) hnm),
            ite_eq_left (by omega)]
        · have hzero : homogeneousComponent (d - de t).toNat (c t.1) = 0 :=
            homogeneousComponent_eq_zero _ _ hge
          rw [hzero, zero_smul,
            Finset.sum_eq_zero fun a ha => ite_eq_right (fun h => by
              have := Finset.mem_range.mp ha; omega)]
      · rw [ite_eq_right (not_le.mpr hdt), zero_smul,
          Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => by omega)]
    have hwit : ∀ t : T, (if 0 ≤ d - de t then homogeneousComponent (d - de t).toNat (c t.1) else 0)
        ∈ GradedModule.freeGrade R n (d - de t) := by
      intro t
      split_ifs with hdt
      · rw [GradedModule.freeGrade_of_nonneg R n hdt, mem_homogeneousSubmodule]
        exact homogeneousComponent_isHomogeneous _ _
      · exact Submodule.zero_mem _
    refine ⟨(fun t => if 0 ≤ d - de t then homogeneousComponent (d - de t).toNat (c t.1) else 0 :
        T → (MvPolynomial (Fin (n + 1)) R)), fun t _ => ?_, hproj.symm⟩
    have := hwit t
    simp only at this ⊢
    exact this

end KerFG

end ProjSpaceCech

end
end AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_Presentation_ker_isFG
end ProofImplementation

universe u
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_Presentation_ker_isFG Finset Function MvPolynomial in
theorem ProjSpaceCech.GradedModule.Presentation.ker_isFG {R : Type u} [CommRing R]
    [IsNoetherianRing R] {n : ℕ} {D : ProjSpaceCech.GradedModule R n}
    (σ : ProjSpaceCech.GradedModule.Presentation D) : ProjSpaceCech.GradedModule.IsFG σ.ker :=
  ProjSpaceCech.GradedModule.Presentation.ker_isFG' σ

end Src_DotTwoNeronPort246

section Src_DotTwoNeronPort296

section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

section ValueFunctoriality

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
variable {X Y Z : Scheme.{u}}

theorem genericFibreRestrict_val_eq_id (f : X ⟶ Spec (CommRingCat.of R))
    (χ : SchemeHomOver f f) (hχ : χ.1 = 𝟙 X) :
    (genericFibreRestrict R K f f χ).1 =
      𝟙 (pullback f (specGenericFibreInclusion R K)) := by
  have hχ' : χ = schemeHomOverId f := Subtype.ext hχ
  exact congrArg Subtype.val
    ((congrArg (genericFibreRestrict R K f f) hχ').trans
      (genericFibreRestrict_schemeHomOverId R K f))

theorem genericFibreRestrict_val_eq_comp (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) (e : Z ⟶ Spec (CommRingCat.of R))
    (φ : SchemeHomOver g f) (ψ : SchemeHomOver f e) (χ : SchemeHomOver g e)
    (hχ : χ.1 = φ.1 ≫ ψ.1) :
    (genericFibreRestrict R K e g χ).1 =
      (genericFibreRestrict R K f g φ).1 ≫ (genericFibreRestrict R K e f ψ).1 := by
  have hχ' : χ = schemeHomOverComp φ ψ := Subtype.ext hχ
  exact congrArg Subtype.val
    ((congrArg (genericFibreRestrict R K e g) hχ').trans
      (genericFibreRestrict_schemeHomOverComp R K e f g φ ψ))

end ValueFunctoriality

section MinimalModelLemma

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
variable {X : Scheme.{u}}

theorem neronModel_end_eq_id_of_restrict_val_eq_id (f : X ⟶ Spec (CommRingCat.of R))
    (hN : NeronUniqueExtension R K f) (hsf : Smooth f) (w : SchemeHomOver f f)
    (hw : (genericFibreRestrict R K f f w).1 =
      𝟙 (pullback f (specGenericFibreInclusion R K))) :
    w.1 = 𝟙 X := by
  have hres : genericFibreRestrict R K f f w =
      genericFibreRestrict R K f f ⟨𝟙 X, Category.id_comp f⟩ := by
    apply Subtype.ext
    rw [hw, genericFibreRestrict_val_eq_id R K f ⟨𝟙 X, Category.id_comp f⟩ rfl]
  have hwid : w = (⟨𝟙 X, Category.id_comp f⟩ : SchemeHomOver f f) :=
    (hN X f hsf).1 hres
  exact congrArg Subtype.val hwid

end MinimalModelLemma

section TwoModels

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable {X X' : Scheme.{u}}

theorem neronTwoModels_extension_unique
    {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}
    (hNf' : NeronUniqueExtension R K f') (hsf : Smooth f)
    {u₁ u₂ : SchemeHomOver f f'}
    (h : genericFibreRestrict R K f' f u₁ = genericFibreRestrict R K f' f u₂) :
    u₁ = u₂ :=
  (hNf' X f hsf).1 h

theorem neronTwoModels_existsUnique_homExtension
    {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}
    (hNf' : NeronUniqueExtension R K f') (hsf : Smooth f)
    (uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K))) :
    ∃! u : SchemeHomOver f f', genericFibreRestrict R K f' f u = uK :=
  (hNf' X f hsf).existsUnique uK

theorem neronTwoModels_comp_eq_id
    {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}
    (hNf : NeronUniqueExtension R K f) (hsf : Smooth f)
    {uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K))}
    {vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))}
    (huv : uK.1 ≫ vK.1 = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    {u : SchemeHomOver f f'} {v : SchemeHomOver f' f}
    (hu : genericFibreRestrict R K f' f u = uK)
    (hv : genericFibreRestrict R K f f' v = vK) :
    u.1 ≫ v.1 = 𝟙 X := by
  have hcomp : (u.1 ≫ v.1) ≫ f = f := by rw [Category.assoc, v.2, u.2]
  have hval : (genericFibreRestrict R K f f ⟨u.1 ≫ v.1, hcomp⟩).1 =
      𝟙 (pullback f (specGenericFibreInclusion R K)) := by
    rw [genericFibreRestrict_val_eq_comp R K f' f f u v ⟨u.1 ≫ v.1, hcomp⟩ rfl, hu, hv]
    exact huv
  exact neronModel_end_eq_id_of_restrict_val_eq_id R K f hNf hsf ⟨u.1 ≫ v.1, hcomp⟩ hval

theorem neronTwoModels_exists_isoExtension
    {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}
    (hNf : NeronUniqueExtension R K f) (hNf' : NeronUniqueExtension R K f')
    (hsf : Smooth f) (hsf' : Smooth f')
    (uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K)))
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.1 ≫ vK.1 = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.1 ≫ uK.1 = 𝟙 (pullback f' (specGenericFibreInclusion R K))) :
    ∃ (u : SchemeHomOver f f') (v : SchemeHomOver f' f),
      genericFibreRestrict R K f' f u = uK ∧
      genericFibreRestrict R K f f' v = vK ∧
      u.1 ≫ v.1 = 𝟙 X ∧ v.1 ≫ u.1 = 𝟙 X' := by
  obtain ⟨u, hu⟩ := (hNf' X f hsf).2 uK
  obtain ⟨v, hv⟩ := (hNf X' f' hsf').2 vK
  exact ⟨u, v, hu, hv, neronTwoModels_comp_eq_id hNf hsf huv hu hv,
    neronTwoModels_comp_eq_id hNf' hsf' hvu hv hu⟩

theorem neronTwoModels_existsUnique_isoExtension
    {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}
    (hNf : NeronUniqueExtension R K f) (hNf' : NeronUniqueExtension R K f')
    (hsf : Smooth f) (hsf' : Smooth f')
    (uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K)))
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.1 ≫ vK.1 = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.1 ≫ uK.1 = 𝟙 (pullback f' (specGenericFibreInclusion R K))) :
    ∃! u : SchemeHomOver f f',
      genericFibreRestrict R K f' f u = uK ∧
      ∃ v : SchemeHomOver f' f,
        genericFibreRestrict R K f f' v = vK ∧
        u.1 ≫ v.1 = 𝟙 X ∧ v.1 ≫ u.1 = 𝟙 X' := by
  obtain ⟨u, v, hu, hv, huvId, hvuId⟩ :=
    neronTwoModels_exists_isoExtension hNf hNf' hsf hsf' uK vK huv hvu
  refine ⟨u, ⟨hu, v, hv, huvId, hvuId⟩, ?_⟩
  rintro u₂ ⟨hu₂, -⟩
  exact neronTwoModels_extension_unique hNf' hsf (hu₂.trans hu.symm)

theorem neronTwoModels_isoExtension_isIso
    {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}
    (hNf : NeronUniqueExtension R K f) (hNf' : NeronUniqueExtension R K f')
    (hsf : Smooth f) (hsf' : Smooth f')
    {uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K))}
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.1 ≫ vK.1 = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.1 ≫ uK.1 = 𝟙 (pullback f' (specGenericFibreInclusion R K)))
    {u : SchemeHomOver f f'} (hu : genericFibreRestrict R K f' f u = uK) :
    IsIso u.1 := by
  obtain ⟨v, hv⟩ := (hNf X' f' hsf').2 vK
  exact ⟨⟨v.1, neronTwoModels_comp_eq_id hNf hsf huv hu hv,
    neronTwoModels_comp_eq_id hNf' hsf' hvu hv hu⟩⟩

theorem neronTwoModels_existsUnique_isoExtension_of_isIso
    {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}
    (hNf : NeronUniqueExtension R K f) (hNf' : NeronUniqueExtension R K f')
    (hsf : Smooth f) (hsf' : Smooth f')
    (uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K))) [IsIso uK.1] :
    ∃! u : SchemeHomOver f f',
      genericFibreRestrict R K f' f u = uK ∧
      ∃ v : SchemeHomOver f' f,
        (genericFibreRestrict R K f f' v).1 = inv uK.1 ∧
        u.1 ≫ v.1 = 𝟙 X ∧ v.1 ≫ u.1 = 𝟙 X' := by
  have hvKmem : inv uK.1 ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd f' (specGenericFibreInclusion R K) :=
    (IsIso.inv_comp_eq uK.1).mpr uK.2.symm
  obtain ⟨u, ⟨hu, v, hv, huvId, hvuId⟩, -⟩ :=
    neronTwoModels_existsUnique_isoExtension hNf hNf' hsf hsf' uK ⟨inv uK.1, hvKmem⟩
      (IsIso.hom_inv_id uK.1) (IsIso.inv_hom_id uK.1)
  refine ⟨u, ⟨hu, v, congrArg Subtype.val hv, huvId, hvuId⟩, ?_⟩
  rintro u₂ ⟨hu₂, -⟩
  exact neronTwoModels_extension_unique hNf' hsf (hu₂.trans hu.symm)

end TwoModels

section BundleForm

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable [IsDedekindDomain R] [IsFractionRing R K]
variable {X X' : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}

theorem NeronModelPropertyBundle.exists_isoExtension
    (h : NeronModelPropertyBundle R K f) (h' : NeronModelPropertyBundle R K f')
    (uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K)))
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.1 ≫ vK.1 = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.1 ≫ uK.1 = 𝟙 (pullback f' (specGenericFibreInclusion R K))) :
    ∃ (u : SchemeHomOver f f') (v : SchemeHomOver f' f),
      genericFibreRestrict R K f' f u = uK ∧
      genericFibreRestrict R K f f' v = vK ∧
      u.1 ≫ v.1 = 𝟙 X ∧ v.1 ≫ u.1 = 𝟙 X' :=
  neronTwoModels_exists_isoExtension h.neronMapping h'.neronMapping h.smooth h'.smooth
    uK vK huv hvu

theorem NeronModelPropertyBundle.existsUnique_isoExtension
    (h : NeronModelPropertyBundle R K f) (h' : NeronModelPropertyBundle R K f')
    (uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K)))
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.1 ≫ vK.1 = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.1 ≫ uK.1 = 𝟙 (pullback f' (specGenericFibreInclusion R K))) :
    ∃! u : SchemeHomOver f f',
      genericFibreRestrict R K f' f u = uK ∧
      ∃ v : SchemeHomOver f' f,
        genericFibreRestrict R K f f' v = vK ∧
        u.1 ≫ v.1 = 𝟙 X ∧ v.1 ≫ u.1 = 𝟙 X' :=
  neronTwoModels_existsUnique_isoExtension h.neronMapping h'.neronMapping h.smooth h'.smooth
    uK vK huv hvu

theorem NeronModelPropertyBundle.isoExtension_isIso
    (h : NeronModelPropertyBundle R K f) (h' : NeronModelPropertyBundle R K f')
    {uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K))}
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.1 ≫ vK.1 = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.1 ≫ uK.1 = 𝟙 (pullback f' (specGenericFibreInclusion R K)))
    {u : SchemeHomOver f f'} (hu : genericFibreRestrict R K f' f u = uK) :
    IsIso u.1 :=
  neronTwoModels_isoExtension_isIso h.neronMapping h'.neronMapping h.smooth h'.smooth
    vK huv hvu hu

end BundleForm

end NeronModelInfra

end
end

end Src_DotTwoNeronPort296

section Src_DotTwoTamePort042

namespace RamificationTheory

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

open scoped Pointwise Topology

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
variable [IsGalois K L]

abbrev decompositionFixedSubring (A : ValuationSubring L) : Subring A :=
  FixedPoints.subring A (decompositionGroup K A)

abbrev decompositionFixedMaximalIdeal (A : ValuationSubring L) :
    Ideal (decompositionFixedSubring K A) :=
  (IsLocalRing.maximalIdeal A).comap (decompositionFixedSubring K A).subtype

abbrev decompositionResidueField (A : ValuationSubring L) :=
  decompositionFixedSubring K A ⧸ decompositionFixedMaximalIdeal K A

abbrev selectedResidueField (A : ValuationSubring L) :=
  IsLocalRing.ResidueField A

abbrev decompositionFieldValuationSubring
    (A : ValuationSubring L) :
    ValuationSubring (decompositionField K A) :=
  A.comap (decompositionField K A).val

def decompositionFieldValuationSubringEquivFixedSubring
    (A : ValuationSubring L) :
    decompositionFieldValuationSubring K A ≃+*
      decompositionFixedSubring K A where
  toFun z :=
    ⟨⟨((z : decompositionField K A) : L), z.property⟩, by
      intro sigma
      apply Subtype.ext
      change ((sigma : decompositionGroup K A) : L ≃ₐ[K] L)
          ((z : decompositionField K A) : L) =
        ((z : decompositionField K A) : L)
      exact (IntermediateField.mem_fixedField_iff
        (H := decompositionGroup K A) ((z : decompositionField K A) : L)).mp
          (z : decompositionField K A).property
          (sigma : L ≃ₐ[K] L) sigma.property⟩
  invFun r := by
    let z : decompositionField K A :=
      ⟨((r : A) : L), by
        rw [IntermediateField.mem_fixedField_iff]
        intro sigma hsigma
        have hr := r.property ⟨sigma, hsigma⟩
        exact congrArg Subtype.val hr⟩
    exact ⟨z, r.val.property⟩
  left_inv z := by ext; rfl
  right_inv r := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

instance decompositionFixedSubring.instIsLocalRing
    (A : ValuationSubring L) :
    IsLocalRing (decompositionFixedSubring K A) :=
  (decompositionFieldValuationSubringEquivFixedSubring (K := K) A).isLocalRing

private theorem decompositionGroup_action_locallyConstant
    (A : ValuationSubring L) (a : A) :
    IsLocallyConstant (fun g : decompositionGroup K A ↦ g • a) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro sigma
  let E : IntermediateField K L := IntermediateField.adjoin K {(a : L)}
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (a : L))
  let U : Set (decompositionGroup K A) :=
    ((↑) : decompositionGroup K A → (L ≃ₐ[K] L)) ⁻¹'
      (((sigma : L ≃ₐ[K] L)) • (E.fixingSubgroup : Set (L ≃ₐ[K] L)))
  refine ⟨U, E.fixingSubgroup_isOpen.smul
      (sigma : L ≃ₐ[K] L) |>.preimage continuous_subtype_val, ?_, ?_⟩
  · exact ⟨1, E.fixingSubgroup.one_mem, mul_one _⟩
  · intro tau htau
    rcases htau with ⟨g, hg, heq⟩
    have hga : g (a : L) = (a : L) :=
      (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (a : L)
        (IntermediateField.subset_adjoin (F := K) (S := {(a : L)}) (Set.mem_singleton (a : L)))
    apply Subtype.ext
    change (((tau : decompositionGroup K A) : L ≃ₐ[K] L) (a : L)) =
      (((sigma : decompositionGroup K A) : L ≃ₐ[K] L) (a : L))
    rw [← heq]
    simp [AlgEquiv.mul_apply, hga]

private theorem decompositionGroup_continuousSMul
    (A : ValuationSubring L) :
    let : TopologicalSpace A := ⊥
    ContinuousSMul (decompositionGroup K A) A := by
  intro sharedOwner1
  let : DiscreteTopology A := ⟨rfl⟩
  constructor
  rw [continuous_prod_of_discrete_right]
  intro a
  exact (decompositionGroup_action_locallyConstant (K := K) A a).continuous

private theorem decompositionGroup_compactSpace
    (A : ValuationSubring L) :
    CompactSpace (decompositionGroup K A) := by
  have hc : IsCompact (decompositionGroup K A : Set (L ≃ₐ[K] L)) :=
    (decompositionGroup_isClosed K A).isCompact
  exact isCompact_iff_compactSpace.mp hc

omit [IsGalois K L] in
private theorem decompositionFixedSubring_smulCommClass
    (A : ValuationSubring L) :
    SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A := by
  constructor
  intro g r x
  change g • ((r : A) * x) = (r : A) * (g • x)
  rw [smul_mul', r.property g]

omit [IsGalois K L] in
private theorem decompositionFixedSubring_isInvariant
    (A : ValuationSubring L) :
    Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) := by
  constructor
  intro x hx
  exact ⟨⟨x, hx⟩, rfl⟩

instance decompositionFixedSubring.instSMulCommClass
    (A : ValuationSubring L) :
    SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A :=
  decompositionFixedSubring_smulCommClass (K := K) A

instance decompositionFixedSubring.instIsInvariant
    (A : ValuationSubring L) :
    Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) :=
  decompositionFixedSubring_isInvariant (K := K) A

private theorem decompositionFixedMaximalIdeal_isMaximal
    (A : ValuationSubring L) :
    (decompositionFixedMaximalIdeal K A).IsMaximal := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : CompactSpace (decompositionGroup K A) :=
    decompositionGroup_compactSpace (K := K) A
  let : ContinuousSMul (decompositionGroup K A) A :=
    decompositionGroup_continuousSMul (K := K) A
  let : SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A :=
    decompositionFixedSubring_smulCommClass (K := K) A
  let : Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) :=
    decompositionFixedSubring_isInvariant (K := K) A
  let : Algebra.IsIntegral (decompositionFixedSubring K A) A :=
    Algebra.IsInvariant.isIntegral_of_profinite
      (G := decompositionGroup K A)
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
    (decompositionFixedSubring K A).subtype
    (fun x => Algebra.IsIntegral.isIntegral x)
    (IsLocalRing.maximalIdeal A)

instance decompositionFixedMaximalIdeal.instIsMaximal
    (A : ValuationSubring L) :
    (decompositionFixedMaximalIdeal K A).IsMaximal :=
  decompositionFixedMaximalIdeal_isMaximal (K := K) A

theorem decompositionFixedMaximalIdeal_eq_maximalIdeal
    (A : ValuationSubring L) :
    decompositionFixedMaximalIdeal K A =
      IsLocalRing.maximalIdeal (decompositionFixedSubring K A) :=
  IsLocalRing.eq_maximalIdeal
    (decompositionFixedMaximalIdeal.instIsMaximal (K := K) A)

def decompositionFieldResidueEquiv
    (A : ValuationSubring L) :
    IsLocalRing.ResidueField (decompositionFieldValuationSubring K A) ≃+*
      decompositionResidueField K A :=
  (IsLocalRing.ResidueField.mapEquiv
      (decompositionFieldValuationSubringEquivFixedSubring (K := K) A)).trans
    (Ideal.quotientEquivAlgOfEq ℤ
      (decompositionFixedMaximalIdeal_eq_maximalIdeal (K := K) A).symm).toRingEquiv

instance selectedMaximalIdeal.instLiesOver
    (A : ValuationSubring L) :
    (IsLocalRing.maximalIdeal A).LiesOver
      (decompositionFixedMaximalIdeal K A) := by
  constructor
  rfl

noncomputable instance decompositionResidueField.instField
    (A : ValuationSubring L) :
    Field (decompositionResidueField K A) :=
  Ideal.Quotient.field (decompositionFixedMaximalIdeal K A)

noncomputable instance selectedResidueField.instAlgebra
    (A : ValuationSubring L) :
    Algebra (decompositionResidueField K A) (selectedResidueField A) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (le_of_eq ((IsLocalRing.maximalIdeal A).over_def
      (decompositionFixedMaximalIdeal K A)))

omit [IsGalois K L] in

theorem decompositionGroup_maximalIdeal_stabilizer_eq_top
    (A : ValuationSubring L) :
    MulAction.stabilizer (decompositionGroup K A)
        (IsLocalRing.maximalIdeal A) = ⊤ := by
  apply top_unique
  intro sigma _hsigma
  change sigma • IsLocalRing.maximalIdeal A = IsLocalRing.maximalIdeal A
  apply Ideal.ext
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [IsLocalRing.mem_maximalIdeal]
  constructor
  · intro hnonunit hx
    apply hnonunit
    simpa using hx.map (MulSemiringAction.toRingAut
      (decompositionGroup K A) A sigma⁻¹)
  · intro hnonunit hx
    apply hnonunit
    simpa using hx.map (MulSemiringAction.toRingAut
      (decompositionGroup K A) A sigma)

def decompositionGroupToMaximalIdealStabilizer
    (A : ValuationSubring L) :
    decompositionGroup K A →*
      MulAction.stabilizer (decompositionGroup K A)
        (IsLocalRing.maximalIdeal A) where
  toFun sigma := ⟨sigma, by
    rw [decompositionGroup_maximalIdeal_stabilizer_eq_top (K := K) A]
    exact Subgroup.mem_top sigma⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def decompositionGroupResidueAction
    (A : ValuationSubring L) :
    decompositionGroup K A →*
      (selectedResidueField A ≃ₐ[decompositionResidueField K A]
        selectedResidueField A) :=
  (Ideal.Quotient.stabilizerHom
      (IsLocalRing.maximalIdeal A)
      (decompositionFixedMaximalIdeal K A)
      (decompositionGroup K A)).comp
    (decompositionGroupToMaximalIdealStabilizer (K := K) A)

omit [IsGalois K L] in

@[simp] theorem decompositionGroupResidueAction_residue
    (A : ValuationSubring L)
    (sigma : decompositionGroup K A) (x : A) :
    decompositionGroupResidueAction (K := K) A sigma
        (IsLocalRing.residue A x) =
      IsLocalRing.residue A (sigma • x) :=
  rfl

def decompositionFieldResidueMapToSelected
    (A : ValuationSubring L) :
    IsLocalRing.ResidueField (decompositionFieldValuationSubring K A) →+*
      selectedResidueField A :=
  (algebraMap (decompositionResidueField K A)
      (selectedResidueField A)).comp
    (decompositionFieldResidueEquiv (K := K) A).toRingHom

theorem decompositionGroupResidueAction_commutes_decompositionFieldResidue
    (A : ValuationSubring L)
    (sigma : decompositionGroup K A)
    (x : IsLocalRing.ResidueField
      (decompositionFieldValuationSubring K A)) :
    decompositionGroupResidueAction (K := K) A sigma
        (decompositionFieldResidueMapToSelected (K := K) A x) =
      decompositionFieldResidueMapToSelected (K := K) A x := by
  exact (decompositionGroupResidueAction (K := K) A sigma).commutes
    (decompositionFieldResidueEquiv (K := K) A x)

omit [IsGalois K L] in

theorem decompositionGroupResidueAction_ker
    (A : ValuationSubring L) :
    MonoidHom.ker (decompositionGroupResidueAction (K := K) A) =
      inertiaGroup K A := by
  ext sigma
  rw [MonoidHom.mem_ker, ← residueAction_ker (K := K) A,
    MonoidHom.mem_ker]
  constructor
  · intro hsigma
    ext y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have h := DFunLike.congr_fun hsigma (IsLocalRing.residue A x)
    exact h
  · intro hsigma
    apply AlgEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have h := DFunLike.congr_fun hsigma (IsLocalRing.residue A x)
    exact h

theorem decompositionGroupResidueAction_surjective
    (A : ValuationSubring L) :
    Function.Surjective (decompositionGroupResidueAction (K := K) A) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : CompactSpace (decompositionGroup K A) :=
    decompositionGroup_compactSpace (K := K) A
  let : ContinuousSMul (decompositionGroup K A) A :=
    decompositionGroup_continuousSMul (K := K) A
  let : SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A :=
    decompositionFixedSubring_smulCommClass (K := K) A
  let : Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) :=
    decompositionFixedSubring_isInvariant (K := K) A
  intro sigma
  obtain ⟨tau, htau⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite
      (G := decompositionGroup K A)
      (decompositionFixedMaximalIdeal K A)
      (IsLocalRing.maximalIdeal A) sigma
  refine ⟨tau.1, ?_⟩
  have htau_eq :
      decompositionGroupToMaximalIdealStabilizer (K := K) A tau.1 = tau := by
    apply Subtype.ext
    rfl
  change
    Ideal.Quotient.stabilizerHom
        (IsLocalRing.maximalIdeal A)
        (decompositionFixedMaximalIdeal K A)
        (decompositionGroup K A)
        (decompositionGroupToMaximalIdealStabilizer (K := K) A tau.1) =
      sigma
  rw [htau_eq]
  exact htau

instance decompositionResidueExtension_normal
    (A : ValuationSubring L) :
    Normal (decompositionResidueField K A) (selectedResidueField A) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : CompactSpace (decompositionGroup K A) :=
    decompositionGroup_compactSpace (K := K) A
  let : ContinuousSMul (decompositionGroup K A) A :=
    decompositionGroup_continuousSMul (K := K) A
  let : SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A :=
    decompositionFixedSubring_smulCommClass (K := K) A
  let : Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) :=
    decompositionFixedSubring_isInvariant (K := K) A
  exact RamificationTheory.Ideal.Quotient.normal_of_profinite
    (G := decompositionGroup K A)
    (decompositionFixedMaximalIdeal K A)
    (IsLocalRing.maximalIdeal A)

omit [IsGalois K L] in

theorem inertiaGroup_mulExact_decompositionGroupResidueAction
    (A : ValuationSubring L) :
    Function.MulExact (inertiaGroup K A).subtype
      (decompositionGroupResidueAction (K := K) A) := by
  rw [MonoidHom.mulExact_iff, decompositionGroupResidueAction_ker]
  exact (Subgroup.range_subtype _).symm

theorem decompositionGroupResidueAction_shortExact
    (A : ValuationSubring L) :
    Function.Injective (inertiaGroup K A).subtype ∧
      Function.MulExact (inertiaGroup K A).subtype
        (decompositionGroupResidueAction (K := K) A) ∧
      Function.Surjective (decompositionGroupResidueAction (K := K) A) := by
  exact ⟨Subtype.coe_injective,
    inertiaGroup_mulExact_decompositionGroupResidueAction (K := K) A,
    decompositionGroupResidueAction_surjective (K := K) A⟩

def decompositionQuotientEquivResidueGalois
    (A : ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (selectedResidueField A ≃ₐ[decompositionResidueField K A]
        selectedResidueField A) :=
  (QuotientGroup.quotientMulEquivOfEq
      (decompositionGroupResidueAction_ker (K := K) A).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (decompositionGroupResidueAction (K := K) A)
      (decompositionGroupResidueAction_surjective (K := K) A))

@[simp] theorem decompositionQuotientEquivResidueGalois_mk
    (A : ValuationSubring L) (sigma : decompositionGroup K A) :
    decompositionQuotientEquivResidueGalois (K := K) A
        (QuotientGroup.mk' (inertiaGroup K A) sigma) =
      decompositionGroupResidueAction (K := K) A sigma := by
  exact QuotientGroup.kerLift_mk (decompositionGroupResidueAction (K := K) A) sigma

end ValuationSubring
end HilbertRamification

end

end RamificationTheory

end Src_DotTwoTamePort042

section Src_DotTwoTamePort051

namespace ValuationTheory

noncomputable section

universe u v w x

namespace DiscreteValuationField
namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : DVF.{u, v} K) (target : DVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

def degree (_base : DVF.{u, v} K) (_target : DVF.{w, x} L) : ℕ :=
  Module.finrank K L

omit [FiniteDimensional K L]
    [base.valuation.HasExtension target.valuation] in

@[simp] theorem degree_eq_finrank :
    degree base target = Module.finrank K L :=
  rfl

noncomputable def ramificationIndex : ℕ :=
  Ideal.ramificationIdx'
    (base.maximalIdeal : Ideal base.valuationSubring)
    (target.maximalIdeal : Ideal target.valuationSubring)

noncomputable def residueDegree : ℕ :=
  (target.maximalIdeal : Ideal target.valuationSubring).inertiaDeg
    base.valuationSubring

def integerMap :
    base.valuationSubring →+* target.valuationSubring :=
  algebraMap base.valuationSubring target.valuationSubring

omit [FiniteDimensional K L] in

theorem integerMap_injective :
    Function.Injective (integerMap base target) := by
  change Function.Injective
    (algebraMap base.valuation.valuationSubring
      target.valuation.valuationSubring)
  exact Valuation.HasExtension.algebraMap_injective
    (vK := base.valuation) (vA := target.valuation)

omit [FiniteDimensional K L] in

@[simp] theorem integerMap_apply (a : base.valuationSubring) :
    (((integerMap base target) a : target.valuationSubring) : L) =
      algebraMap K L (a : K) := by
  change ((algebraMap base.valuation.valuationSubring
    target.valuation.valuationSubring) a : L) = algebraMap K L (a : K)
  rfl

omit [FiniteDimensional K L] in

theorem algebraMap_mem_valuationSubring_iff (a : K) :
    algebraMap K L a ∈ target.valuation.valuationSubring ↔
      a ∈ base.valuation.valuationSubring := by
  rw [target.mem_valuationSubring_iff, base.mem_valuationSubring_iff]
  exact Valuation.HasExtension.val_map_le_one_iff
    (vR := base.valuation) (vA := target.valuation) a

omit [FiniteDimensional K L] in

theorem integerMap_mem_maximalIdeal_iff (a : base.valuationSubring) :
    integerMap base target a ∈ target.maximalIdeal ↔
      a ∈ base.maximalIdeal := by
  rw [target.mem_maximalIdeal_iff (integerMap base target a),
    base.mem_maximalIdeal_iff a, integerMap_apply base target a]
  exact Valuation.HasExtension.val_map_lt_one_iff
    (vR := base.valuation) (vA := target.valuation) (a : K)

omit [FiniteDimensional K L] in

theorem integerMap_not_mem_maximalIdeal_iff (a : base.valuationSubring) :
    integerMap base target a ∉ target.maximalIdeal ↔
      a ∉ base.maximalIdeal :=
  not_congr (integerMap_mem_maximalIdeal_iff base target a)

omit [FiniteDimensional K L] in

theorem integerMap_isUnit_iff (a : base.valuationSubring) :
    IsUnit (integerMap base target a) ↔ IsUnit a := by
  rw [← IsLocalRing.notMem_maximalIdeal,
    ← IsLocalRing.notMem_maximalIdeal]
  exact integerMap_not_mem_maximalIdeal_iff base target a

omit [FiniteDimensional K L] in

theorem maximalIdeal_comap_integerMap_eq :
    target.maximalIdeal.comap (integerMap base target) =
      base.maximalIdeal := by
  ext a
  exact integerMap_mem_maximalIdeal_iff base target a

omit [FiniteDimensional K L] in

theorem maximalIdeal_map_integerMap_ne_bot :
    Ideal.map (integerMap base target) base.maximalIdeal ≠ ⊥ := by
  intro h
  exact base.maximalIdeal_ne_bot
    ((Ideal.map_eq_bot_iff_of_injective
      (integerMap_injective base target)).1 h)

omit [FiniteDimensional K L] in

theorem maximalIdeal_map_integerMap_le :
    Ideal.map (integerMap base target) base.maximalIdeal ≤
      target.maximalIdeal := by
  rw [Ideal.map_le_iff_le_comap,
    maximalIdeal_comap_integerMap_eq base target]

omit [FiniteDimensional K L] in

theorem residueField_ringChar_eq_of_hasExtension :
    ringChar target.residueField = ringChar base.residueField :=
  (Algebra.ringChar_eq base.residueField target.residueField).symm

def residueMap :
    base.residueField →+* target.residueField :=
  algebraMap base.residueField target.residueField

omit [FiniteDimensional K L] in

@[simp] theorem residueMap_residue (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) =
      target.residueMap (integerMap base target a) := by
  change
    (algebraMap
      (IsLocalRing.ResidueField base.valuation.valuationSubring)
      (IsLocalRing.ResidueField target.valuation.valuationSubring))
      (IsLocalRing.residue base.valuation.valuationSubring a) =
    IsLocalRing.residue target.valuation.valuationSubring
      ((algebraMap base.valuation.valuationSubring
        target.valuation.valuationSubring) a)
  rfl

omit [FiniteDimensional K L] in

theorem residueMap_injective :
    Function.Injective (residueMap base target) := by
  change Function.Injective
    (algebraMap
      (IsLocalRing.ResidueField base.valuation.valuationSubring)
      (IsLocalRing.ResidueField target.valuation.valuationSubring))
  rw [ValuationTheory.DiscreteValuationField.ResidueField.algebraMap_eq_map_algebraMap]
  exact ValuationTheory.DiscreteValuationField.ResidueField.map_algebraMap_injective

omit [FiniteDimensional K L] in

theorem residueMap_eq_zero_iff (z : base.residueField) :
    residueMap base target z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    exact residueMap_injective base target (by simpa using hz)
  · rintro rfl
    exact map_zero (residueMap base target)

omit [FiniteDimensional K L] in

theorem residueMap_ne_zero_iff (z : base.residueField) :
    residueMap base target z ≠ 0 ↔ z ≠ 0 :=
  not_congr (residueMap_eq_zero_iff base target z)

omit [FiniteDimensional K L] in

theorem residueMap_eq_iff (a b : base.residueField) :
    residueMap base target a = residueMap base target b ↔ a = b := by
  constructor
  · intro h
    exact residueMap_injective base target h
  · rintro rfl
    rfl

omit [FiniteDimensional K L] in

theorem residueMap_eq_one_iff (a : base.residueField) :
    residueMap base target a = 1 ↔ a = 1 := by
  rw [← map_one (residueMap base target),
    residueMap_eq_iff base target a 1]

omit [FiniteDimensional K L] in

theorem residueMap_bijective_of_surjective
    (hSurj : Function.Surjective (residueMap base target)) :
    Function.Bijective (residueMap base target) :=
  ⟨residueMap_injective base target, hSurj⟩

omit [FiniteDimensional K L] in

noncomputable def residueFieldEquivOfSurjective
    (hSurj : Function.Surjective (residueMap base target)) :
    base.residueField ≃+* target.residueField :=
  RingEquiv.ofBijective (residueMap base target)
    (residueMap_bijective_of_surjective base target hSurj)

omit [FiniteDimensional K L] in

@[simp] theorem residueFieldEquivOfSurjective_apply
    (hSurj : Function.Surjective (residueMap base target))
    (z : base.residueField) :
    residueFieldEquivOfSurjective base target hSurj z =
      residueMap base target z :=
  rfl

omit [FiniteDimensional K L] in

@[simp] theorem residueFieldEquivOfSurjective_symm_apply_residueMap
    (hSurj : Function.Surjective (residueMap base target))
    (z : base.residueField) :
    (residueFieldEquivOfSurjective base target hSurj).symm
        (residueMap base target z) = z := by
  simpa using
    (residueFieldEquivOfSurjective base target hSurj).symm_apply_apply z

omit [FiniteDimensional K L] in

@[simp] theorem residueMap_residueFieldEquivOfSurjective_symm_apply
    (hSurj : Function.Surjective (residueMap base target))
    (z : target.residueField) :
    residueMap base target
        ((residueFieldEquivOfSurjective base target hSurj).symm z) = z :=
  (residueFieldEquivOfSurjective base target hSurj).apply_symm_apply z

omit [FiniteDimensional K L] in

theorem residueMap_residue_eq_zero_iff (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) = 0 ↔
      a ∈ base.maximalIdeal := by
  rw [residueMap_eq_zero_iff base target,
    base.residue_eq_zero_iff]

omit [FiniteDimensional K L] in

theorem residueMap_residue_ne_zero_iff (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) ≠ 0 ↔
      a ∉ base.maximalIdeal :=
  not_congr (residueMap_residue_eq_zero_iff base target a)

omit [FiniteDimensional K L] in

theorem residueMap_residue_ne_zero_iff_isUnit
    (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) ≠ 0 ↔ IsUnit a :=
  (residueMap_residue_ne_zero_iff base target a).trans
    (IsLocalRing.notMem_maximalIdeal (x := a))

omit [FiniteDimensional K L] in

theorem residueMap_residue_eq_iff (a b : base.valuationSubring) :
    residueMap base target (base.residueMap a) =
        residueMap base target (base.residueMap b) ↔
      base.residueMap a = base.residueMap b :=
  residueMap_eq_iff base target (base.residueMap a) (base.residueMap b)

omit [FiniteDimensional K L] in

theorem residueMap_residue_eq_target_residue_iff_sub_mem_maximalIdeal
    (a : base.valuationSubring) (b : target.valuationSubring) :
    residueMap base target (base.residueMap a) = target.residueMap b ↔
      integerMap base target a - b ∈ target.maximalIdeal := by
  rw [residueMap_residue base target]
  exact
    ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal
      (R := target.valuationSubring) (integerMap base target a) b

omit [FiniteDimensional K L] in

theorem target_residue_eq_residueMap_residue_iff_sub_mem_maximalIdeal
    (b : target.valuationSubring) (a : base.valuationSubring) :
    target.residueMap b = residueMap base target (base.residueMap a) ↔
      b - integerMap base target a ∈ target.maximalIdeal := by
  rw [residueMap_residue base target]
  exact
    ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal
      (R := target.valuationSubring) b (integerMap base target a)

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_eq_zero_iff
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) = 0 ↔
      a ∈ base.maximalIdeal := by
  rw [← residueMap_residue base target a,
    residueMap_residue_eq_zero_iff base target]

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_ne_zero_iff
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔
      a ∉ base.maximalIdeal :=
  not_congr (target_residue_integerMap_eq_zero_iff base target a)

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_ne_zero_iff_isUnit
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔ IsUnit a :=
  (target_residue_integerMap_ne_zero_iff base target a).trans
    (IsLocalRing.notMem_maximalIdeal (x := a))

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_ne_zero_iff_integerMap_isUnit
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔
      IsUnit (integerMap base target a) :=
  target.residue_ne_zero_iff_isUnit (integerMap base target a)

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_ne_zero_iff_base_residue_ne_zero
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔
      base.residueMap a ≠ 0 :=
  (target_residue_integerMap_ne_zero_iff_isUnit base target a).trans
    (base.residue_ne_zero_iff_isUnit a).symm

omit [FiniteDimensional K L] in

theorem integerMap_isUnit_iff_target_residue_integerMap_ne_zero
    (a : base.valuationSubring) :
    IsUnit (integerMap base target a) ↔
      target.residueMap (integerMap base target a) ≠ 0 :=
  (target_residue_integerMap_ne_zero_iff_integerMap_isUnit
    base target a).symm

omit [FiniteDimensional K L] in

theorem integerMap_isUnit_iff_base_residue_ne_zero
    (a : base.valuationSubring) :
    IsUnit (integerMap base target a) ↔ base.residueMap a ≠ 0 :=
  (integerMap_isUnit_iff base target a).trans
    (base.residue_ne_zero_iff_isUnit a).symm

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_eq_iff
    (a b : base.valuationSubring) :
    target.residueMap (integerMap base target a) =
        target.residueMap (integerMap base target b) ↔
      base.residueMap a = base.residueMap b := by
  rw [← residueMap_residue base target a,
    ← residueMap_residue base target b,
    residueMap_residue_eq_iff base target]

omit [FiniteDimensional K L] in

theorem target_residue_integerMap_eq_one_iff_base_residue_eq_one
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) = 1 ↔
      base.residueMap a = 1 := by
  rw [← residueMap_residue base target a,
    residueMap_eq_one_iff base target]

def unitMap :
    base.valuationSubringˣ →* target.valuationSubringˣ :=
  Units.map (integerMap base target).toMonoidHom

omit [FiniteDimensional K L] in

@[simp] theorem unitMap_apply (a : base.valuationSubringˣ) :
    ((unitMap base target a : target.valuationSubringˣ) :
        target.valuationSubring) =
      integerMap base target (a : base.valuationSubring) :=
  rfl

omit [FiniteDimensional K L] in

theorem residueUnitsMap_injective :
    Function.Injective
      (Units.map (residueMap base target).toMonoidHom) :=
  Units.map_injective (residueMap_injective base target)

omit [FiniteDimensional K L] in

theorem residueUnitsMap_surjective_of_residueMap_surjective
    (hSurj : Function.Surjective (residueMap base target)) :
    Function.Surjective
      (Units.map (residueMap base target).toMonoidHom) := by
  intro y
  obtain ⟨z, hz⟩ := hSurj (y : target.residueField)
  have hz0 : z ≠ 0 := by
    intro h
    exact y.ne_zero (by simpa [h] using hz.symm)
  refine ⟨Units.mk0 z hz0, ?_⟩
  apply Units.ext
  simpa using hz

omit [FiniteDimensional K L] in

theorem residueUnitsMap_bijective_of_residueMap_surjective
    (hSurj : Function.Surjective (residueMap base target)) :
    Function.Bijective
      (Units.map (residueMap base target).toMonoidHom) :=
  ⟨residueUnitsMap_injective base target,
    residueUnitsMap_surjective_of_residueMap_surjective base target hSurj⟩

omit [FiniteDimensional K L] in

noncomputable def residueUnitsEquivOfResidueMapSurjective
    (hSurj : Function.Surjective (residueMap base target)) :
    base.residueFieldˣ ≃* target.residueFieldˣ :=
  MulEquiv.ofBijective (Units.map (residueMap base target).toMonoidHom)
    (residueUnitsMap_bijective_of_residueMap_surjective
      base target hSurj)

omit [FiniteDimensional K L] in

@[simp] theorem residueUnitsEquivOfResidueMapSurjective_apply
    (hSurj : Function.Surjective (residueMap base target))
    (a : base.residueFieldˣ) :
    residueUnitsEquivOfResidueMapSurjective base target hSurj a =
      Units.map (residueMap base target).toMonoidHom a :=
  rfl

omit [FiniteDimensional K L] in

@[simp] theorem residueFieldEquivOfSurjective_apply_residue
    (hSurj : Function.Surjective (residueMap base target))
    (a : base.valuationSubring) :
    residueFieldEquivOfSurjective base target hSurj (base.residueMap a) =
      target.residueMap (integerMap base target a) := by
  rw [residueFieldEquivOfSurjective_apply,
    residueMap_residue]

omit [FiniteDimensional K L] in

@[simp] theorem residueFieldEquivOfSurjective_symm_apply_target_residue
    (hSurj : Function.Surjective (residueMap base target))
    (a : base.valuationSubring) :
    (residueFieldEquivOfSurjective base target hSurj).symm
        (target.residueMap (integerMap base target a)) =
      base.residueMap a := by
  rw [← residueMap_residue base target,
    residueFieldEquivOfSurjective_symm_apply_residueMap]

def HasRamificationIndexOne : Prop :=
  ramificationIndex base target = 1

abbrev IsUnramified : Prop :=
  HasRamificationIndexOne base target

def IsTotallyRamified : Prop :=
  residueDegree base target = 1

def IsDefectless : Prop :=
  degree base target =
    ramificationIndex base target * residueDegree base target

end ValuedExtension
end DiscreteValuationField
end
end ValuationTheory

end Src_DotTwoTamePort051

section Src_DotTwoTateCharpolyDraft

open Polynomial Stacks.TorsionCount
open scoped Matrix

namespace DotTwoTateCharpoly

noncomputable section

variable {ℓ r : ℕ} [Fact ℓ.Prime] {M : Type*} [AddCommGroup M]

def endHom : AddMonoid.End M →+* Module.End ℤ_[ℓ] (TateModule ℓ M) where
  toFun := TateModule.map ℓ
  map_zero' := LinearMap.ext fun x => Subtype.ext (funext fun n => rfl)
  map_one' := LinearMap.ext fun x => Subtype.ext (funext fun n => rfl)
  map_add' _ _ := LinearMap.ext fun x => Subtype.ext (funext fun n => rfl)
  map_mul' _ _ := LinearMap.ext fun x => Subtype.ext (funext fun n => rfl)

def endMatrix (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M)) :
    AddMonoid.End M →ₐ[ℤ] Matrix (Fin r) (Fin r) ℤ_[ℓ] :=
  ((LinearMap.toMatrixAlgEquiv b).toRingHom.comp endHom).toIntAlgHom

def levelMap (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M)) (n : ℕ)
    (c : Fin r → ZMod (ℓ ^ n)) : tors M (ℓ ^ n) :=
  ⟨∑ i, ((c i).val : ℤ) • ((b i : TateModule ℓ M) : ℕ → M) n, by
    rw [mem_tors, ← natCast_zsmul, Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, TateModule.torsion, smul_zero]⟩

theorem levelMap_repr (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M))
    (n : ℕ) (x : TateModule ℓ M) :
    (levelMap b n (fun i => PadicInt.toZModPow n (b.repr x i)) : M) = (x : ℕ → M) n := by
  haveI : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  conv_rhs => rw [← b.sum_repr x]
  rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
  change (∑ i, ((PadicInt.toZModPow n (b.repr x i)).val : ℤ) •
    ((b i : TateModule ℓ M) : ℕ → M) n) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TateModule.smul_apply]
  apply TateModule.natCast_smul_eq_of_zmod_eq (TateModule.torsion (b i) n)
  rw [ZMod.natCast_zmod_val, TateModule.toZModPow_eq_appr]

theorem levelMap_bijective (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M))
    (hcard : ∀ n : ℕ, Nat.card (tors M (ℓ ^ n)) = (ℓ ^ n) ^ r) (n : ℕ) :
    Function.Bijective (levelMap b n) := by
  haveI : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hs : Function.Surjective (levelMap b n) := by
    intro m
    obtain ⟨x, hx⟩ := TateModule.exists_proj_eq_of_mem_torsionBy ℓ r hcard n m.1 m.2
    refine ⟨fun i => PadicInt.toZModPow n (b.repr x i), Subtype.ext ?_⟩
    exact (levelMap_repr b n x).trans hx
  refine hs.bijective_of_nat_card_le ?_
  rw [hcard, Nat.card_pi, Finset.prod_const, Nat.card_zmod, Finset.card_univ, Fintype.card_fin]

theorem levelMap_matrix (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M))
    (v : AddMonoid.End M) (n : ℕ) (c : Fin r → ZMod (ℓ ^ n)) :
    (levelMap b n ((endMatrix b v).map (PadicInt.toZModPow n) *ᵥ c) : M) =
      v (levelMap b n c : M) := by
  let ρ : ℤ_[ℓ] →+* ZMod (ℓ ^ n) := PadicInt.toZModPow n
  let v₀ : M →+ M := v
  choose z hz using fun i => ZMod.ringHom_surjective ρ (c i)
  let x : TateModule ℓ M := b.equivFun.symm z
  have hx (i : Fin r) : b.repr x i = z i :=
    congrFun (b.equivFun.apply_symm_apply z) i
  have h₁ : c = fun i => ρ (b.repr x i) := funext fun i => by rw [hx, hz]
  have h₂ : (endMatrix b v).map ρ *ᵥ c =
      fun i => ρ (b.repr (TateModule.map ℓ v₀ x) i) := by
    rw [h₁]
    funext i
    refine (RingHom.map_mulVec ρ (endMatrix b v) (fun j => b.repr x j) i).symm.trans ?_
    exact congrArg (fun z : Fin r → ℤ_[ℓ] => ρ (z i)) (LinearMap.toMatrix_mulVec_repr (v₁ := b) (v₂ := b) (TateModule.map ℓ v₀) x)
  rw [h₂, h₁, levelMap_repr, levelMap_repr] <;> rfl

theorem levelKernelCard (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M))
    (hcard : ∀ n : ℕ, Nat.card (tors M (ℓ ^ n)) = (ℓ ^ n) ^ r)
    (v : AddMonoid.End M) (n : ℕ) (B : Matrix (Fin r) (Fin r) ℤ)
    (hB : B.map (Int.castRingHom (ZMod (ℓ ^ n))) = (endMatrix b v).map (PadicInt.toZModPow n)) :
    Nat.card (mulVecMod (ℓ := ℓ) B n).ker = Nat.card (tors v.ker (ℓ ^ n)) := by
  let E := Equiv.ofBijective (levelMap b n) (levelMap_bijective b hcard n)
  have h₁ : (mulVecMod (ℓ := ℓ) B n).ker ≃ { x : tors M (ℓ ^ n) // v (x : M) = 0 } :=
    Equiv.subtypeEquiv E (fun c => by
      rw [AddMonoidHom.mem_ker]
      change (B.map (Int.castRingHom (ZMod (ℓ ^ n))) *ᵥ c = 0) ↔ v (levelMap b n c : M) = 0
      rw [hB]
      constructor
      · intro h
        rw [← levelMap_matrix b v n, h]
        simp [levelMap]
      · intro h
        apply (levelMap_bijective b hcard n).1
        apply Subtype.ext
        rw [levelMap_matrix b v n, h]
        simp [levelMap])
  let E' : { x : tors M (ℓ ^ n) // v (x : M) = 0 } ≃ tors v.ker (ℓ ^ n) :=
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, mem_tors.2 (Subtype.ext (mem_tors.1 x.1.2))⟩
      invFun := fun x => ⟨⟨x.1.1, mem_tors.2 (congrArg Subtype.val (mem_tors.1 x.2))⟩, x.1.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  exact Nat.card_congr (h₁.trans E')

theorem normIntEq {a d : ℤ} (ha : a ≠ 0) (hd : d ≠ 0)
    (h : a.natAbs.factorization ℓ = d.natAbs.factorization ℓ) :
    ‖(a : ℤ_[ℓ])‖ = ‖(d : ℤ_[ℓ])‖ := by
  let hℓ : ℓ.Prime := Fact.out
  have hv : padicValInt ℓ a = padicValInt ℓ d := by
    simpa only [padicValInt, Nat.factorization_def _ hℓ] using h
  rw [PadicInt.norm_intCast_eq_padic_norm, PadicInt.norm_intCast_eq_padic_norm,
    Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr ha),
    Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hd),
    Padic.valuation_intCast, Padic.valuation_intCast, hv]

theorem normDetEq_kernel (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M))
    (hcard : ∀ n : ℕ, Nat.card (tors M (ℓ ^ n)) = (ℓ ^ n) ^ r)
    (v : AddMonoid.End M) (hv : Nat.card v.ker ≠ 0) :
    ‖(endMatrix b v).det‖ = ‖(Nat.card v.ker : ℤ_[ℓ])‖ := by
  letI : Finite v.ker := Nat.finite_of_card_ne_zero hv
  have hℓ : ℓ.Prime := Fact.out
  let e := (Nat.card v.ker).factorization ℓ
  let n := e + 1
  let ρ : ℤ_[ℓ] →+* ZMod (ℓ ^ n) := PadicInt.toZModPow n
  let A := endMatrix b v
  let B : Matrix (Fin r) (Fin r) ℤ := (A.map ρ).map fun x => (x.val : ℤ)
  haveI : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have hB : B.map (Int.castRingHom (ZMod (ℓ ^ n))) = A.map ρ := by
    ext i j
    simp [B]
  have hc : Nat.card (mulVecMod (ℓ := ℓ) B n).ker = ℓ ^ e := by
    rw [levelKernelCard b hcard v n B hB]
    exact natCard_tors_pow_eq n (Nat.le_succ e)
  have hlt : Nat.card (mulVecMod (ℓ := ℓ) B n).ker < ℓ ^ n := by
    rw [hc]
    exact Nat.pow_lt_pow_right hℓ.one_lt (Nat.lt_succ_self e)
  obtain ⟨hdet, -, hdetCard⟩ := natCard_ker_mulVecMod_of_lt B n hlt
  have hfac : B.det.natAbs.factorization ℓ = e :=
    Nat.pow_right_injective hℓ.two_le (hdetCard.symm.trans hc)
  have hmod : ρ A.det = ρ (B.det : ℤ_[ℓ]) := by
    rw [ρ.map_det, map_intCast]
    change (A.map ρ).det = (Int.castRingHom (ZMod (ℓ ^ n))) B.det
    rw [RingHom.map_det]
    change (A.map ρ).det = (B.map (Int.castRingHom (ZMod (ℓ ^ n)))).det
    rw [hB]
  have hsmall : ‖A.det - (B.det : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(n : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    change ρ (A.det - (B.det : ℤ_[ℓ])) = 0
    rw [map_sub, hmod, sub_self]
  have hstrict : (ℓ : ℝ) ^ (-(n : ℤ)) < ‖(B.det : ℤ_[ℓ])‖ := by
    refine lt_of_not_ge fun hle => ?_
    have hdvd : ℓ ^ (e + 1) ∣ B.det.natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs]
      exact_mod_cast PadicInt.norm_int_le_pow_iff_dvd.1 hle
    exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.2 hdet) hℓ (hfac ▸ hdvd)
  have hnear : ‖A.det + (-(B.det : ℤ_[ℓ]))‖ < ‖-(B.det : ℤ_[ℓ])‖ := by
    simpa only [← sub_eq_add_neg, norm_neg] using hsmall.trans_lt hstrict
  have hsame : ‖A.det‖ = ‖(B.det : ℤ_[ℓ])‖ := by
    simpa only [norm_neg] using PadicInt.norm_eq_of_norm_add_lt_right hnear
  rw [hsame]
  have heq := normIntEq (ℓ := ℓ) hdet (Int.natCast_ne_zero.2 hv)
    (by simpa [e] using hfac)
  exact_mod_cast heq

theorem charpoly_eq_of_kernel_normForm
    (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M))
    (hcard : ∀ n : ℕ, Nat.card (tors M (ℓ ^ n)) = (ℓ ^ n) ^ r)
    (u : AddMonoid.End M) (p : ℕ) (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (χ : ℚ[X]) (hχ : χ.Monic) (hχr : χ.natDegree = r)
    (hker : ∀ R : ℤ[X], ¬ (p : ℤ) ∣ R.coeff 0 →
      (Nat.card (aeval u R).ker : ℚ) = Stacks.Polynomial.normForm χ R) :
    ((endMatrix b u).map (PadicInt.Coe.ringHom (p := ℓ))).charpoly =
      χ.map (algebraMap ℚ ℚ_[ℓ]) := by
  let ιZ : ℤ_[ℓ] →+* ℚ_[ℓ] := PadicInt.Coe.ringHom
  let ιQ : ℚ →+* ℚ_[ℓ] := algebraMap ℚ ℚ_[ℓ]
  let A := endMatrix b u
  let A' := A.map ιZ
  change A'.charpoly = χ.map ιQ
  refine Stacks.Polynomial.eq_of_norm_resultant_intPoly_eq p hp hpℓ
    (χ.map ιQ) A'.charpoly 1 (hχ.map _) (A'.charpoly_monic) ?_ one_ne_zero ?_
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_map_eq_of_injective ιQ.injective, hχr]
  · intro R hRp hres
    let R' := R.map (Int.castRingHom ℚ_[ℓ])
    let v : AddMonoid.End M := aeval u R
    have hRR : R' = (R.map (Int.castRingHom ℚ)).map ιQ := by
      rw [Polynomial.map_map]
      congr 1
    have hright : (χ.map ιQ).resultant R' = ιQ (Stacks.Polynomial.normForm χ R) := by
      rw [Stacks.Polynomial.normForm_eq_resultant hχ, hRR,
        natDegree_map_eq_of_injective ιQ.injective, natDegree_map_eq_of_injective ιQ.injective,
        resultant_map_map]
    have hAE : ιZ.mapMatrix (endMatrix b v) = aeval A' R' := by
      dsimp only [v]
      rw [← Polynomial.aeval_algHom_apply (endMatrix b) u R]
      exact Polynomial.map_aeval_eq_aeval_map (φ := Int.castRingHom ℚ_[ℓ])
        (ψ := ιZ.mapMatrix) (RingHom.ext_int _ _) R A
    have hdet : (aeval A' R').det = A'.charpoly.resultant R' := by
      rw [Stacks.Polynomial.det_aeval_eq_resultant_charpoly]
      simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hleft : A'.charpoly.resultant R' = ιZ (endMatrix b v).det := by
      rw [← hdet, ← hAE, ← RingHom.map_det]
    have hC : (Nat.card v.ker : ℚ) = Stacks.Polynomial.normForm χ R := hker R hRp
    change (1 * χ.map ιQ).resultant R' ≠ 0 at hres
    rw [one_mul, hright, ← hC] at hres
    have hn : Nat.card v.ker ≠ 0 := fun h0 => hres (by rw [h0, Nat.cast_zero, map_zero])
    change ‖A'.charpoly.resultant R'‖ = ‖(χ.map ιQ).resultant R'‖
    rw [hleft, hright, ← hC]
    change ‖((endMatrix b v).det : ℚ_[ℓ])‖ = ‖(Nat.card v.ker : ℚ_[ℓ])‖
    rw [PadicInt.norm_coe, normDetEq_kernel b hcard v hn]
    exact (PadicInt.norm_coe (Nat.card v.ker : ℤ_[ℓ])).symm

end
end DotTwoTateCharpoly

end Src_DotTwoTateCharpolyDraft
