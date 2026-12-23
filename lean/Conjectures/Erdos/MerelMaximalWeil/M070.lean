import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.PowersetCard
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.Sober
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M029
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M121

section Src_DotTwoChevalleyPort046

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.CurveModel_isProper_smooth_places_affineCover_glued

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IntermediateField AlgebraicCurve
  IsLocalRing
open AlgebraicCurve.CurveModel

noncomputable section

universe u

section ChartRings

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]

private theorem adjoin_inv_eq_adjoin (t : L) : K⟮t⁻¹⟯ = K⟮t⟯ := by
  refine le_antisymm ?_ ?_
  · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self K t))
  · refine adjoin_simple_le_iff.mpr ?_
    have h : t = (t⁻¹)⁻¹ := (inv_inv t).symm
    rw [h]
    exact inv_mem (by rw [← h]; exact mem_adjoin_simple_self K t⁻¹)

private scoped instance finiteDimensional_adjoin_inv (t : L) [FiniteDimensional K⟮t⟯ L] :
    FiniteDimensional K⟮t⁻¹⟯ L := by
  rw [adjoin_inv_eq_adjoin K t]; infer_instance

private scoped instance isSeparable_adjoin_inv (t : L) [Algebra.IsSeparable K⟮t⟯ L] :
    Algebra.IsSeparable K⟮t⁻¹⟯ L := by
  rw [adjoin_inv_eq_adjoin K t]; infer_instance

open scoped IntermediateField.algebraAdjoinAdjoin in
private scoped instance isDedekindDomain_chartRing_of_isSeparable (s : L) [FiniteDimensional K⟮s⟯ L]
    [Algebra.IsSeparable K⟮s⟯ L] : IsDedekindDomain (chartRing K ({s} : Set L)) :=
  IsIntegralClosure.isDedekindDomain (Algebra.adjoin K ({s} : Set L)) K⟮s⟯ L _

open scoped IntermediateField.algebraAdjoinAdjoin in
private scoped instance finite_chartRing_of_isSeparable (s : L) [FiniteDimensional K⟮s⟯ L]
    [Algebra.IsSeparable K⟮s⟯ L] :
    Module.Finite (Algebra.adjoin K ({s} : Set L)) (chartRing K ({s} : Set L)) :=
  IsIntegralClosure.finite (Algebra.adjoin K ({s} : Set L)) K⟮s⟯ L _

private scoped instance finiteType_chartRing_of_isSeparable (s : L) [FiniteDimensional K⟮s⟯ L]
    [Algebra.IsSeparable K⟮s⟯ L] : Algebra.FiniteType K (chartRing K ({s} : Set L)) :=
  (Algebra.FiniteType.adjoin_of_finite (R := K) (Set.finite_singleton s)).trans
    (inferInstance : Algebra.FiniteType (Algebra.adjoin K ({s} : Set L)) (chartRing K ({s} : Set
      L)))

private scoped instance isNoetherianRing_chartRing_of_isSeparable (s : L) [FiniteDimensional K⟮s⟯ L]
    [Algebra.IsSeparable K⟮s⟯ L] : IsNoetherianRing (chartRing K ({s} : Set L)) :=
  inferInstance

end ChartRings

section Glued

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L) [Fact (t ≠ 0)]

private theorem locallyOfFiniteType_gluedToBase_of_isSeparable [FiniteDimensional K⟮t⟯ L]
    [Algebra.IsSeparable K⟮t⟯ L] : LocallyOfFiniteType (gluedToBase K t) := by
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (P := @LocallyOfFiniteType.{u}) (Q := RingHom.FiniteType)
  have h₀' : LocallyOfFiniteType (ι₀ K t ≫ gluedToBase K t) := by
    rw [ι₀_gluedToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hInf' : LocallyOfFiniteType (ιInf K t ≫ gluedToBase K t) := by
    rw [ιInf_gluedToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (Scheme.IsLocallyDirected.openCover (Limits.span (f₀ K t) (fInf K t))) ?_
  rintro (_ | _ | _)
  · have key : (Scheme.IsLocallyDirected.openCover (Limits.span (f₀ K t) (fInf K t))).f none ≫
        gluedToBase K t = f₀ K t ≫ (ι₀ K t ≫ gluedToBase K t) := by
      change Limits.colimit.ι (Limits.span (f₀ K t) (fInf K t)) none ≫ gluedToBase K t = _
      rw [← Limits.colimit.w (Limits.span (f₀ K t) (fInf K t)) Limits.WalkingSpan.Hom.fst]
      erw [Category.assoc]
    erw [key]
    have := h₀'
    exact inferInstanceAs (LocallyOfFiniteType (f₀ K t ≫ (ι₀ K t ≫ gluedToBase K t)))
  · change LocallyOfFiniteType (ι₀ K t ≫ gluedToBase K t)
    exact h₀'
  · change LocallyOfFiniteType (ιInf K t ≫ gluedToBase K t)
    exact hInf'

private theorem isLocallyNoetherian_glued_of_isSeparable [FiniteDimensional K⟮t⟯ L]
    [Algebra.IsSeparable K⟮t⟯ L] : IsLocallyNoetherian (glued K t) := by
  refine (isLocallyNoetherian_iff_openCover (X := glued K t)
    (Scheme.IsLocallyDirected.openCover (Limits.span (f₀ K t) (fInf K t)))).mpr ?_
  rintro (_ | _ | _)
  · change IsLocallyNoetherian (XOverlap K t)
    have : IsNoetherianRing (chartRing K ({t, t⁻¹} : Set L)) := by
      let := (incl₀ K t).toRingHom.toAlgebra
      have := isLocalization_away_incl₀ K t (Fact.out : t ≠ 0)
      exact IsLocalization.isNoetherianRing (Submonoid.powers (tChart K t)) _ inferInstance
    infer_instance
  · change IsLocallyNoetherian (X₀ K t)
    infer_instance
  · change IsLocallyNoetherian (XInf K t)
    infer_instance

private theorem quasiSeparated_gluedToBase_of_isSeparable [FiniteDimensional K⟮t⟯ L]
    [Algebra.IsSeparable K⟮t⟯ L] : QuasiSeparated (gluedToBase K t) :=
  have _ := isLocallyNoetherian_glued_of_isSeparable K t
  QuasiSeparated.of_quasiSeparatedSpace _

private theorem hasLift_generic_of_mem_pullbackVS [FiniteDimensional K⟮t⟯ L]
    (S : ValuativeCommSq (gluedToBase K t))
    (φ : (glued K t).presheaf.stalk (genericPoint (glued K t)) ⟶ CommRingCat.of S.K)
    (s : L) (i : chartRing K ({s} : Set L) →ₐ[K] chartRing K ({t, t⁻¹} : Set L))
    (hi : ∀ a : chartRing K ({s} : Set L), (i a : L) = a)
    (ιA : Spec (CommRingCat.of (chartRing K ({s} : Set L))) ⟶ glued K t) [IsOpenImmersion ιA]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom i.toRingHom))]
    (comm : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ ιA = ιU K t)
    (h₁ : S.i₁ = Spec.map φ ≫ (glued K t).fromSpecStalk (genericPoint (glued K t)))
    (hs : s ∈ pullbackVS K t S φ) : S.commSq.HasLift := by
  have hK : ∀ a : K, algebraMap K L a ∈ pullbackVS K t S φ :=
    algebraMap_mem_pullbackVS K t S φ h₁
  let q : Spec (CommRingCat.of (chartRing K ({s} : Set L))) :=
    ⟨centre K s (pullbackVS K t S φ) hK hs, centre_isPrime K s (pullbackVS K t S φ) hK hs⟩
  refine hasLift_of_range K t S (genericPoint_specializes (ιA.base q)) φ h₁ fun u => ?_
  have hmem : (gluedFunctionFieldEquiv K t).symm
      (algebraMap ((glued K t).presheaf.stalk (ιA.base q)) (glued K t).functionField u) ∈
        pullbackVS K t S φ := by
    have hr : (gluedFunctionFieldEquiv K t).symm
        (algebraMap ((glued K t).presheaf.stalk (ιA.base q)) (glued K t).functionField u) ∈
        ((((gluedFunctionFieldEquiv K t).symm : (glued K t).functionField ≃+* L).toRingHom.comp
          (algebraMap ((glued K t).presheaf.stalk (ιA.base q)) (glued K t).functionField)).range :
            Set L) := ⟨u, rfl⟩
    rw [range_ffEquiv_symm_comp_algebraMap_stalk K t (chartRing K ({s} : Set L)) i hi ιA comm q]
      at hr
    obtain ⟨a, b, hb, e⟩ := hr
    rw [e]
    apply (pullbackVS K t S φ).mem_of_valuation_le_one
    have hb' : b ∉ centre K s (pullbackVS K t S φ) hK hs := hb
    rw [map_mul, map_inv₀, valuation_eq_one_of_not_mem_centre K s (pullbackVS K t S φ) hK hs hb',
      inv_one, mul_one]
    exact valuation_coe_le_one K s (pullbackVS K t S φ) hK hs a
  rw [mem_pullbackVS_iff, gL_ffEquiv_symm] at hmem
  exact hmem

private theorem hasLift_of_generic [FiniteDimensional K⟮t⟯ L]
    (S : ValuativeCommSq (gluedToBase K t))
    (hgen : S.i₁.base (IsLocalRing.closedPoint S.K) = genericPoint (glued K t)) :
    S.commSq.HasLift := by
  obtain ⟨φ, -, h₁⟩ := exists_eq_SpecMap_comp_fromSpecStalk K t S.i₁ hgen
  rcases (pullbackVS K t S φ).mem_or_inv_mem t with ht | ht
  · exact hasLift_generic_of_mem_pullbackVS K t S φ t (incl₀ K t) (fun a => coe_chartIncl K _ a)
      (ι₀ K t) rfl h₁ ht
  · exact hasLift_generic_of_mem_pullbackVS K t S φ t⁻¹ (inclInf K t)
      (fun a => coe_chartIncl K _ a) (ιInf K t) (glue_condition K t).symm h₁ ht

section Chart

variable (A : Subalgebra K L) (ιA : Spec (CommRingCat.of A) ⟶ glued K t) [IsOpenImmersion ιA]
  (ιA_toBase : ιA ≫ gluedToBase K t = Spec.map (CommRingCat.ofHom (algebraMap K A)))
  (S : ValuativeCommSq (gluedToBase K t)) (p : Spec (CommRingCat.of A))
  (φ : (glued K t).presheaf.stalk (ιA.base p) ⟶ CommRingCat.of S.K)

include ιA_toBase in
private theorem gA_mem_range_of_isMaximal [Algebra.FiniteType K A] [IsLocalHom φ.hom]
    [p.asIdeal.IsMaximal]
    (h₁ : S.i₁ = Spec.map φ ≫ (glued K t).fromSpecStalk (ιA.base p)) (a : A) :
    gA K t A ιA S p φ a ∈ (algebraMap S.R S.K).range := by
  let := Ideal.Quotient.field p.asIdeal
  have : Module.Finite K (A ⧸ p.asIdeal) := finite_of_finite_type_of_isJacobsonRing K _
  have : IsIntegrallyClosed S.R := GCDMonoid.toIsIntegrallyClosed
  let β : K →+* S.R := (Spec.preimage S.i₂).hom
  let gbar : A ⧸ p.asIdeal →+* S.K :=
    Ideal.Quotient.lift p.asIdeal (gA K t A ιA S p φ) (gA_eq_zero K t A ιA S p φ)
  have hg : gA K t A ιA S p φ a = gbar (Ideal.Quotient.mk p.asIdeal a) :=
    (Ideal.Quotient.lift_mk _ _ _).symm
  have hcomp : (algebraMap S.R S.K).comp β = gbar.comp (algebraMap K (A ⧸ p.asIdeal)) := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.lift_mk]
    exact (gA_algebraMap K t A ιA ιA_toBase S p φ h₁ c).symm
  obtain ⟨f, hf, hfa⟩ : IsIntegral K (Ideal.Quotient.mk p.asIdeal a) :=
    Algebra.IsIntegral.isIntegral _
  have hint : IsIntegral S.R (gA K t A ιA S p φ a) := by
    refine ⟨f.map β, hf.map β, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, hg, ← Polynomial.hom_eval₂]
    change gbar (Polynomial.eval₂ (algebraMap K (A ⧸ p.asIdeal)) _ f) = 0
    rw [hfa, map_zero]
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hint

include ιA_toBase in
private theorem mem_range_of_isMaximal [Algebra.FiniteType K A] [IsLocalHom φ.hom]
    [p.asIdeal.IsMaximal]
    (h₁ : S.i₁ = Spec.map φ ≫ (glued K t).fromSpecStalk (ιA.base p))
    (x : (glued K t).presheaf.stalk (ιA.base p)) : φ x ∈ (algebraMap S.R S.K).range := by
  obtain ⟨y, rfl⟩ : ∃ y, (stalkChartEquiv K t A ιA p).symm y = x :=
    ⟨stalkChartEquiv K t A ιA p x, RingEquiv.symm_apply_apply _ _⟩
  change φA K t A ιA S p φ y ∈ _
  let : Algebra A ((Spec (CommRingCat.of A)).presheaf.stalk p) :=
    AlgebraicGeometry.StructureSheaf.stalkAlgebra A p
  let : IsLocalization.AtPrime ((Spec (CommRingCat.of A)).presheaf.stalk p) p.asIdeal :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk A p
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl y
  obtain ⟨c, hc⟩ := exists_gA_mul_gA_eq_one K t A ιA S p φ b b.2
  have hspec := congrArg (φA K t A ιA S p φ)
    (IsLocalization.mk'_spec ((Spec (CommRingCat.of A)).presheaf.stalk p) a b)
  rw [map_mul] at hspec
  have hspec' : φA K t A ιA S p φ (IsLocalization.mk' _ a b) * gA K t A ιA S p φ b =
      gA K t A ιA S p φ a := hspec
  have key : φA K t A ιA S p φ (IsLocalization.mk' _ a b) =
      gA K t A ιA S p φ a * gA K t A ιA S p φ c := by
    calc φA K t A ιA S p φ (IsLocalization.mk' _ a b)
        = φA K t A ιA S p φ (IsLocalization.mk' _ a b) *
            (gA K t A ιA S p φ b * gA K t A ιA S p φ c) := by rw [hc, mul_one]
      _ = (φA K t A ιA S p φ (IsLocalization.mk' _ a b) * gA K t A ιA S p φ b) *
            gA K t A ιA S p φ c := by ring
      _ = gA K t A ιA S p φ a * gA K t A ιA S p φ c := by rw [hspec']
  rw [key]
  exact Subring.mul_mem _ (gA_mem_range_of_isMaximal K t A ιA ιA_toBase S p φ h₁ a)
    (gA_mem_range_of_isMaximal K t A ιA ιA_toBase S p φ h₁ c)

end Chart

private theorem hasLift_closed_of_isMaximal (A : Subalgebra K L) [Algebra.FiniteType K A]
    (ιA : Spec (CommRingCat.of A) ⟶ glued K t) [IsOpenImmersion ιA]
    (ιA_toBase : ιA ≫ gluedToBase K t = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (S : ValuativeCommSq (gluedToBase K t)) (p : Spec (CommRingCat.of A))
    (hp : S.i₁.base (IsLocalRing.closedPoint S.K) = ιA.base p) (hmax : p.asIdeal.IsMaximal) :
    S.commSq.HasLift := by
  obtain ⟨φ, hloc, h₁⟩ := exists_eq_SpecMap_comp_fromSpecStalk K t S.i₁ hp
  have := hloc
  have := hmax
  exact hasLift_of_range K t S (specializes_refl _) φ h₁ fun _ =>
    mem_range_of_isMaximal K t A ιA ιA_toBase S p φ h₁ _

private theorem valuativeCriterion_existence_of_isSeparable [FiniteDimensional K⟮t⟯ L]
    [Algebra.IsSeparable K⟮t⟯ L] : ValuativeCriterion.Existence (gluedToBase K t) := by
  intro S
  rcases mem_range_ι₀_or_mem_range_ιInf K t (S.i₁.base (IsLocalRing.closedPoint S.K)) with
    ⟨p, hp⟩ | ⟨q, hq⟩
  · by_cases hbot : p.asIdeal = ⊥
    · refine hasLift_of_generic K t S ?_
      have hη : p = genericPoint (X₀ K t) := by
        rw [genericPoint_eq_bot_of_affine]; exact PrimeSpectrum.ext hbot
      rw [← hp, hη]
      exact genericPoint_eq_of_isOpenImmersion (ι₀ K t)
    · exact hasLift_closed_of_isMaximal K t (chartRing K ({t} : Set L)) (ι₀ K t)
        (ι₀_gluedToBase K t) S p hp.symm (Ideal.IsPrime.isMaximal p.isPrime hbot)
  · by_cases hbot : q.asIdeal = ⊥
    · refine hasLift_of_generic K t S ?_
      have hη : q = genericPoint (XInf K t) := by
        rw [genericPoint_eq_bot_of_affine]; exact PrimeSpectrum.ext hbot
      rw [← hq, hη]
      exact genericPoint_eq_of_isOpenImmersion (ιInf K t)
    · exact hasLift_closed_of_isMaximal K t (chartRing K ({t⁻¹} : Set L)) (ιInf K t)
        (ιInf_gluedToBase K t) S q hq.symm (Ideal.IsPrime.isMaximal q.isPrime hbot)

private theorem isProper_gluedToBase_of_isSeparable [FiniteDimensional K⟮t⟯ L]
    [Algebra.IsSeparable K⟮t⟯ L] : IsProper (gluedToBase K t) :=
  have _ := quasiSeparated_gluedToBase_of_isSeparable K t
  have _ := locallyOfFiniteType_gluedToBase_of_isSeparable K t
  IsProper.of_valuativeCriterion (gluedToBase K t)
    ((ValuativeCriterion.iff).mpr
      ⟨valuativeCriterion_existence_of_isSeparable K t, valuativeCriterion_uniqueness K t⟩)

end Glued

namespace S7A8SM

open CategoryTheory
open AlgebraicGeometry
open Polynomial
open Algebra
open IntermediateField
open AlgebraicCurve.CurveModel
open scoped AlgebraicCurve.CurveModel
open scoped IntermediateField.algebraAdjoinAdjoin

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]

section OneGenerator

variable (s : L) [FiniteDimensional ↥K⟮s⟯ L] [Algebra.IsSeparable ↥K⟮s⟯ L]

private scoped instance isDedekindDomain_chartRing_sm : IsDedekindDomain ↥(chartRing K ({s} : Set
  L)) :=
  IsIntegralClosure.isDedekindDomain (Algebra.adjoin K ({s} : Set L)) ↥K⟮s⟯ L _

private scoped instance finite_chartRing_sm :
    Module.Finite ↥(Algebra.adjoin K ({s} : Set L)) ↥(chartRing K ({s} : Set L)) :=
  IsIntegralClosure.finite (Algebra.adjoin K ({s} : Set L)) ↥K⟮s⟯ L _

private scoped instance isFractionRing_chartRing_sm : IsFractionRing ↥(chartRing K ({s} : Set L)) L
  :=
  IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin K ({s} : Set L)) ↥K⟮s⟯ L _

private scoped instance finiteType_chartRing_sm : Algebra.FiniteType K ↥(chartRing K ({s} : Set L))
  :=
  (Algebra.FiniteType.adjoin_of_finite (R := K) (Set.finite_singleton s)).trans
    (inferInstance :
      Algebra.FiniteType ↥(Algebra.adjoin K ({s} : Set L)) ↥(chartRing K ({s} : Set L)))

private scoped instance chartRing_finitePresentation' : FinitePresentation K ↥(chartRing K ({s} :
  Set L)) :=
  (Algebra.FinitePresentation.of_finiteType (R := K)).mp inferInstance

noncomputable local instance localQuotientField {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] :
    Field (R ⧸ I) :=
  Ideal.Quotient.field I

set_option synthInstance.maxHeartbeats 120000 in
private theorem formallySmooth_chartRing_localization_closed' [PerfectField K]
    (𝔪 : Ideal ↥(chartRing K ({s} : Set L))) [𝔪.IsPrime] (h𝔪 : 𝔪 ≠ ⊥) :
    FormallySmooth K (Localization.AtPrime 𝔪) := by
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
  have : Module.Finite K (K[X] ⧸ 𝔪.under K[X]) :=
    finite_of_finite_type_of_isJacobsonRing K _
  have : Algebra.IsAlgebraic K (K[X] ⧸ 𝔪.under K[X]) := Algebra.IsAlgebraic.of_finite K _
  have : PerfectField (K[X] ⧸ 𝔪.under K[X]) := Algebra.IsAlgebraic.perfectField (K := K)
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

private theorem formallySmooth_chartRing_localization_bot' [PerfectField K] :
    FormallySmooth K (Localization.AtPrime (⊥ : Ideal ↥(chartRing K ({s} : Set L)))) := by
  let A := chartRing K ({s} : Set L)
  have heq : (⊥ : Ideal A).primeCompl = nonZeroDivisors A := by
    ext x; simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have : IsLocalization (⊥ : Ideal A).primeCompl L :=
    heq.symm ▸ (inferInstance : IsFractionRing A L)
  let e : L ≃ₐ[K] Localization.AtPrime (⊥ : Ideal A) :=
    (IsLocalization.algEquiv (⊥ : Ideal A).primeCompl L _).restrictScalars K
  have : EssFiniteType (↥A) L :=
    EssFiniteType.of_isLocalization (S := L) (nonZeroDivisors (A : Type u))
  have : EssFiniteType K L := EssFiniteType.comp K (↥A) L
  exact FormallySmooth.of_equiv e

private theorem chartRing_isSmoothAt' [PerfectField K] (𝔭 : Ideal ↥(chartRing K ({s} : Set L)))
    [𝔭.IsPrime] : IsSmoothAt K 𝔭 := by
  rcases eq_or_ne 𝔭 ⊥ with rfl | h𝔭
  · exact formallySmooth_chartRing_localization_bot' K s
  · exact formallySmooth_chartRing_localization_closed' K s 𝔭 h𝔭

omit [FiniteDimensional ↥K⟮s⟯ L] in
private theorem rank_kaehler_eq_one_of_finite_adjoin' (hs : Transcendental K s) :
    Module.rank L Ω[L⁄K] = 1 := by
  have : FormallyEtale (↥K⟮s⟯) L := FormallyEtale.of_isSeparable (↥K⟮s⟯) L
  have e := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (↥K⟮s⟯) L).symm
  rw [e.rank_eq, Module.rank_baseChange, rank_kaehler_intermediateField_adjoin_single K s hs,
    Cardinal.lift_one]

private theorem rank_kaehler_chartRing_localization_away_eq_one' (hs : Transcendental K s)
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
  exact_mod_cast rank_kaehler_eq_one_of_finite_adjoin' K s hs

private theorem formallySmooth_chartRing' [PerfectField K] :
    FormallySmooth K ↥(chartRing K ({s} : Set L)) := by
  rw [← smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  exact fun 𝔭 => chartRing_isSmoothAt' K s 𝔭.asIdeal

private theorem locally_isStandardSmoothOfRelativeDimension_one_chartRing' [PerfectField K]
    (hs : Transcendental K s) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap K ↥(chartRing K ({s} : Set L))) := by
  have : Algebra.Smooth K (chartRing K ({s} : Set L)) :=
    { formallySmooth := formallySmooth_chartRing' K s
      finitePresentation := chartRing_finitePresentation' K s }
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
    (rank_kaehler_chartRing_localization_away_eq_one' K s hs t ht0)

private theorem smoothOfRelativeDimension_one_Spec_chartRing' [PerfectField K] (hs : Transcendental
  K s) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K ↥(chartRing K ({s} : Set L))))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact locally_isStandardSmoothOfRelativeDimension_one_chartRing' K s hs

end OneGenerator

private theorem smoothOfRelativeDimension_one_gluedToBase' [PerfectField K] (t : L) [Fact (t ≠ 0)]
    (ht : Transcendental K t) [FiniteDimensional ↥K⟮t⟯ L] [Algebra.IsSeparable ↥K⟮t⟯ L]
    [FiniteDimensional ↥K⟮t⁻¹⟯ L] [Algebra.IsSeparable ↥K⟮t⁻¹⟯ L] :
    SmoothOfRelativeDimension 1 (gluedToBase K t) :=
  smoothOfRelativeDimension_one_gluedToBase_of_charts K t
    (smoothOfRelativeDimension_one_Spec_chartRing' K t ht)
    (smoothOfRelativeDimension_one_Spec_chartRing' K t⁻¹ fun h => ht (IsAlgebraic.inv_iff.mp h))

end S7A8SM

namespace S7bP

section Packaging

open IntermediateField IsDedekindDomain

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L) [Fact (t ≠ 0)]

section OneGenerator

open scoped AlgebraicCurve.CurveModel

variable (s : L) [FiniteDimensional ↥K⟮s⟯ L] [Algebra.IsSeparable ↥K⟮s⟯ L]

open scoped IntermediateField.algebraAdjoinAdjoin in
private scoped instance isDedekindDomain_chartRing' : IsDedekindDomain ↥(CurveModel.chartRing K
  ({s} : Set L)) :=
  IsIntegralClosure.isDedekindDomain (Algebra.adjoin K ({s} : Set L)) ↥K⟮s⟯ L _

open scoped IntermediateField.algebraAdjoinAdjoin in
private scoped instance finite_chartRing' :
    Module.Finite ↥(Algebra.adjoin K ({s} : Set L)) ↥(CurveModel.chartRing K ({s} : Set L)) :=
  IsIntegralClosure.finite (Algebra.adjoin K ({s} : Set L)) ↥K⟮s⟯ L _

open scoped IntermediateField.algebraAdjoinAdjoin in
private scoped instance isFractionRing_chartRing' : IsFractionRing ↥(CurveModel.chartRing K ({s} :
  Set L)) L :=
  IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin K ({s} : Set L)) ↥K⟮s⟯ L _

private scoped instance finiteType_chartRing' : Algebra.FiniteType K ↥(CurveModel.chartRing K ({s}
  : Set L)) :=
  (Algebra.FiniteType.adjoin_of_finite (R := K) (Set.finite_singleton s)).trans
    (inferInstance :
      Algebra.FiniteType ↥(Algebra.adjoin K ({s} : Set L)) ↥(CurveModel.chartRing K ({s} : Set L)))

private scoped instance isNoetherianRing_chartRing' : IsNoetherianRing ↥(CurveModel.chartRing K
  ({s} : Set L)) :=
  inferInstance

private theorem isMaximal_iff_ne_bot' (hs : Transcendental K s)
    (𝔭 : Ideal ↥(CurveModel.chartRing K ({s} : Set L))) [𝔭.IsPrime] : 𝔭.IsMaximal ↔ 𝔭 ≠ ⊥ :=
  ⟨fun h => Ring.ne_bot_of_isMaximal_of_not_isField h (CurveModel.not_isField_chartRing K s hs),
   fun h => Ideal.IsPrime.isMaximal inferInstance h⟩

variable {K}

private def primeOfValuationSubring' (O : ValuationSubring L) (hK : ∀ a : K, algebraMap K L a ∈ O)
    (hs : s ∈ O) (hO : O ≠ ⊤) : HeightOneSpectrum ↥(CurveModel.chartRing K ({s} : Set L)) :=
  ⟨CurveModel.centre K s O hK hs, inferInstance, CurveModel.centre_ne_bot K s O hK hs hO⟩

private theorem valuationSubringAtPrime_le' (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) (hs : s ∈ O) (hO : O ≠ ⊤) :
    HeightOneSpectrum.valuationSubringAtPrime L (primeOfValuationSubring' s O hK hs hO) ≤ O := by
  intro x hx
  have hx' : ∃ (a b : ↥(CurveModel.chartRing K ({s} : Set L)))
      (_ : b ∈ (CurveModel.centre K s O hK hs).primeCompl),
      x = algebraMap _ L a * (algebraMap _ L b)⁻¹ := hx
  obtain ⟨a, b, hb, rfl⟩ := hx'
  apply O.mem_of_valuation_le_one
  rw [map_mul, map_inv₀, show O.valuation (algebraMap _ L b) = 1 from
    CurveModel.valuation_eq_one_of_not_mem_centre K s O hK hs hb, inv_one, mul_one]
  exact CurveModel.valuation_coe_le_one K s O hK hs a

private theorem valuationSubringAtPrime_primeOfValuationSubring' (O : ValuationSubring L)
    (hK : ∀ a : K, algebraMap K L a ∈ O) (hs : s ∈ O) (hO : O ≠ ⊤) :
    HeightOneSpectrum.valuationSubringAtPrime L (primeOfValuationSubring' s O hK hs hO) = O :=
  ValuationSubring.eq_of_le_of_ne_top _ (valuationSubringAtPrime_le' s O hK hs hO) hO

private theorem exists_ofHeightOneSpectrum_eq' (v : Place K L) (hs : s ∈ v.toValuationSubring) :
    ∃ 𝔭 : HeightOneSpectrum ↥(CurveModel.chartRing K ({s} : Set L)),
      Place.ofHeightOneSpectrum (K := K) 𝔭 = v := by
  refine ⟨primeOfValuationSubring' s v.toValuationSubring v.algebraMap_mem' hs v.ne_top', ?_⟩
  apply Place.ext
  rw [Place.ofHeightOneSpectrum_toValuationSubring,
    ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact valuationSubringAtPrime_primeOfValuationSubring' s _ _ hs _

private theorem mem_ofHeightOneSpectrum' (𝔭 : HeightOneSpectrum ↥(CurveModel.chartRing K ({s} : Set
  L))) :
    s ∈ (Place.ofHeightOneSpectrum (K := K) (F := L) 𝔭).toValuationSubring := by
  rw [Place.ofHeightOneSpectrum_toValuationSubring, Valuation.mem_valuationSubring_iff]
  exact 𝔭.valuation_le_one (K := L)
    (⟨s, CurveModel.subset_chartRing K ({s} : Set L) (Set.mem_singleton s)⟩ :
      ↥(CurveModel.chartRing K ({s} : Set L)))

private theorem ofHeightOneSpectrum_injective' :
    Function.Injective
      (Place.ofHeightOneSpectrum (K := K) (F := L) (R := ↥(CurveModel.chartRing K ({s} : Set L))))
        := by
  intro 𝔭 𝔮 h
  have hv := congrArg Place.toValuationSubring h
  simp only [Place.ofHeightOneSpectrum_toValuationSubring] at hv
  have hequiv := (Valuation.isEquiv_iff_valuationSubring _ _).mpr hv
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
  exact hequiv.lt_one_iff_lt_one

variable (K)

end OneGenerator

section PlaceDictionary

variable [FiniteDimensional ↥K⟮t⟯ L] [Algebra.IsSeparable ↥K⟮t⟯ L]

private scoped instance locallyOfFiniteType_gluedToBase' : LocallyOfFiniteType
  (CurveModel.gluedToBase K t) := by
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (P := @LocallyOfFiniteType.{u}) (Q := RingHom.FiniteType)
  have h₀' : LocallyOfFiniteType (CurveModel.ι₀ K t ≫ CurveModel.gluedToBase K t) := by
    rw [CurveModel.ι₀_gluedToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hInf' : LocallyOfFiniteType (CurveModel.ιInf K t ≫ CurveModel.gluedToBase K t) := by
    rw [CurveModel.ιInf_gluedToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (Scheme.IsLocallyDirected.openCover (span (CurveModel.f₀ K t) (CurveModel.fInf K t))) ?_
  rintro (_ | _ | _)
  · have key : (Scheme.IsLocallyDirected.openCover (span (CurveModel.f₀ K t) (CurveModel.fInf K
      t))).f none ≫
        CurveModel.gluedToBase K t = CurveModel.f₀ K t ≫ (CurveModel.ι₀ K t ≫
          CurveModel.gluedToBase K t) := by
      change colimit.ι (span (CurveModel.f₀ K t) (CurveModel.fInf K t)) none ≫
        CurveModel.gluedToBase K t = _
      rw [← colimit.w (span (CurveModel.f₀ K t) (CurveModel.fInf K t)) WalkingSpan.Hom.fst]
      erw [Category.assoc]
    erw [key]
    have := h₀'
    exact inferInstanceAs
      (LocallyOfFiniteType (CurveModel.f₀ K t ≫ (CurveModel.ι₀ K t ≫ CurveModel.gluedToBase K t)))
  · change LocallyOfFiniteType (CurveModel.ι₀ K t ≫ CurveModel.gluedToBase K t)
    exact h₀'
  · change LocallyOfFiniteType (CurveModel.ιInf K t ≫ CurveModel.gluedToBase K t)
    exact hInf'

private scoped instance jacobsonSpace_glued' : JacobsonSpace (CurveModel.glued K t) :=
  LocallyOfFiniteType.jacobsonSpace (CurveModel.gluedToBase K t)

private theorem ι₀_mem_closedPoints_iff' (x : CurveModel.X₀ K t) :
    (CurveModel.ι₀ K t).base x ∈ closedPoints (CurveModel.glued K t) ↔ x ∈ closedPoints
      (CurveModel.X₀ K t) := by
  rw [← Set.mem_preimage, (CurveModel.ι₀ K t).isOpenEmbedding.preimage_closedPoints]

private theorem ιInf_mem_closedPoints_iff' (x : CurveModel.XInf K t) :
    (CurveModel.ιInf K t).base x ∈ closedPoints (CurveModel.glued K t) ↔
      x ∈ closedPoints (CurveModel.XInf K t) := by
  rw [← Set.mem_preimage, (CurveModel.ιInf K t).isOpenEmbedding.preimage_closedPoints]

private def primeOfι₀' (ht : Transcendental K t) (x₀ : CurveModel.X₀ K t)
    (hx : (CurveModel.ι₀ K t).base x₀ ∈ closedPoints (CurveModel.glued K t)) :
    HeightOneSpectrum ↥(CurveModel.chartRing K ({t} : Set L)) := by
  let _ : x₀.asIdeal.IsPrime := x₀.isPrime
  exact ⟨x₀.asIdeal, x₀.isPrime,
    (isMaximal_iff_ne_bot' K t ht _).mp ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x₀).mp
      ((ι₀_mem_closedPoints_iff' K t x₀).mp hx))⟩

private def primeOfιInf' (ht : Transcendental K t) (xi : CurveModel.XInf K t)
    (hx : (CurveModel.ιInf K t).base xi ∈ closedPoints (CurveModel.glued K t)) :
    HeightOneSpectrum ↥(CurveModel.chartRing K ({t⁻¹} : Set L)) := by
  let _ : xi.asIdeal.IsPrime := xi.isPrime
  exact ⟨xi.asIdeal, xi.isPrime,
    (isMaximal_iff_ne_bot' K t⁻¹ (CurveModel.transcendental_inv K t ht) _).mp
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal xi).mp
        ((ιInf_mem_closedPoints_iff' K t xi).mp hx))⟩

open scoped Classical in
private def gluedPlaceOfPoint' (ht : Transcendental K t) (x : closedPoints (CurveModel.glued K t))
  : Place K L :=
  if h : x.1 ∈ Set.range (CurveModel.ι₀ K t).base then
    Place.ofHeightOneSpectrum (K := K)
      (primeOfι₀' K t ht (Classical.choose h) (by rw [Classical.choose_spec h]; exact x.2))
  else
    Place.ofHeightOneSpectrum (K := K)
      (primeOfιInf' K t ht (Classical.choose (CurveModel.mem_range_ιInf_of_not_mem_range_ι₀ K t h))
        (by
          rw [Classical.choose_spec (CurveModel.mem_range_ιInf_of_not_mem_range_ι₀ K t h)]
          exact x.2))

private theorem gluedPlaceOfPoint'_ι₀ (ht : Transcendental K t) (x₀ : CurveModel.X₀ K t)
    (hx : (CurveModel.ι₀ K t).base x₀ ∈ closedPoints (CurveModel.glued K t)) :
    gluedPlaceOfPoint' K t ht ⟨(CurveModel.ι₀ K t).base x₀, hx⟩ =
      Place.ofHeightOneSpectrum (K := K) (primeOfι₀' K t ht x₀ hx) := by
  have h : (CurveModel.ι₀ K t).base x₀ ∈ Set.range (CurveModel.ι₀ K t).base := ⟨x₀, rfl⟩
  have hc : Classical.choose h = x₀ :=
    (CurveModel.ι₀ K t).isOpenEmbedding.injective (Classical.choose_spec h)
  have key : ∀ (y : CurveModel.X₀ K t) (hy) (_ : y = x₀),
      primeOfι₀' K t ht y hy = primeOfι₀' K t ht x₀ hx := by
    rintro y hy rfl; rfl
  unfold gluedPlaceOfPoint'
  rw [dite_eq_left h, key _ _ hc]

private theorem gluedPlaceOfPoint'_of_not_mem (ht : Transcendental K t) (x : closedPoints
  (CurveModel.glued K t))
    (h : x.1 ∉ Set.range (CurveModel.ι₀ K t).base) (xi : CurveModel.XInf K t)
    (hxi : (CurveModel.ιInf K t).base xi = x.1) :
    gluedPlaceOfPoint' K t ht x =
      Place.ofHeightOneSpectrum (K := K) (primeOfιInf' K t ht xi (by rw [hxi]; exact x.2)) := by
  have hc : Classical.choose (CurveModel.mem_range_ιInf_of_not_mem_range_ι₀ K t h) = xi :=
    (CurveModel.ιInf K t).isOpenEmbedding.injective
      ((Classical.choose_spec (CurveModel.mem_range_ιInf_of_not_mem_range_ι₀ K t h)).trans hxi.symm)
  have key : ∀ (y : CurveModel.XInf K t) (hy) (_ : y = xi),
      primeOfιInf' K t ht y hy = primeOfιInf' K t ht xi (by rw [hxi]; exact x.2) := by
    rintro y hy rfl; rfl
  unfold gluedPlaceOfPoint'
  rw [dite_eq_right h, key _ _ hc]

private theorem t_mem_of_ι₀' (ht : Transcendental K t) (x₀ : CurveModel.X₀ K t) (hx) :
    t ∈ (Place.ofHeightOneSpectrum (K := K) (primeOfι₀' K t ht x₀ hx)).toValuationSubring :=
  mem_ofHeightOneSpectrum' t _

private theorem t_not_mem_of_ιInf' (ht : Transcendental K t) (xi : CurveModel.XInf K t) (hx)
    (hxi : CurveModel.tInvChart K t ∈ xi.asIdeal) :
    t ∉ (Place.ofHeightOneSpectrum (K := K) (primeOfιInf' K t ht xi hx)).toValuationSubring := by
  intro htmem
  set 𝔮 := primeOfιInf' K t ht xi hx
  have h1 : 𝔮.valuation L ((CurveModel.tInvChart K t : ↥(CurveModel.chartRing K ({t⁻¹} : Set L))) :
    L) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) 𝔮 (CurveModel.tInvChart K t)).mpr
      (by simpa [𝔮, primeOfιInf'] using hxi)
  have h2 : 𝔮.valuation L t ≤ 1 := by
    rwa [Place.ofHeightOneSpectrum_toValuationSubring, Valuation.mem_valuationSubring_iff]
      at htmem
  have h3 : 𝔮.valuation L (t * t⁻¹) < 1 := by
    rw [map_mul]
    calc 𝔮.valuation L t * 𝔮.valuation L t⁻¹
        ≤ 1 * 𝔮.valuation L t⁻¹ := mul_le_mul' h2 le_rfl
      _ = 𝔮.valuation L ((CurveModel.tInvChart K t : ↥(CurveModel.chartRing K ({t⁻¹} : Set L))) :
        L) := by
          rw [one_mul, CurveModel.coe_tInvChart]
      _ < 1 := h1
  rw [mul_inv_cancel₀ (Fact.out : t ≠ 0), map_one] at h3
  exact lt_irrefl _ h3

private theorem gluedPlaceOfPoint'_injective (ht : Transcendental K t) :
    Function.Injective (gluedPlaceOfPoint' K t ht) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  by_cases h₁ : x ∈ Set.range (CurveModel.ι₀ K t).base <;>
    by_cases h₂ : y ∈ Set.range (CurveModel.ι₀ K t).base
  · obtain ⟨x₀, rfl⟩ := h₁
    obtain ⟨y₀, rfl⟩ := h₂
    rw [gluedPlaceOfPoint'_ι₀, gluedPlaceOfPoint'_ι₀] at hxy
    have h' := ofHeightOneSpectrum_injective' t hxy
    have hxy' : x₀ = y₀ := PrimeSpectrum.ext (by
      simpa [primeOfι₀'] using congrArg HeightOneSpectrum.asIdeal h')
    subst hxy'
    rfl
  · exfalso
    obtain ⟨x₀, rfl⟩ := h₁
    obtain ⟨yi, hyi⟩ := CurveModel.mem_range_ιInf_of_not_mem_range_ι₀ K t h₂
    rw [gluedPlaceOfPoint'_ι₀, gluedPlaceOfPoint'_of_not_mem K t ht ⟨y, hy⟩ h₂ yi hyi] at hxy
    refine t_not_mem_of_ιInf' K t ht yi _ (CurveModel.tInvChart_mem_of_not_mem_range K t yi ?_)
      (hxy ▸ t_mem_of_ι₀' K t ht x₀ hx)
    rwa [hyi]
  · exfalso
    obtain ⟨y₀, rfl⟩ := h₂
    obtain ⟨xi, hxi⟩ := CurveModel.mem_range_ιInf_of_not_mem_range_ι₀ K t h₁
    rw [gluedPlaceOfPoint'_ι₀, gluedPlaceOfPoint'_of_not_mem K t ht ⟨x, hx⟩ h₁ xi hxi] at hxy
    refine t_not_mem_of_ιInf' K t ht xi _ (CurveModel.tInvChart_mem_of_not_mem_range K t xi ?_)
      (hxy ▸ t_mem_of_ι₀' K t ht y₀ hy)
    rwa [hxi]
  · obtain ⟨xi, hxi⟩ := CurveModel.mem_range_ιInf_of_not_mem_range_ι₀ K t h₁
    obtain ⟨yi, hyi⟩ := CurveModel.mem_range_ιInf_of_not_mem_range_ι₀ K t h₂
    rw [gluedPlaceOfPoint'_of_not_mem K t ht ⟨x, hx⟩ h₁ xi hxi,
      gluedPlaceOfPoint'_of_not_mem K t ht ⟨y, hy⟩ h₂ yi hyi] at hxy
    have h' := ofHeightOneSpectrum_injective' t⁻¹ hxy
    have hxy' : xi = yi := PrimeSpectrum.ext (by
      simpa [primeOfιInf'] using congrArg HeightOneSpectrum.asIdeal h')
    subst hxy'
    exact Subtype.ext (hxi.symm.trans hyi)

private theorem gluedPlaceOfPoint'_surjective (ht : Transcendental K t) :
    Function.Surjective (gluedPlaceOfPoint' K t ht) := by
  intro v
  by_cases hv : t ∈ v.toValuationSubring
  · obtain ⟨𝔭, h𝔭⟩ := exists_ofHeightOneSpectrum_eq' t v hv
    let x₀ : CurveModel.X₀ K t := ⟨𝔭.asIdeal, 𝔭.isPrime⟩
    have hx₀ : x₀ ∈ closedPoints (CurveModel.X₀ K t) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal x₀).mpr 𝔭.isMaximal
    refine ⟨⟨(CurveModel.ι₀ K t).base x₀, (ι₀_mem_closedPoints_iff' K t x₀).mpr hx₀⟩, ?_⟩
    rw [gluedPlaceOfPoint'_ι₀, ← h𝔭]
    congr 1
  · have hv' : t⁻¹ ∈ v.toValuationSubring := (v.toValuationSubring.mem_or_inv_mem t).resolve_left hv
    obtain ⟨𝔮, h𝔮⟩ := exists_ofHeightOneSpectrum_eq' t⁻¹ v hv'
    let xi : CurveModel.XInf K t := ⟨𝔮.asIdeal, 𝔮.isPrime⟩
    have hxi : xi ∈ closedPoints (CurveModel.XInf K t) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal xi).mpr 𝔮.isMaximal
    have hmem : CurveModel.tInvChart K t ∈ xi.asIdeal := by
      change CurveModel.tInvChart K t ∈ 𝔮.asIdeal
      rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
      have hvt : ¬ 𝔮.valuation L t ≤ 1 := by
        rwa [← Valuation.mem_valuationSubring_iff,
          ← Place.ofHeightOneSpectrum_toValuationSubring (K := K) 𝔮, h𝔮]
      have hprod : 𝔮.valuation L ((CurveModel.tInvChart K t : ↥(CurveModel.chartRing K ({t⁻¹} : Set
        L))) : L) *
          𝔮.valuation L t = 1 := by
        rw [← map_mul, CurveModel.coe_tInvChart, inv_mul_cancel₀ (Fact.out : t ≠ 0), map_one]
      by_contra hge
      have hge' : 1 ≤ 𝔮.valuation L ((CurveModel.tInvChart K t : ↥(CurveModel.chartRing K ({t⁻¹} :
        Set L))) : L) :=
        not_lt.mp hge
      have : (1 : WithZero (Multiplicative ℤ)) < 1 :=
        calc (1 : WithZero (Multiplicative ℤ)) < 𝔮.valuation L t := not_le.mp hvt
          _ = 1 * 𝔮.valuation L t := (one_mul _).symm
          _ ≤ 𝔮.valuation L ((CurveModel.tInvChart K t : ↥(CurveModel.chartRing K ({t⁻¹} : Set L)))
            : L) *
                𝔮.valuation L t := mul_le_mul' hge' le_rfl
          _ = 1 := hprod
      exact lt_irrefl _ this
    have hnot : (CurveModel.ιInf K t).base xi ∉ Set.range (CurveModel.ι₀ K t).base :=
      fun hr => ((CurveModel.ιInf_mem_range_ι₀_iff K t xi).mp hr) hmem
    refine ⟨⟨(CurveModel.ιInf K t).base xi, (ιInf_mem_closedPoints_iff' K t xi).mpr hxi⟩, ?_⟩
    rw [gluedPlaceOfPoint'_of_not_mem K t ht _ hnot xi rfl, ← h𝔮]
    congr 1

private theorem gluedPlaceOfPoint'_bijective (ht : Transcendental K t) :
    Function.Bijective (gluedPlaceOfPoint' K t ht) :=
  ⟨gluedPlaceOfPoint'_injective K t ht, gluedPlaceOfPoint'_surjective K t ht⟩

private theorem range_stalk_eq_gluedPlaceOfPoint' (ht : Transcendental K t) (x : closedPoints
  (CurveModel.glued K t)) :
    (((CurveModel.gluedFunctionFieldEquiv K t).symm : (CurveModel.glued K t).functionField ≃+*
      L).toRingHom.comp
        (algebraMap ((CurveModel.glued K t).presheaf.stalk x.1) (CurveModel.glued K
          t).functionField)).range =
      (gluedPlaceOfPoint' K t ht x).toValuationSubring.toSubring := by
  obtain ⟨x, hx⟩ := x
  by_cases h : x ∈ Set.range (CurveModel.ι₀ K t).base
  · obtain ⟨x₀, rfl⟩ := h
    rw [gluedPlaceOfPoint'_ι₀, Place.ofHeightOneSpectrum_toValuationSubring,
      ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring
        (K := L) (v := primeOfι₀' K t ht x₀ hx),
      HeightOneSpectrum.valuationSubringAtPrime_toSubring]
    apply SetLike.ext'
    erw [CurveModel.range_ffEquiv_symm_comp_algebraMap_stalk K t (CurveModel.chartRing K ({t} : Set
      L))
      (CurveModel.incl₀ K t) (fun a => CurveModel.coe_chartIncl K _ a) (CurveModel.ι₀ K t) rfl x₀]
    ext y
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, (by simpa [primeOfι₀'] using hb), rfl⟩
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, (by simpa [primeOfι₀'] using hb), rfl⟩
  · obtain ⟨xi, rfl⟩ := CurveModel.mem_range_ιInf_of_not_mem_range_ι₀ K t h
    rw [gluedPlaceOfPoint'_of_not_mem K t ht _ h xi rfl,
      Place.ofHeightOneSpectrum_toValuationSubring,
      ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring
        (K := L) (v := primeOfιInf' K t ht xi hx),
      HeightOneSpectrum.valuationSubringAtPrime_toSubring]
    apply SetLike.ext'
    erw [CurveModel.range_ffEquiv_symm_comp_algebraMap_stalk K t (CurveModel.chartRing K ({t⁻¹} :
      Set L))
      (CurveModel.inclInf K t) (fun a => CurveModel.coe_chartIncl K _ a) (CurveModel.ιInf K t)
      (CurveModel.glue_condition K t).symm xi]
    ext y
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, (by simpa [primeOfιInf'] using hb), rfl⟩
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, (by simpa [primeOfιInf'] using hb), rfl⟩

end PlaceDictionary

end Packaging

end S7bP

end
end AlgebraicCurves.Models.Proofs.CurveModel_isProper_smooth_places_affineCover_glued

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IntermediateField AlgebraicCurve

open AlgebraicCurve.CurveModel

open AlgebraicCurves.Models.Proofs.CurveModel_isProper_smooth_places_affineCover_glued in
theorem AlgebraicCurve.CurveModel.isProper_smooth_places_affineCover_glued (K : Type u)
  [Field K]
    [PerfectField K] {L : Type u} [Field L] [Algebra K L] (t : L) [Fact (t ≠ 0)]
    (ht : Transcendental K t) [FiniteDimensional ↥K⟮t⟯ L] [Algebra.IsSeparable ↥K⟮t⟯ L] :
    IsProper (gluedToBase K t) ∧
    SmoothOfRelativeDimension 1 (gluedToBase K t) ∧
    (∃ P : closedPoints (glued K t) → Place K L, Function.Bijective P ∧
      ∀ x : closedPoints (glued K t),
        (((gluedFunctionFieldEquiv K t).symm : (glued K t).functionField ≃+* L).toRingHom.comp
            (algebraMap ((glued K t).presheaf.stalk x.1) (glued K t).functionField)).range =
          (P x).toValuationSubring.toSubring) ∧
    (∀ F : Finset (glued K t), ∃ U : (glued K t).Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) := by
  have hpr : IsProper (gluedToBase K t) := isProper_gluedToBase_of_isSeparable K t
  have hinv : FiniteDimensional ↥K⟮t⁻¹⟯ L := finiteDimensional_adjoin_inv K t
  have hsep : Algebra.IsSeparable ↥K⟮t⁻¹⟯ L := isSeparable_adjoin_inv K t
  have hsm : SmoothOfRelativeDimension 1 (gluedToBase K t) :=
    S7A8SM.smoothOfRelativeDimension_one_gluedToBase' K t ht
  exact ⟨hpr, hsm,
    ⟨S7bP.gluedPlaceOfPoint' K t ht, S7bP.gluedPlaceOfPoint'_bijective K t ht,
      S7bP.range_stalk_eq_gluedPlaceOfPoint' K t ht⟩,
    fun F => AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset_of_field
      (gluedToBase K t) F⟩

end ProofImplementation

end Src_DotTwoChevalleyPort046

section Src_DotTwoNeronPort189

open AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp
open AbelianVarieties.NOSProofs.TopFormValuation
open AlgebraicCurves.Geometry.Sheaves.Proofs.SheafifiedExteriorFrame
open AlgebraicGeometry.Scheme.Modules.Ws31H1

section

universe u

open NeronModelInfra.TopFormOrder

namespace NeronModelInfra.TopFormOrder

theorem integralTopForms_eq_span_and_ord_smul_of_basis
    (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F]
    (d : ℕ) (b : Module.Basis (Fin d) O (Ω[O⁄R'])) :
    let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
    integralTopForms R' K' O F d =
        Submodule.span O {topFormMap R' K' O F d (exteriorPower.ιMulti O d b)} ∧
      ∀ a : F, a ≠ 0 → topFormMap R' K' O F d (exteriorPower.ιMulti O d b) ≠ 0 →
        ord R' K' O d F (a • topFormMap R' K' O F d (exteriorPower.ιMulti O d b)) = addOrd O F a :=
          by
  classical
  intro moduleO
  have h1 : integralTopForms R' K' O F d =
      Submodule.span O {topFormMap R' K' O F d (exteriorPower.ιMulti O d b)} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨r, rfl⟩ := exists_eq_smul_ιMulti b x
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨_, rfl⟩
  refine ⟨h1, ?_⟩
  intro a ha hρ
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ⋀[F]^d (Ω[F⁄K']), ρ = topFormMap R' K' O F d (exteriorPower.ιMulti O d
    b) := ⟨_, rfl⟩
  rw [← hρdef] at h1 hρ ⊢
  have hex : ∃ ρ' : ⋀[F]^d (Ω[F⁄K']), integralTopForms R' K' O F d = Submodule.span O {ρ'} ∧
      ∃ a' : F, a • ρ = a' • ρ' := ⟨ρ, h1, a, rfl⟩
  change (if h : ∃ ρ' : ⋀[F]^d (Ω[F⁄K']), integralTopForms R' K' O F d = Submodule.span O {ρ'} ∧
      ∃ a' : F, a • ρ = a' • ρ' then addOrd O F h.choose_spec.2.choose else 0) = addOrd O F a
  rw [dite_eq_left hex]
  have hΛ₁ : integralTopForms R' K' O F d = Submodule.span O {hex.choose} := hex.choose_spec.1
  have hω₁ : a • ρ = hex.choose_spec.2.choose • hex.choose := hex.choose_spec.2.choose_spec
  have hspan : Submodule.span O {ρ} = Submodule.span O {hex.choose} := h1.symm.trans hΛ₁
  obtain ⟨c, hc⟩ : ∃ c : O, c • ρ = hex.choose :=
    Submodule.mem_span_singleton.mp (hspan.ge (Submodule.mem_span_singleton_self _))
  obtain ⟨c', hc'⟩ : ∃ c' : O, c' • hex.choose = ρ :=
    Submodule.mem_span_singleton.mp (hspan.le (Submodule.mem_span_singleton_self _))
  have hsmul : ∀ (r : O) (v : ⋀[F]^d (Ω[F⁄K'])), r • v = algebraMap O F r • v := fun r v => rfl
  have hinj : Function.Injective fun x : F => x • ρ := smul_left_injective F hρ
  have hcc : c' * c = 1 := by
    apply IsFractionRing.injective O F
    rw [map_one]
    apply hinj
    change algebraMap O F (c' * c) • ρ = (1 : F) • ρ
    rw [one_smul, map_mul, mul_smul, ← hsmul c, hc, ← hsmul, hc']
  have hcu : IsUnit c := ⟨⟨c, c', by rw [mul_comm]; exact hcc, hcc⟩, rfl⟩
  have hc0 : c ≠ 0 := hcu.ne_zero
  have haeq : a = hex.choose_spec.2.choose * algebraMap O F c := by
    apply hinj
    change a • ρ = (hex.choose_spec.2.choose * algebraMap O F c) • ρ
    rw [mul_smul, ← hsmul, hc, ← hω₁]
  have ha₁ : hex.choose_spec.2.choose ≠ 0 := by
    intro h0; apply ha; rw [haeq, h0, zero_mul]
  have hcF : algebraMap O F c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hc0
  conv_rhs => rw [haeq]
  rw [OCA.addOrd_mul O F ha₁ hcF, (OCA.addOrd_algebraMap_eq_zero_iff O F hc0).mpr hcu, add_zero]

end NeronModelInfra.TopFormOrder
end

section

universe u

open NeronModelInfra.TopFormOrder

open scoped TensorProduct

namespace AbelianVarieties.NOSProofs.TopFormDeterminants

namespace Determinants

lemma ιMulti_eq_det_smul {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}
    (b : Module.Basis (Fin n) A M) (w : Fin n → M) :
    exteriorPower.ιMulti A n w = b.det w • exteriorPower.ιMulti A n b := by
  classical
  obtain ⟨r, hr⟩ := exists_eq_smul_ιMulti b (exteriorPower.ιMulti A n w)
  have h := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hr
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self, smul_eq_mul,
      mul_one] at h
  rw [hr, h]

lemma map_map (R' K' O' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O'] [Algebra R' O'] [CommRing O] [Algebra R' O] [Algebra O' O] [IsScalarTower R' O' O]
    [CommRing F] [Algebra O F] [Algebra O' F] [IsScalarTower O' O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    (x : Ω[O'⁄R']) :
    KaehlerDifferential.map R' K' O F (KaehlerDifferential.map R' R' O' O x) =
      KaehlerDifferential.map R' K' O' F x :=
  kaehlerMap_kaehlerMap R' R' K' O' O F x

end Determinants

end AbelianVarieties.NOSProofs.TopFormDeterminants

open AbelianVarieties.NOSProofs.TopFormDeterminants

namespace NeronModelInfra.TopFormOrder

theorem exists_det_topFormMap_eq_smul_and_isUnit_iff_bijective_mapBaseChange
    (R' K' O' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O'] [Algebra R' O'] [CommRing O] [Algebra R' O] [Algebra O' O] [IsScalarTower R' O' O]
    [CommRing F] [Algebra O F] [Algebra O' F] [IsScalarTower O' O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R'])) :
    ∃ h : O,
      (let _ : Module O' (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
       let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
       topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') =
         algebraMap O F h • topFormMap R' K' O F d (exteriorPower.ιMulti O d b)) ∧
      (IsUnit h ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) := by
  classical
  let φ : Ω[O'⁄R'] →ₗ[O'] Ω[O⁄R'] := KaehlerDifferential.map R' R' O' O
  let w : Fin d → Ω[O⁄R'] := fun j => φ (b' j)
  refine ⟨b.det w, ?_, ?_⟩
  · have h1 : topFormMap R' K' O F d (exteriorPower.ιMulti O d w) =
        b.det w • topFormMap R' K' O F d (exteriorPower.ιMulti O d b) := by
      rw [Determinants.ιMulti_eq_det_smul b w, map_smul]
    have h2 : topFormMap R' K' O F d (exteriorPower.ιMulti O d w) =
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') := by
      change exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O F d) (exteriorPower.ιMulti
        O d w) =
        exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O' F d) (exteriorPower.ιMulti O'
          d b')
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      change exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map R' K' O F (w i)) =
        exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map R' K' O' F (b' i))
      congr 1
      funext i
      exact Determinants.map_map R' K' O' O F (b' i)
    rw [← h2, h1]
    rfl
  · let Φ := KaehlerDifferential.mapBaseChange R' O' O
    let bO := Algebra.TensorProduct.basis O b'
    have hmat : b.toMatrix w = LinearMap.toMatrix bO b Φ := by
      ext i j
      rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
      congr 2
      change φ (b' j) = KaehlerDifferential.mapBaseChange R' O' O (Algebra.TensorProduct.basis O b'
        j)
      rw [Algebra.TensorProduct.basis_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul]
    rw [Module.Basis.det_apply, hmat]
    constructor
    · intro hu
      have hcoe : ((LinearEquiv.ofIsUnitDet (f := Φ) (v := bO) (v' := b) hu : O ⊗[O'] Ω[O'⁄R'] ≃ₗ[O]
        Ω[O⁄R']) :
          O ⊗[O'] Ω[O'⁄R'] →ₗ[O] Ω[O⁄R']) = Φ := LinearEquiv.coe_ofIsUnitDet hu
      have : Function.Bijective (LinearEquiv.ofIsUnitDet (f := Φ) (v := bO) (v' := b) hu) :=
        (LinearEquiv.ofIsUnitDet (f := Φ) (v := bO) (v' := b) hu).bijective
      rwa [← LinearEquiv.coe_coe, hcoe] at this
    · intro hb
      have := LinearEquiv.isUnit_det (LinearEquiv.ofBijective Φ hb) bO b
      exact this

end NeronModelInfra.TopFormOrder
end

section

universe u

open NeronModelInfra.TopFormOrder
open scoped TensorProduct

namespace AbelianVarieties.NOSProofs.TopFormOrderBaseChange

namespace OrderBaseChange

lemma map_two_towers (R R' K K' O₀ O F₀ F : Type u)
    [CommRing R] [CommRing R'] [Algebra R R']
    [Field K] [Algebra R K] [Field K'] [Algebra R' K']
    [Algebra K K'] [Algebra R K'] [IsScalarTower R K K'] [IsScalarTower R R' K']
    [CommRing O₀] [Algebra R O₀]
    [Field F₀] [Algebra O₀ F₀] [Algebra K F₀] [Algebra R F₀] [IsScalarTower R O₀ F₀] [IsScalarTower
      R K F₀]
    [CommRing O] [Algebra R' O]
    [Field F] [Algebra O F] [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R'
      K' F]
    [Algebra O₀ O] [Algebra R O] [IsScalarTower R O₀ O] [IsScalarTower R R' O]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F]
    [Algebra K F] [IsScalarTower K K' F] [IsScalarTower K F₀ F]
    (x : Ω[O₀⁄R]) :
    KaehlerDifferential.map K K' F₀ F (KaehlerDifferential.map R K O₀ F₀ x) =
      KaehlerDifferential.map R' K' O F (KaehlerDifferential.map R R' O O (KaehlerDifferential.map R
        R O₀ O x)) := by
  have key : ∀ x ∈ Submodule.span O₀ (Set.range (KaehlerDifferential.D R O₀)),
      KaehlerDifferential.map K K' F₀ F (KaehlerDifferential.map R K O₀ F₀ x) =
      KaehlerDifferential.map R' K' O F (KaehlerDifferential.map R R' O O (KaehlerDifferential.map R
        R O₀ O x)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      simp only [KaehlerDifferential.map_D]
      congr 1
      rw [← IsScalarTower.algebraMap_apply O₀ F₀ F, Algebra.algebraMap_self, RingHom.id_apply,
        ← IsScalarTower.algebraMap_apply O₀ O F]
    | zero => simp only [map_zero]
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul s y _ hy =>
      rw [(KaehlerDifferential.map R K O₀ F₀).map_smul s y, (KaehlerDifferential.map R R O₀
        O).map_smul s y,
        ← IsScalarTower.algebraMap_smul F₀ s ((KaehlerDifferential.map R K O₀ F₀) y),
        (KaehlerDifferential.map K K' F₀ F).map_smul, hy,
        ← IsScalarTower.algebraMap_smul O s ((KaehlerDifferential.map R R O₀ O) y),
        (KaehlerDifferential.map R R' O O).map_smul, (KaehlerDifferential.map R' K' O F).map_smul,
        ← IsScalarTower.algebraMap_smul F (algebraMap O₀ F₀ s),
        ← IsScalarTower.algebraMap_smul F (algebraMap O₀ O s),
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact key x (by rw [KaehlerDifferential.span_range_derivation]; trivial)

lemma addOrd_pow (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L] {x : L} (hx : x ≠ 0) (n : ℕ) :
    addOrd O L (x ^ n) = n * addOrd O L x := by
  obtain ⟨hmul, -, hunit, -⟩ := addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer O L
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← map_one (algebraMap O L)]
    exact (hunit 1 one_ne_zero).mpr isUnit_one
  | succ n ih => rw [pow_succ, hmul _ _ (pow_ne_zero n hx) hx, ih]; push_cast; ring

end OrderBaseChange

end AbelianVarieties.NOSProofs.TopFormOrderBaseChange

open AbelianVarieties.NOSProofs.TopFormOrderBaseChange

namespace NeronModelInfra.TopFormOrder

theorem ord_topFormMap_eq_ord_of_map_maximalIdeal_eq
    (R R' K K' O₀ O F₀ F : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap
      R R')]
    (hRR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')
    [Field K] [Algebra R K] [IsFractionRing R K] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    [Algebra K K'] [Algebra R K'] [IsScalarTower R K K'] [IsScalarTower R R' K']
    [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra R O₀] [IsLocalHom (algebraMap
      R O₀)]
    (hO₀ : Ideal.map (algebraMap R O₀) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal O₀)
    [Field F₀] [Algebra O₀ F₀] [IsFractionRing O₀ F₀] [Algebra K F₀] [Algebra R F₀]
    [IsScalarTower R O₀ F₀] [IsScalarTower R K F₀]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R'
      O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F]
    [Algebra O₀ O] [IsLocalHom (algebraMap O₀ O)] [Algebra R O] [IsScalarTower R O₀ O]
      [IsScalarTower R R' O]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F]
    [Algebra K F] [IsScalarTower K K' F] [IsScalarTower K F₀ F]
    (d : ℕ) (b : Module.Basis (Fin d) O₀ (Ω[O₀⁄R]))
    (hbc : Function.Bijective
      ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R
        O₀ O))
    (hρ : (let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
      topFormMap R' K' O F d (exteriorPower.ιMulti O d
        (fun i => KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O (b i))))) ≠ 0)
    (a : F₀) (ha : a ≠ 0) :
    let _ : Module O₀ (⋀[F₀]^d (Ω[F₀⁄K])) := moduleAlong O₀ F₀ (⋀[F₀]^d (Ω[F₀⁄K]))
    let _ : Module F₀ (⋀[F]^d (Ω[F⁄K'])) := moduleAlong F₀ F (⋀[F]^d (Ω[F⁄K']))
    ord R' K' O d F (topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d
      b))) =
      ord R K O₀ d F₀ (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b)) := by
  intro moduleO₀ moduleF₀
  classical
  let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
  obtain ⟨hmul₀, hnn₀, hunit₀, hunif₀⟩ := addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer O₀
    F₀
  obtain ⟨hmul, hnn, hunit, hunif⟩ := addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer O F
  let e : (O ⊗[O₀] Ω[O₀⁄R]) ≃ₗ[O] Ω[O⁄R'] := LinearEquiv.ofBijective _ hbc
  let c : Module.Basis (Fin d) O (Ω[O⁄R']) := (Algebra.TensorProduct.basis O b).map e
  have hc : (c : Fin d → Ω[O⁄R']) =
      fun i => KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O (b i)) := by
    funext i
    change e (Algebra.TensorProduct.basis O b i) = _
    rw [Algebra.TensorProduct.basis_apply]
    change ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ
      KaehlerDifferential.mapBaseChange R O₀ O)
      ((1 : O) ⊗ₜ[O₀] b i) = _
    rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
      LinearMap.restrictScalars_apply]
  obtain ⟨ρ₀, hρ₀def⟩ : ∃ ρ₀ : ⋀[F₀]^d (Ω[F₀⁄K]), ρ₀ = topFormMap R K O₀ F₀ d (exteriorPower.ιMulti
    O₀ d b) :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ⋀[F]^d (Ω[F⁄K']), ρ = topFormMap R' K' O F d (exteriorPower.ιMulti O d
    c) := ⟨_, rfl⟩
  have hT : topFormMap K K' F₀ F d ρ₀ = ρ := by
    rw [hρ₀def, hρdef]
    change exteriorPower.alternatingMapLinearEquiv (ιMultiAlong K K' F₀ F d)
        (exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R K O₀ F₀ d) (exteriorPower.ιMulti O₀
          d b)) =
      exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O F d) (exteriorPower.ιMulti O d c)
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change exteriorPower.alternatingMapLinearEquiv (ιMultiAlong K K' F₀ F d)
        (exteriorPower.ιMulti F₀ d (fun i => KaehlerDifferential.map R K O₀ F₀ (b i))) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map K K' F₀ F
      (KaehlerDifferential.map R K O₀ F₀ (b i))) =
      exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map R' K' O F (c i))
    congr 1
    funext i
    rw [hc]
    exact OrderBaseChange.map_two_towers R R' K K' O₀ O F₀ F (b i)
  have hρ' : ρ ≠ 0 := by rw [hρdef, hc]; exact hρ
  have hρ₀ : ρ₀ ≠ 0 := by
    intro h0; apply hρ'; rw [← hT, h0, map_zero]
  have hω : topFormMap K K' F₀ F d (a • ρ₀) = algebraMap F₀ F a • ρ := by
    rw [map_smul, hT]; rfl
  have haF : algebraMap F₀ F a ≠ 0 := (map_ne_zero_iff _ (algebraMap F₀ F).injective).mpr ha
  have hω' : topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b)) =
      algebraMap F₀ F a • topFormMap R' K' O F d (exteriorPower.ιMulti O d c) := by
    rw [← hρ₀def, hω, hρdef]
  have hρc : topFormMap R' K' O F d (exteriorPower.ιMulti O d c) ≠ 0 := by rw [← hρdef]; exact hρ'
  have hρb : topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b) ≠ 0 := by rw [← hρ₀def]; exact hρ₀
  rw [hω', (integralTopForms_eq_span_and_ord_smul_of_basis R' K' O F d c).2 _ haF hρc,
    (integralTopForms_eq_span_and_ord_smul_of_basis R K O₀ F₀ d b).2 _ ha hρb]
  have key : ∀ x : O₀, x ≠ 0 →
      addOrd O F (algebraMap F₀ F (algebraMap O₀ F₀ x)) = addOrd O₀ F₀ (algebraMap O₀ F₀ x) := by
    intro x hx
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hπm : IsLocalRing.maximalIdeal R = Ideal.span {π} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
    have hπO₀ : IsLocalRing.maximalIdeal O₀ = Ideal.span {algebraMap R O₀ π} := by
      rw [← hO₀, hπm, Ideal.map_span, Set.image_singleton]
    have hπR' : IsLocalRing.maximalIdeal R' = Ideal.span {algebraMap R R' π} := by
      rw [← hRR', hπm, Ideal.map_span, Set.image_singleton]
    have h1O₀ : addOrd O₀ F₀ (algebraMap O₀ F₀ (algebraMap R O₀ π)) = 1 := hunif₀ R hO₀ π hπm
    have h1O : addOrd O F (algebraMap O F (algebraMap R' O (algebraMap R R' π))) = 1 := hunif R' hO
      _ hπR'
    have hirr₀ : Irreducible (algebraMap R O₀ π) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hπO₀
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hirr₀
    have hπ₀F₀ : algebraMap O₀ F₀ (algebraMap R O₀ π) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O₀ F₀)).mpr hirr₀.ne_zero
    have hxF₀ : algebraMap O₀ F₀ x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O₀ F₀)).mpr
      hx
    have huF₀ : algebraMap O₀ F₀ (u : O₀) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O₀
      F₀)).mpr u.ne_zero
    have e₀ : addOrd O₀ F₀ (algebraMap O₀ F₀ x) = n := by
      have := congrArg (fun y => addOrd O₀ F₀ (algebraMap O₀ F₀ y)) hu
      simp only [map_mul, map_pow] at this
      rw [hmul₀ _ _ hxF₀ huF₀, (hunit₀ _ u.ne_zero).mpr u.isUnit, add_zero,
        OrderBaseChange.addOrd_pow O₀ F₀ hπ₀F₀, h1O₀, mul_one] at this
      exact this
    have hOF : ∀ y : O₀, algebraMap F₀ F (algebraMap O₀ F₀ y) = algebraMap O F (algebraMap O₀ O y)
      := by
      intro y
      rw [← IsScalarTower.algebraMap_apply O₀ F₀ F, ← IsScalarTower.algebraMap_apply O₀ O F]
    have huO : algebraMap O₀ O x * algebraMap O₀ O (u : O₀) = (algebraMap R' O (algebraMap R R' π))
      ^ n := by
      rw [← map_mul, hu, map_pow, ← IsScalarTower.algebraMap_apply R O₀ O,
        IsScalarTower.algebraMap_apply R R' O]
    have hπO : algebraMap R' O (algebraMap R R' π) ≠ 0 := by
      intro h0
      apply IsDiscreteValuationRing.not_a_field O
      rw [← hO, hπR', Ideal.map_span, Set.image_singleton, h0, Ideal.span_singleton_eq_bot]
    have huOunit : IsUnit (algebraMap O₀ O (u : O₀)) := u.isUnit.map _
    have hxO : algebraMap O₀ O x ≠ 0 := by
      intro h0
      have : (algebraMap R' O (algebraMap R R' π)) ^ n = 0 := by rw [← huO, h0, zero_mul]
      exact pow_ne_zero n hπO this
    have hπOF : algebraMap O F (algebraMap R' O (algebraMap R R' π)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hπO
    have hxOF : algebraMap O F (algebraMap O₀ O x) ≠ 0 := (map_ne_zero_iff _
      (IsFractionRing.injective O F)).mpr hxO
    have huOF : algebraMap O F (algebraMap O₀ O (u : O₀)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr huOunit.ne_zero
    have e₁ : addOrd O F (algebraMap O F (algebraMap O₀ O x)) = n := by
      have := congrArg (fun y => addOrd O F (algebraMap O F y)) huO
      simp only [map_mul, map_pow] at this
      rw [hmul _ _ hxOF huOF, (hunit _ huOunit.ne_zero).mpr huOunit, add_zero,
        OrderBaseChange.addOrd_pow O F hπOF, h1O, mul_one] at this
      exact this
    rw [hOF, e₁, e₀]
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := O₀) a
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyF₀ : algebraMap O₀ F₀ y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O₀ F₀)).mpr hy0
  have hx0 : x ≠ 0 := by
    intro h0; apply ha; rw [← hxy, h0, map_zero, zero_div]
  have hxF₀ : algebraMap O₀ F₀ x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O₀ F₀)).mpr hx0
  have hay : a * algebraMap O₀ F₀ y = algebraMap O₀ F₀ x := by
    rw [← hxy, div_mul_cancel₀ _ hyF₀]
  have e₂ : addOrd O₀ F₀ a + addOrd O₀ F₀ (algebraMap O₀ F₀ y) = addOrd O₀ F₀ (algebraMap O₀ F₀ x)
    := by
    rw [← hmul₀ _ _ ha hyF₀, hay]
  have hyF : algebraMap F₀ F (algebraMap O₀ F₀ y) ≠ 0 := (map_ne_zero_iff _ (algebraMap F₀
    F).injective).mpr hyF₀
  have e₃ : addOrd O F (algebraMap F₀ F a) + addOrd O F (algebraMap F₀ F (algebraMap O₀ F₀ y)) =
      addOrd O F (algebraMap F₀ F (algebraMap O₀ F₀ x)) := by
    rw [← hmul _ _ haF hyF, ← map_mul, hay]
  rw [key x hx0, key y hy0] at e₃
  linarith

end NeronModelInfra.TopFormOrder
end

section

universe u

open NeronModelInfra.TopFormOrder

namespace AbelianVarieties.NOSProofs.TopFormOrderComparison

namespace OrderComparison

theorem addOrd_zpow (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L]
    (hmul : ∀ a b : L, a ≠ 0 → b ≠ 0 → addOrd O L (a * b) = addOrd O L a + addOrd O L b)
    (x : L) (hx : x ≠ 0) (m : ℤ) : addOrd O L (x ^ m) = m * addOrd O L x := by
  have h1 : addOrd O L 1 = 0 := by
    have := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    omega
  have hnat : ∀ n : ℕ, addOrd O L (x ^ n) = n * addOrd O L x := by
    intro n
    induction n with
    | zero => rw [pow_zero, h1, Nat.cast_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero n hx) hx, ih]
      push_cast; ring
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hnat]
  · have hinv : addOrd O L (x ^ (-(n : ℤ))) + addOrd O L (x ^ (n : ℤ)) = 0 := by
      rw [← hmul _ _ (zpow_ne_zero _ hx) (zpow_ne_zero _ hx), ← zpow_add₀ hx, neg_add_cancel,
        zpow_zero, h1]
    rw [zpow_natCast, hnat] at hinv
    linarith

theorem main
    (R' K' O' O F : Type u)
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K']
      [IsFractionRing R' K']
    (ϖ : R') (hϖ : IsLocalRing.maximalIdeal R' = Ideal.span {ϖ})
    [CommRing O'] [IsDomain O'] [Algebra R' O']
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R'
      O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra O' O] [IsScalarTower R' O' O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F]
      [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R'
      K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R']))
    (m : ℤ) (u : O'ˣ) (σ : ⋀[F]^d (Ω[F⁄K']))
    (hσ : let _ : Module O' (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
      σ = (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ) ^ m) •
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b')) :
    m ≤ ord R' K' O d F σ ∧
    (ord R' K' O d F σ = m ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) := by
  obtain ⟨h, hρ', hunit⟩ :=
    exists_det_topFormMap_eq_smul_and_isUnit_iff_bijective_mapBaseChange
      R' K' O' O F d b' b
  obtain ⟨hρne, -⟩ :=
    topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R' K' O F d b
  obtain ⟨hρ'ne, -⟩ :=
    topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R' K' O' F d b'
  obtain ⟨-, hordsmul⟩ :=
    integralTopForms_eq_span_and_ord_smul_of_basis R' K' O F d b
  obtain ⟨hmul, hnonneg, hzero, hunif⟩ :=
    addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer O F
  have hϖ1 : addOrd O F (algebraMap O F (algebraMap R' O ϖ)) = 1 := hunif R' hO ϖ hϖ
  set ρ := (let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K'])); topFormMap R'
    K' O F d (exteriorPower.ιMulti O d b)) with hρdef
  set ρ' := (let _ : Module O' (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O' F (⋀[F]^d (Ω[F⁄K'])); topFormMap
    R' K' O' F d (exteriorPower.ιMulti O' d b')) with hρ'def
  have hh0 : h ≠ 0 := by
    intro h0
    apply hρ'ne
    have : ρ' = algebraMap O F h • ρ := hρ'
    rw [this, h0, map_zero, zero_smul]
  have hhF : algebraMap O F h ≠ 0 := fun e => hh0 ((IsFractionRing.injective O F) (by rw [e,
    map_zero]))
  have hϖF : algebraMap O' F (algebraMap R' O' ϖ) = algebraMap O F (algebraMap R' O ϖ) := by
    rw [← IsScalarTower.algebraMap_apply R' O' F, ← IsScalarTower.algebraMap_apply R' O F]
  have hϖne : algebraMap O F (algebraMap R' O ϖ) ≠ 0 := by
    intro e
    have : addOrd O F (algebraMap O F (algebraMap R' O ϖ)) = 0 := by
      rw [e]; unfold addOrd; rw [dite_eq_left rfl]
    rw [hϖ1] at this
    exact one_ne_zero this
  have huF : algebraMap O' F (u : O') = algebraMap O F (algebraMap O' O (u : O')) :=
    IsScalarTower.algebraMap_apply O' O F _
  have huO : IsUnit (algebraMap O' O (u : O')) := (Units.isUnit u).map _
  have huO0 : algebraMap O' O (u : O') ≠ 0 := huO.ne_zero
  have huFne : algebraMap O F (algebraMap O' O (u : O')) ≠ 0 :=
    fun e => huO0 ((IsFractionRing.injective O F) (by rw [e, map_zero]))
  have hu0 : addOrd O F (algebraMap O F (algebraMap O' O (u : O'))) = 0 := (hzero _ huO0).mpr huO
  set a : F := algebraMap O F (algebraMap O' O (u : O')) * algebraMap O F (algebraMap R' O ϖ) ^ m *
    algebraMap O F h
    with ha
  have hσa : σ = a • ρ := by
    have e1 : σ = (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ) ^ m) • ρ' := hσ
    have e2 : ρ' = algebraMap O F h • ρ := hρ'
    rw [e1, e2, smul_smul, huF, hϖF]
  have hane : a ≠ 0 := mul_ne_zero (mul_ne_zero huFne (zpow_ne_zero _ hϖne)) hhF
  have hord : ord R' K' O d F σ = m + addOrd O F (algebraMap O F h) := by
    rw [hσa]
    have := hordsmul a hane hρne
    change ord R' K' O d F (a • ρ) = addOrd O F a at this
    rw [this, ha, hmul _ _ (mul_ne_zero huFne (zpow_ne_zero _ hϖne)) hhF,
      hmul _ _ huFne (zpow_ne_zero _ hϖne), hu0, addOrd_zpow O F hmul _ hϖne, hϖ1]
    ring
  refine ⟨?_, ?_⟩
  · rw [hord]; have := hnonneg h; omega
  · rw [hord, ← hunit, ← hzero h hh0]
    constructor
    · intro e; omega
    · intro e; omega

end OrderComparison

end AbelianVarieties.NOSProofs.TopFormOrderComparison

open AbelianVarieties.NOSProofs.TopFormOrderComparison

namespace NeronModelInfra.TopFormOrder

theorem le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
    (R' K' O' O F : Type u)
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K']
      [IsFractionRing R' K']
    (ϖ : R') (hϖ : IsLocalRing.maximalIdeal R' = Ideal.span {ϖ})
    [CommRing O'] [IsDomain O'] [Algebra R' O']
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R'
      O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra O' O] [IsScalarTower R' O' O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F]
      [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R'
      K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R']))
    (m : ℤ) (u : O'ˣ) (σ : ⋀[F]^d (Ω[F⁄K']))
    (hσ : let _ : Module O' (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
      σ = (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ) ^ m) •
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b')) :
    m ≤ ord R' K' O d F σ ∧
    (ord R' K' O d F σ = m ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) :=
  OrderComparison.main R' K' O' O F ϖ hϖ hO d b' b m u σ hσ

end NeronModelInfra.TopFormOrder
end

section

open NeronModelInfra
open NeronModelInfra.TopFormOrder

universe u

namespace NeronModelInfra.TopFormOrder

theorem exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_span_singleton_eq_top
    (R K B B' O : Type u) [CommRing R] [CommRing K] [Algebra R K] (ϖ : R) [IsLocalization.Away ϖ K]
    [CommRing B] [Algebra R B] [CommRing B'] [Algebra B B'] [Algebra K B'] [Algebra R B']
    [IsScalarTower R B B'] [IsScalarTower R K B'] [IsLocalization.Away (algebraMap R B ϖ) B']
    (d : ℕ) (β : Module.Basis (Fin d) B (Ω[B⁄R]))
    (σ : ⋀[B']^d (Ω[B'⁄K])) (hσ : Submodule.span B' {σ} = ⊤)
    [CommRing O] [IsDomain O] [IsNoetherianRing O] [Algebra B O] [Algebra R O] [IsScalarTower R B O]
    (M : Submonoid B) [IsLocalization M O]
    (hϖ0 : algebraMap R O ϖ ≠ 0) (hϖ : (Ideal.span {algebraMap R O ϖ}).IsPrime) :
    ∃ (b' : Module.Basis (Fin d) O (Ω[O⁄R])) (w : Oˣ) (m : ℤ),
      (∀ i, b' i = KaehlerDifferential.map R R B O (β i)) ∧
      ∀ (F : Type u) [Field F] [Algebra O F] [Algebra R F] [Algebra K F] [Algebra B F] [Algebra B'
        F]
        [IsScalarTower R O F] [IsScalarTower R K F] [IsScalarTower B O F] [IsScalarTower R B F]
        [IsScalarTower B B' F] [IsScalarTower K B' F],
        topFormMap K K B' F d σ =
          (algebraMap O F (w : O) * algebraMap O F (algebraMap R O ϖ) ^ m) •
            topFormMap R K O F d (exteriorPower.ιMulti O d b') := by
  classical
  have hloc : IsLocalizedModule M (KaehlerDifferential.map R R B O) :=
    KaehlerDifferential.isLocalizedModule_map R B O M
  let b' : Module.Basis (Fin d) O (Ω[O⁄R]) := β.ofIsLocalizedModule O M (KaehlerDifferential.map R R
    B O)
  have hb' : ∀ i, b' i = KaehlerDifferential.map R R B O (β i) := fun i =>
    β.ofIsLocalizedModule_apply O M (KaehlerDifferential.map R R B O) i
  obtain ⟨-, hlaur⟩ :=
    span_topFormMap_iotaMulti_eq_top_and_exists_units_eq_smul_of_isLocalization_away
      R K B B' ϖ d β
  obtain ⟨u, hu⟩ := hlaur σ hσ
  obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hbk⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R B ϖ)) (u :
    B')
  obtain ⟨⟨c, ⟨_, l, rfl⟩⟩, hcl⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R B ϖ)) ((u⁻¹
    : B'ˣ) : B')
  simp only at hbk hcl
  have hbc' : algebraMap B B' (b * c) = algebraMap B B' (algebraMap R B ϖ ^ (k + l)) := by
    have hu1 : (u : B') * ((u⁻¹ : B'ˣ) : B') = 1 := Units.mul_inv u
    rw [map_mul, ← hbk, ← hcl]
    simp only [map_pow, map_mul, pow_add]
    linear_combination (algebraMap B B' (algebraMap R B ϖ) ^ k * algebraMap B B' (algebraMap R B ϖ)
      ^ l) * hu1
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap R B ϖ))
    hbc'
  simp only at hN
  set π : O := algebraMap R O ϖ with hπ
  have hπB : algebraMap B O (algebraMap R B ϖ) = π := (IsScalarTower.algebraMap_apply R B O ϖ).symm
  have hbc : algebraMap B O b * algebraMap B O c = π ^ (k + l) := by
    have := congrArg (algebraMap B O) hN
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, hπB] at this
    exact mul_left_cancel₀ (pow_ne_zero N hϖ0) this
  have hb0 : algebraMap B O b ≠ 0 := by
    intro h0; apply pow_ne_zero (k + l) hϖ0; rw [← hbc, h0, zero_mul]
  let L := FractionRing O
  have hπL : algebraMap O L π ≠ 0 := fun e => hϖ0 ((IsFractionRing.injective O L) (by rw [e,
    map_zero]))
  have hbL : algebraMap O L (algebraMap B O b) ≠ 0 :=
    fun e => hb0 ((IsFractionRing.injective O L) (by rw [e, map_zero]))
  set a : L := algebraMap O L (algebraMap B O b) / algebraMap O L π ^ k with ha
  have ha0 : a ≠ 0 := div_ne_zero hbL (pow_ne_zero _ hπL)
  obtain ⟨n, w, hw⟩ :=
    IsNoetherianRing.exists_unit_mul_zpow_eq_of_span_singleton_isPrime π hϖ hϖ0 a
      ⟨k, algebraMap B O b, by rw [ha, div_mul_cancel₀ _ (pow_ne_zero _ hπL)]⟩
      ⟨l, algebraMap B O c, by
        rw [ha, inv_div, div_mul_eq_mul_div, ← pow_add, div_eq_iff hbL, ← map_pow, ← hbc, map_mul]
        exact mul_comm _ _⟩
      ha0
  have hO : algebraMap B O b * π ^ (-(n + k)).toNat = (w : O) * π ^ (n + k).toNat := by
    apply IsFractionRing.injective O L
    rw [map_mul, map_mul, map_pow, map_pow]
    have e1 : algebraMap O L (algebraMap B O b) = a * algebraMap O L π ^ k := by
      rw [ha, div_mul_cancel₀ _ (pow_ne_zero _ hπL)]
    rw [e1, hw]
    rw [← zpow_natCast (algebraMap O L π) k, ← zpow_natCast (algebraMap O L π) (-(n+k)).toNat,
      ← zpow_natCast (algebraMap O L π) (n+k).toNat, mul_assoc, mul_assoc, ← zpow_add₀ hπL, ←
        zpow_add₀ hπL]
    congr 2
    have := (n + k).toNat_sub_toNat_neg
    omega
  refine ⟨b', w, n, hb', ?_⟩
  intro F _ _ _ _ _ _ _ _ _ _ _ _
  let _ : Module B' (⋀[F]^d (Ω[F⁄K])) := moduleAlong B' F (⋀[F]^d (Ω[F⁄K]))
  let _ : Module O (⋀[F]^d (Ω[F⁄K])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K]))
  let _ : Module B (⋀[B']^d (Ω[B'⁄K])) := moduleAlong B B' (⋀[B']^d (Ω[B'⁄K]))
  have hϖF : algebraMap O F (algebraMap R O ϖ) = algebraMap K F (algebraMap R K ϖ) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hϖF0 : algebraMap O F (algebraMap R O ϖ) ≠ 0 := by
    rw [hϖF]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := K) ϖ).map (algebraMap K F)).ne_zero
  have hρ : topFormMap K K B' F d (topFormMap R K B B' d (exteriorPower.ιMulti B d β)) =
      topFormMap R K O F d (exteriorPower.ιMulti O d b') := by
    rw [topFormMap_topFormMap, topFormMap_ιMulti,
      topFormMap_ιMulti]
    congr 1
    funext i
    rw [hb', kaehlerMap_kaehlerMap R R K B O F]
  have huF : algebraMap B' F (u : B') = algebraMap O F (w : O) * algebraMap O F (algebraMap R O ϖ) ^
    n := by
    set p := algebraMap O F π with hp
    have hp0 : p ≠ 0 := hϖF0
    have e1 : algebraMap B' F (u : B') * p ^ k = algebraMap O F (algebraMap B O b) := by
      have := congrArg (algebraMap B' F) hbk
      simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply B B' F] at this
      simp only [IsScalarTower.algebraMap_apply B O F, hπB] at this
      exact this
    have e2 := congrArg (algebraMap O F) hO
    rw [map_mul, map_mul, map_pow, map_pow] at e2
    have e3 : algebraMap B' F (u : B') * p ^ (k + (-(n + k)).toNat) = algebraMap O F (w : O) * p ^
      (n + k).toNat := by
      rw [pow_add, ← mul_assoc, e1, e2]
    have h3 : algebraMap B' F (u : B') =
        algebraMap O F (w : O) * p ^ (n + k).toNat * (p ^ (k + (-(n + k)).toNat))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hp0), e3]
    rw [h3, ← zpow_natCast p (n + k).toNat, ← zpow_natCast p (k + (-(n + k)).toNat), ← zpow_neg,
      mul_assoc,
      ← zpow_add₀ hp0]
    congr 2
    have := (n + k).toNat_sub_toNat_neg
    push_cast
    omega
  have hσ' : σ = (u : B') • topFormMap R K B B' d (exteriorPower.ιMulti B d β) := hu
  rw [hσ', LinearMap.map_smul]
  change algebraMap B' F (u : B') • topFormMap K K B' F d (topFormMap R K B B' d
    (exteriorPower.ιMulti B d β)) = _
  rw [hρ, huF]

end NeronModelInfra.TopFormOrder
end

section

universe u

open TensorProduct NeronModelInfra.TopFormOrder

namespace NeronModelInfra.TopFormOrder

theorem eq_addOrd_and_bijective_mapBaseChange_of_topFormMap_eq_of_addOrd_le
    (R K R' K' : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R =
      Ideal.span {ϖ})
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap
      R R')]
    (hRR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] [Algebra K K'] [Algebra R K']
    [IsScalarTower R K K'] [IsScalarTower R R' K']
    (O₀ F₀ : Type u)
    [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra R O₀] [IsLocalHom (algebraMap
      R O₀)]
    (hO₀ : Ideal.map (algebraMap R O₀) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal O₀)
    [Field F₀] [Algebra O₀ F₀] [IsFractionRing O₀ F₀] [Algebra K F₀] [Algebra R F₀]
    [IsScalarTower R O₀ F₀] [IsScalarTower R K F₀]
    (d : ℕ) (b₀ : Module.Basis (Fin d) O₀ (Ω[O₀⁄R])) (a : F₀) (ha : a ≠ 0)
    (O₁ O' : Type u)
    [CommRing O₁] [Algebra R O₁]
    [CommRing O'] [IsDomain O'] [Algebra R' O'] [Algebra O₁ O'] [Algebra R O']
    [IsScalarTower R O₁ O'] [IsScalarTower R R' O']
    (b₁ : Module.Basis (Fin d) O₁ (Ω[O₁⁄R])) (w₁ : O₁ˣ) (m : ℤ)
    (hbc' : Function.Bijective
      ((KaehlerDifferential.map R R' O' O').restrictScalars O' ∘ₗ KaehlerDifferential.mapBaseChange
        R O₁ O'))
    (O F : Type u)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R'
      O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra R O] [IsScalarTower R R' O]
    [Algebra O₀ O] [IsLocalHom (algebraMap O₀ O)] [IsScalarTower R O₀ O]
    [Algebra O' O] [IsScalarTower R' O' O] [Algebra O₁ O] [IsScalarTower O₁ O' O] [IsScalarTower R
      O₁ O]
    (hbc : Function.Bijective
      ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R
        O₀ O))
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F]
      [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R'
      K' F]
    [Algebra K F] [Algebra R F] [IsScalarTower R O F] [IsScalarTower R K F] [IsScalarTower K K' F]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F] [IsScalarTower K F₀
      F]
    [Algebra O₁ F] [IsScalarTower O₁ O F] [IsScalarTower R O₁ F]
    (σ : ⋀[F]^d (Ω[F⁄K]))
    (hT : σ = (algebraMap O₁ F (w₁ : O₁) * algebraMap O₁ F (algebraMap R O₁ ϖ) ^ m) •
        topFormMap R K O₁ F d (exteriorPower.ιMulti O₁ d b₁))
    (hX : topFormMap K K' F F d σ =
        topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b₀)))
    (hmin : addOrd O₀ F₀ a ≤ m) :
    m = addOrd O₀ F₀ a ∧ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O) := by
  classical
  have : IsScalarTower R K' F := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R K F, IsScalarTower.algebraMap_eq R K K', ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq K K' F])
  have : IsScalarTower O₁ O' F := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq O₁ O F, IsScalarTower.algebraMap_eq O₁ O' O,
      IsScalarTower.algebraMap_eq O' O F, RingHom.comp_assoc])
  have : IsScalarTower R O' F := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R O F, IsScalarTower.algebraMap_eq R R' O, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R' O F, IsScalarTower.algebraMap_eq R' O' F, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R R' O'])
  set ϖ' : R' := algebraMap R R' ϖ with hϖ'def
  have hϖ' : IsLocalRing.maximalIdeal R' = Ideal.span {ϖ'} := by
    rw [← hRR', hϖ, Ideal.map_span, Set.image_singleton]
  let eO : (O ⊗[O₀] Ω[O₀⁄R]) ≃ₗ[O] Ω[O⁄R'] := LinearEquiv.ofBijective _ hbc
  let b : Module.Basis (Fin d) O (Ω[O⁄R']) := (Algebra.TensorProduct.basis O b₀).map eO
  have hbcoe : (b : Fin d → Ω[O⁄R']) =
      fun i => KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O (b₀ i)) := by
    funext i
    change eO (Algebra.TensorProduct.basis O b₀ i) = _
    rw [Algebra.TensorProduct.basis_apply]
    change ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ
      KaehlerDifferential.mapBaseChange R O₀ O)
      ((1 : O) ⊗ₜ[O₀] b₀ i) = _
    rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
      LinearMap.restrictScalars_apply]
  let eO' : (O' ⊗[O₁] Ω[O₁⁄R]) ≃ₗ[O'] Ω[O'⁄R'] := LinearEquiv.ofBijective _ hbc'
  let b' : Module.Basis (Fin d) O' (Ω[O'⁄R']) := (Algebra.TensorProduct.basis O' b₁).map eO'
  have hb'coe : ∀ i, b' i = KaehlerDifferential.map R R' O₁ O' (b₁ i) := by
    intro i
    change eO' (Algebra.TensorProduct.basis O' b₁ i) = _
    rw [Algebra.TensorProduct.basis_apply]
    change ((KaehlerDifferential.map R R' O' O').restrictScalars O' ∘ₗ
      KaehlerDifferential.mapBaseChange R O₁ O')
      ((1 : O') ⊗ₜ[O₁] b₁ i) = _
    rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
      LinearMap.restrictScalars_apply]
    exact kaehlerMap_kaehlerMap R R R' O₁ O' O' (b₁ i)
  have hgen : topFormMap K K' F F d (topFormMap R K O₁ F d (exteriorPower.ιMulti O₁ d b₁)) =
      topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') := by
    rw [topFormMap_topFormMap R K K' O₁ F F d, ← topFormMap_topFormMap R R' K' O₁ O' F d,
      topFormMap_ιMulti R R' O₁ O' d,
      show (⇑b' : Fin d → Ω[O'⁄R']) = fun i => KaehlerDifferential.map R R' O₁ O' (b₁ i) from funext
        hb'coe]
  set u : O'ˣ := Units.map (algebraMap O₁ O').toMonoidHom w₁ with hudef
  have hu : (u : O') = algebraMap O₁ O' (w₁ : O₁) := rfl
  have hcoef : algebraMap O₁ F (w₁ : O₁) * algebraMap O₁ F (algebraMap R O₁ ϖ) ^ m =
      algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ') ^ m := by
    rw [hu, ← IsScalarTower.algebraMap_apply O₁ O' F, hϖ'def, ← IsScalarTower.algebraMap_apply R R'
      O',
      ← IsScalarTower.algebraMap_apply R O' F, ← IsScalarTower.algebraMap_apply R O₁ F]
  have hσ' : topFormMap K K' F F d σ =
      (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ') ^ m) •
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') := by
    rw [hT, LinearMap.map_smul, hgen, hcoef]
  obtain ⟨hle, hiff⟩ :=
    le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
      R' K' O' O F ϖ' hϖ' hO d b' b m u (topFormMap K K' F F d σ) hσ'
  have hρO : topFormMap R' K' O F d (exteriorPower.ιMulti O d
      (fun i => KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O (b₀ i)))) ≠ 0 :=
        by
    rw [← hbcoe]
    exact (topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R' K' O F d b).1
  have hord1 := ord_topFormMap_eq_ord_of_map_maximalIdeal_eq
    R R' K K' O₀ O F₀ F hRR' hO₀ hO d b₀ hbc hρO a ha
  have hρ₀ := (topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R K O₀ F₀ d b₀).1
  have hord2 := (integralTopForms_eq_span_and_ord_smul_of_basis R K O₀ F₀ d b₀).2 a ha hρ₀
  have hordσ : ord R' K' O d F (topFormMap K K' F F d σ) = addOrd O₀ F₀ a := by
    rw [hX]
    exact hord1.trans hord2
  have hm : m = addOrd O₀ F₀ a := le_antisymm (hordσ ▸ hle) hmin
  exact ⟨hm, hiff.mp (by rw [hordσ, hm])⟩

end NeronModelInfra.TopFormOrder
end

end Src_DotTwoNeronPort189
