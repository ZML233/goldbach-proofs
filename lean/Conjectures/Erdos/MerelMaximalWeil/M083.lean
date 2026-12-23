import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Basic.SetLike.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Topology.Connected.Clopen
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M053
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M059
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M071
import Conjectures.Erdos.MerelMaximalWeil.M072
import Conjectures.Erdos.MerelMaximalWeil.M078
import Conjectures.Erdos.MerelMaximalWeil.M079

section Src_DotTwoChevalleyPort050

section ProofImplementation

namespace AlgebraicCurves.Geometry.Curves.Proofs.OpenCurveFactorization

universe u v

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve

namespace P2mNormOpen

section Spread

variable {X Y S : Scheme.{u}}

theorem fromSpecStalkOfMem_eq_of_specializes (U : X.Opens) {ξ x : X} (h : ξ ⤳ x)
    (hx : x ∈ U) (hξ : ξ ∈ U) :
    U.fromSpecStalkOfMem ξ hξ =
      Spec.map (X.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem x hx :=
  open AlgebraicCurves.Geometry.Schemes.Proofs in
  open Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk in
  ValuativePartialMap.fromSpecStalkOfMem_eq_of_specializes U h hx hξ

theorem partialMap_fromSpecStalkOfMem_eq_of_specializes (f : X.PartialMap Y) {ξ x : X}
    (h : ξ ⤳ x) (hx : x ∈ f.domain) (hξ : ξ ∈ f.domain) :
    f.fromSpecStalkOfMem hξ =
      Spec.map (X.presheaf.stalkSpecializes h) ≫ f.fromSpecStalkOfMem hx :=
  open AlgebraicCurves.Geometry.Schemes.Proofs in
  open Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk in
  ValuativePartialMap.partialMap_fromSpecStalkOfMem_eq_of_specializes f h hx hξ

theorem partialMap_fromFunctionField_eq_of_mem [IrreducibleSpace X] (f : X.PartialMap Y)
    {x : X} (hx : x ∈ f.domain) :
    f.fromFunctionField =
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
        f.fromSpecStalkOfMem hx :=
  open AlgebraicCurves.Geometry.Schemes.Proofs in
  open Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk in
  ValuativePartialMap.partialMap_fromFunctionField_eq_of_mem f hx

theorem ofHom_algebraMap_stalk_functionField [IrreducibleSpace X] (x : X) :
    CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) =
      X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) :=
  open AlgebraicCurves.Geometry.Schemes.Proofs in
  open Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk in
  ValuativePartialMap.ofHom_algebraMap_stalk_functionField x

theorem mem_domain_of_valuationRing (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [LocallyOfFiniteType sY] (hY : ValuativeCriterion.Existence sY) (f : X.PartialMap Y)
    (hf : f.hom ≫ sY = f.domain.ι ≫ sX) (x : X) (hx : ValuationRing (X.presheaf.stalk x)) :
    x ∈ f.toRationalMap.domain :=
  AlgebraicGeometry.Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk
    sX sY hY f hf x hx

end Spread

section LocalRings

theorem valuationRing_of_surjective {A B : Type*} [CommRing A] [IsDomain A]
    [ValuationRing A]
    [CommRing B] [IsDomain B] (f : A →+* B) (hf : Function.Surjective f) : ValuationRing B :=
  open AlgebraicCurves.Geometry.Schemes.Proofs in
  open valuationRing_stalk_of_smoothOfRelativeDimension_one in
  SmoothCurveStalk.valuationRing_of_surjective f hf

theorem valuationRing_localization_atPrime {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [IsDomain B] [IsNoetherianRing B] [Algebra.EssFiniteType R B]
    (q : Ideal B) [q.IsPrime] [Algebra.IsUnramifiedAt R q] (hp : (q.under R).IsPrincipal) :
    ValuationRing (Localization.AtPrime q) :=
  open AlgebraicCurves.Geometry.Schemes.Proofs in
  open valuationRing_stalk_of_smoothOfRelativeDimension_one in
  SmoothCurveStalk.valuationRing_localization_atPrime q hp

theorem isPrincipalIdealRing_mvPolynomial_fin_one (K : Type*) [Field K] :
    IsPrincipalIdealRing (MvPolynomial (Fin 1) K) :=
  open AlgebraicCurves.Geometry.Schemes.Proofs in
  open valuationRing_stalk_of_smoothOfRelativeDimension_one in
  SmoothCurveStalk.isPrincipalIdealRing_mvPolynomial_fin_one K

theorem valuationRing_stalk {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsIntegral C] [SmoothOfRelativeDimension 1 c] (x : C) :
    ValuationRing (C.presheaf.stalk x) :=
  AlgebraicGeometry.valuationRing_stalk_of_smoothOfRelativeDimension_one c x

end LocalRings

section Extend

variable {K : Type u} [Field K]

theorem fromSpecStalk_genericPoint_comp_eq {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (CommRingCat.of K)) :
    C.fromSpecStalk (genericPoint C) ≫ c =
      Spec.map (CommRingCat.ofHom (baseToFunctionField c)) :=
  AlgebraicCurve.fromSpecStalk_genericPoint_comp_base c

theorem isSeparated_of_over {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of K))
    [IsSeparated g] : Y.IsSeparated :=
  ⟨by rw [← terminal.comp_from g]; infer_instance⟩

theorem existence_of_isProper {Y T : Scheme.{u}} (g : Y ⟶ T) [IsProper g] :
    ValuativeCriterion.Existence g := by
  have h : IsProper g := inferInstance
  rw [IsProper.eq_valuativeCriterion] at h
  exact h.1.1.1.existence

theorem fromSpecStalk_comp_eq {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K)) (z : C) :
    C.fromSpecStalk z ≫ c =
      Spec.map (CommRingCat.ofHom ((C.presheaf.germ ⊤ z trivial).hom.comp
        (c.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom))) := by
  refine ext_of_isAffine ?_
  set θ : K →+* C.presheaf.stalk z := (C.presheaf.germ ⊤ z trivial).hom.comp
    (c.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
  have h1 : (Spec.map (CommRingCat.ofHom θ)).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom θ ≫
        (Scheme.ΓSpecIso (C.presheaf.stalk z)).inv := by
    rw [← Iso.inv_comp_eq]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  have h2 : CommRingCat.ofHom θ =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ c.appTop ≫ C.presheaf.germ ⊤ z trivial := by
    ext a
    rfl
  have h3 : (Spec (C.presheaf.stalk z)).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (C.presheaf.stalk z)).Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show (homOfLE _).op = 𝟙 (Opposite.op ⊤) from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id _ _
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, h3, Category.comp_id, h1, h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Extend

section Ticket

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
open Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType.P2mDimFormula

theorem ringKrullDim_eq_of_ringHom_isIntegral_of_injective {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (hint : f.IsIntegral) (hinj : Function.Injective f) :
    ringKrullDim R = ringKrullDim S :=
  RingHom.ringKrullDim_eq_of_isIntegral_of_injective f hint hinj

theorem exists_transcendental_finiteDimensional (k : Type u) (A : Type v) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (hA : ringKrullDim A = 1) :
    ∃ x : FractionRing A, Transcendental k x ∧
      FiniteDimensional (IntermediateField.adjoin k ({x} : Set (FractionRing A)))
        (FractionRing A) :=
  FractionRing.exists_transcendental_finiteDimensional k A hA

end Ticket

section Centre

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]

theorem exists_place_le_and_subset_nonunits (M : CurveModel k L) (A : Type u) [CommRing A]
    [Algebra k A] [Algebra A L] [IsScalarTower k A L]
    (hinj : Function.Injective (algebraMap A L)) (𝔪 : Ideal A) [h𝔪 : 𝔪.IsMaximal] (h𝔪0 : 𝔪 ≠ ⊥) :
    ∃ P : Place k L, (∀ a : A, algebraMap A L a ∈ P.toValuationSubring) ∧
      ∀ m ∈ 𝔪, algebraMap A L m ∈ P.toValuationSubring.nonunits := by
  classical
  set ι := algebraMap A L with hι
  let A' : Subring L := ι.range
  let e : A ≃+* A' := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  let I : Ideal A' := 𝔪.comap e.symm.toRingHom
  have hI : I ≠ ⊤ := Ideal.comap_ne_top _ h𝔪.ne_top
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hAmem : ∀ a : A, ι a ∈ V := fun a => hAV ⟨a, rfl⟩
  have hmnon : ∀ m ∈ 𝔪, ι m ∈ V.nonunits := by
    intro m hm
    refine hIV ⟨e m, ?_, rfl⟩
    change e.symm.toRingHom (e m) ∈ 𝔪
    simpa using hm
  have hkV : ∀ a : k, algebraMap k L a ∈ V := fun a => by
    rw [IsScalarTower.algebraMap_apply k A L]; exact hAmem _
  obtain ⟨m, hm𝔪, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔪0
  have hVtop : V ≠ ⊤ := by
    intro hV
    have h1 : ι m ∈ V.nonunits := hmnon m hm𝔪
    rw [ValuationSubring.mem_nonunits_iff_or] at h1
    rcases h1 with h1 | h1
    · exact hm0 (hinj (by rw [h1, map_zero]))
    · exact h1 (hV ▸ ValuationSubring.mem_top _)
  let C := M.C
  let kV : k →+* V := (algebraMap k L).codRestrict V.toSubring hkV
  let i₂ : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom kV)
  let eKL : C.presheaf.stalk (genericPoint C) ⟶ CommRingCat.of L :=
    CommRingCat.ofHom (M.ffEquiv.symm : C.functionField →+* L)
  let i₁ : Spec (CommRingCat.of L) ⟶ C := Spec.map eKL ≫ C.fromSpecStalk (genericPoint C)
  have hsq : i₁ ≫ M.toBase = Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ i₂ := by
    simp only [i₁, i₂, Category.assoc, fromSpecStalk_comp_eq, ← Spec.map_comp]
    congr 1
    ext a
    change M.ffEquiv.symm (baseToFunctionField M.toBase a) = algebraMap k L a
    rw [← M.ffEquiv_algebraMap, RingEquiv.symm_apply_apply]
  obtain ⟨l, hl₁, hl₂⟩ := (existence_of_isProper M.toBase
    { R := V, K := L, i₁ := i₁, i₂ := i₂, commSq := ⟨hsq⟩ }).exists_lift
  let θ := Scheme.stalkClosedPointTo l
  have : IsLocalHom θ.hom := inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo l).hom)
  have hθl : Spec.map θ ≫ C.fromSpecStalk _ = l := Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
  let g : C.presheaf.stalk (l (IsLocalRing.closedPoint V)) →+* L :=
    (M.ffEquiv.symm : C.functionField →+* L).comp
      (algebraMap (C.presheaf.stalk (l (IsLocalRing.closedPoint V))) C.functionField)
  have hg : Function.Injective g :=
    M.ffEquiv.symm.injective.comp
      (IsFractionRing.injective (C.presheaf.stalk (l (IsLocalRing.closedPoint V))) C.functionField)
  have hcompat : ∀ s, algebraMap V L (θ.hom s) = g s := by
    have key : θ ≫ CommRingCat.ofHom (algebraMap V L) =
        C.presheaf.stalkSpecializes (genericPoint_specializes (l (IsLocalRing.closedPoint V))) ≫
          eKL := by
      apply Spec.map_injective
      rw [← cancel_mono (C.fromSpecStalk (l (IsLocalRing.closedPoint V))), Spec.map_comp,
        Category.assoc, hθl, hl₁, Spec.map_comp, Category.assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    intro s
    have h1 := congrArg (fun φ : C.presheaf.stalk _ ⟶ CommRingCat.of L => φ.hom s) key
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h1
    rw [h1]
    change M.ffEquiv.symm ((C.presheaf.stalkSpecializes
      (genericPoint_specializes (l (IsLocalRing.closedPoint V)))).hom s) = g s
    rw [← ofHom_algebraMap_stalk_functionField]
    rfl
  have hvz : ValuationRing (C.presheaf.stalk (l (IsLocalRing.closedPoint V))) :=
    valuationRing_stalk M.toBase _
  let W : ValuationSubring L :=
    { toSubring := g.range
      mem_or_inv_mem' := fun x => by
        rcases ValuationRing.isInteger_or_isInteger
          (C.presheaf.stalk (l (IsLocalRing.closedPoint V))) (M.ffEquiv x) with ⟨s, hs⟩ | ⟨s, hs⟩
        · refine Or.inl ⟨s, ?_⟩
          change M.ffEquiv.symm (algebraMap _ _ s) = x
          rw [hs, RingEquiv.symm_apply_apply]
        · refine Or.inr ⟨s, ?_⟩
          change M.ffEquiv.symm (algebraMap _ _ s) = x⁻¹
          rw [hs, ← map_inv₀, RingEquiv.symm_apply_apply] }
  have hsub : W.toSubring ≤ V.toSubring := by
    rintro _ ⟨s, rfl⟩
    rw [← hcompat]
    exact (θ.hom s).2
  have hWV : W.toLocalSubring ≤ V.toLocalSubring := by
    refine ⟨hsub, ⟨?_⟩⟩
    intro a hu
    obtain ⟨s, hs⟩ : (a : L) ∈ g.range := a.2
    have e0 : Subring.inclusion hsub a = θ.hom s := by
      apply Subtype.ext
      change (a : L) = algebraMap V L (θ.hom s)
      rw [hcompat, hs]
    have hu0 : IsUnit (θ.hom s) := by
      have hu' := e0 ▸ hu
      exact hu'
    have hs' : IsUnit s := (isUnit_map_iff θ.hom s).mp hu0
    rw [show a = g.rangeRestrict s from Subtype.ext hs.symm]
    exact hs'.map _
  have hVW : V.toLocalSubring ≤ W.toLocalSubring := W.isMax_toLocalSubring hWV
  have hVsub : ∀ v : V, (v : L) ∈ g.range := fun v => hVW.1 v.2
  have hθbij : Function.Bijective θ.hom := by
    constructor
    · intro s t hst
      apply hg
      rw [← hcompat, ← hcompat, hst]
    · intro v
      obtain ⟨s, hs⟩ := hVsub v
      exact ⟨s, Subtype.ext ((hcompat s).trans hs)⟩
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  let eθ : C.presheaf.stalk (l (IsLocalRing.closedPoint V)) ≃+* V :=
    RingEquiv.ofBijective (θ.hom : C.presheaf.stalk (l (IsLocalRing.closedPoint V)) →+* V) hθbij
  have : IsNoetherianRing V := isNoetherianRing_of_ringEquiv _ eθ
  have hPIR : IsPrincipalIdealRing V :=
    IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout (R := V)
  exact ⟨⟨V, hkV, hVtop, hPIR⟩, hAmem, hmnon⟩

end Centre

section Main

theorem isClosed_singleton_opens {X : Scheme.{u}} (U : X.Opens) (x : X) (hx : x ∈ U)
    (hcl : IsClosed ({x} : Set X)) : IsClosed ({(⟨x, hx⟩ : U)} : Set U) := by
  have : ({(⟨x, hx⟩ : U)} : Set U) = U.ι ⁻¹' {x} := by
    ext u
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro rfl; rfl
    · intro h; exact Subtype.ext h
  rw [this]
  exact hcl.preimage U.ι.continuous

theorem main {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (y : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated y] [LocallyOfFiniteType y] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : ringKrullDim A = 1) (φ : Spec (CommRingCat.of A) ⟶ Y)
    (hφ : φ ≫ y = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) (_ : IsProper c)
      (_ : SmoothOfRelativeDimension 1 c) (_ : IsIntegral C) (U : C.Opens)
      (ψ : (U : Scheme.{u}) ⟶ Y), ψ ≫ y = U.ι ≫ c ∧
      ∀ a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A),
        a ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _ →
        ∃ p : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}), p ≫ U.ι ≫ c = 𝟙 _ ∧ p ≫ ψ = a ≫ φ := by
  classical
  let L := FractionRing A
  obtain ⟨M⟩ : Nonempty (CurveModel k L) :=
    CurveModel.nonempty_of_perfectField k L (exists_transcendental_finiteDimensional k A hA)
  have : Y.IsSeparated := isSeparated_of_over y
  let ρ : A →+* M.C.functionField := (M.ffEquiv : L →+* M.C.functionField).comp (algebraMap A L)
  let f₀ : Spec M.C.functionField ⟶ Y := Spec.map (CommRingCat.ofHom ρ) ≫ φ
  have hf₀ : f₀ ≫ y = M.C.fromSpecStalk (genericPoint M.C) ≫ M.toBase := by
    rw [fromSpecStalk_genericPoint_comp_eq]
    have hρk : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom ρ =
        CommRingCat.ofHom (baseToFunctionField M.toBase) := by
      ext a
      change M.ffEquiv (algebraMap A L (algebraMap k A a)) = baseToFunctionField M.toBase a
      rw [← IsScalarTower.algebraMap_apply, M.ffEquiv_algebraMap]
    exact (Category.assoc (Spec.map (CommRingCat.ofHom ρ)) φ y).trans
      ((congrArg (fun q => Spec.map (CommRingCat.ofHom ρ) ≫ q) hφ).trans
        ((Spec.map_comp (CommRingCat.ofHom (algebraMap k A))
          (CommRingCat.ofHom ρ)).symm.trans (congrArg Spec.map hρk)))
  let f₁ : M.C.PartialMap Y := Scheme.PartialMap.ofFromSpecStalk M.toBase y f₀ hf₀
  have hf₁ : f₁.hom ≫ y = f₁.domain.ι ≫ M.toBase := Scheme.PartialMap.ofFromSpecStalk_comp _ _ _ _
  have hη : genericPoint M.C ∈ f₁.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  have hf₁η : f₁.fromSpecStalkOfMem hη = f₀ :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
  let r : M.C ⤏ Y := f₁.toRationalMap
  let U : M.C.Opens := r.toPartialMap.domain
  let ψ : (U : Scheme.{u}) ⟶ Y := r.toPartialMap.hom
  have hψ : ψ ≫ y = U.ι ≫ M.toBase := by
    have hle : f₁.domain ≤ U := f₁.le_domain_toRationalMap
    have : IsDominant (M.C.homOfLE hle) := Opens.isDominant_homOfLE f₁.dense_domain hle
    have : IsReduced (U : Scheme.{u}) := isReduced_of_isOpenImmersion U.ι
    apply ext_of_isDominant (M.C.homOfLE hle)
    have key : M.C.homOfLE hle ≫ ψ = f₁.hom := f₁.toPartialMap_toRationalMap_restrict
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun q => q ≫ y) key).trans
        (hf₁.trans ((congrArg (fun q => q ≫ M.toBase) (M.C.homOfLE_ι hle)).symm.trans
          (Category.assoc _ _ _))))
  refine ⟨M.C, M.toBase, inferInstance, inferInstance, inferInstance, U, ψ, hψ, ?_⟩
  intro a ha
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let 𝔪pt : Spec (CommRingCat.of A) := a (IsLocalRing.closedPoint k)
  have h𝔪 : 𝔪pt.asIdeal.IsMaximal := by
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal 𝔪pt).mp
      ((pointEquivClosedPoint (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ⟨a, ha⟩).2
  have h𝔪0 : 𝔪pt.asIdeal ≠ ⊥ := by
    intro hbot
    have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim A := by rw [hA]
    rw [ringKrullDim, Order.one_le_krullDim_iff] at h1
    obtain ⟨p, q, hpq⟩ := h1
    have hp : p.asIdeal = ⊥ := by
      have := h𝔪.eq_of_le p.isPrime.ne_top (hbot ▸ bot_le)
      rw [← this, hbot]
    have hq : q.asIdeal = ⊥ := by
      have := h𝔪.eq_of_le q.isPrime.ne_top (hbot ▸ bot_le)
      rw [← this, hbot]
    exact (ne_of_lt hpq) (PrimeSpectrum.ext (hp.trans hq.symm))
  obtain ⟨P, hAP, hmP⟩ := exists_place_le_and_subset_nonunits M A
    (IsFractionRing.injective A L) 𝔪pt.asIdeal h𝔪0
  obtain ⟨x, hxP⟩ := M.placeOfPoint_bijective.2 P
  let gx : M.C.presheaf.stalk x.1 →+* L :=
    (M.ffEquiv.symm : M.C.functionField →+* L).comp
      (algebraMap (M.C.presheaf.stalk x.1) M.C.functionField)
  have hgx : Function.Injective gx :=
    M.ffEquiv.symm.injective.comp (IsFractionRing.injective (M.C.presheaf.stalk x.1)
      M.C.functionField)
  have hst : gx.range = P.toValuationSubring.toSubring := by
    have := M.range_stalk_eq x
    rw [hxP] at this
    exact this
  have hAr : ∀ a' : A, algebraMap A L a' ∈ gx.range := fun a' => by rw [hst]; exact hAP a'
  have hVr : ∀ s, gx s ∈ P.toValuationSubring := fun s => by
    have : gx s ∈ gx.range := ⟨s, rfl⟩
    rw [hst] at this
    exact this
  let eg : M.C.presheaf.stalk x.1 ≃+* gx.range := RingEquiv.ofBijective gx.rangeRestrict
    ⟨fun s t h => hgx (congrArg Subtype.val h), gx.rangeRestrict_surjective⟩
  let α : A →+* M.C.presheaf.stalk x.1 :=
    eg.symm.toRingHom.comp ((algebraMap A L).codRestrict gx.range hAr)
  have hα : ∀ a' : A, gx (α a') = algebraMap A L a' := fun a' => by
    have h1 : eg (eg.symm ((algebraMap A L).codRestrict gx.range hAr a')) =
        (algebraMap A L).codRestrict gx.range hAr a' := eg.apply_symm_apply _
    exact congrArg Subtype.val h1
  have hcomap : Ideal.comap α (IsLocalRing.maximalIdeal _) = 𝔪pt.asIdeal := by
    symm
    refine h𝔪.eq_of_le (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top) ?_
    intro m hm
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    let gV : M.C.presheaf.stalk x.1 →+* P.toValuationSubring :=
      gx.codRestrict P.toValuationSubring.toSubring hVr
    have hu' : IsUnit (gV (α m)) := hu.map gV
    have hnon : (gV (α m) : L) ∈ P.toValuationSubring.nonunits := by
      change gx (α m) ∈ _
      rw [hα]
      exact hmP m hm
    rw [ValuationSubring.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal] at hnon
    exact hnon hu'
  let lx : Spec (M.C.presheaf.stalk x.1) ⟶ Y := Spec.map (CommRingCat.ofHom α) ≫ φ
  have hgerm : ∀ t : k, gx ((M.C.presheaf.germ ⊤ x.1 trivial).hom
      (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom t))) = algebraMap k L t :=
        by
    intro t
    change M.ffEquiv.symm (algebraMap _ M.C.functionField ((M.C.presheaf.germ ⊤ x.1 trivial).hom
      _)) = _
    have h1 : algebraMap (M.C.presheaf.stalk x.1) M.C.functionField
        ((M.C.presheaf.germ ⊤ x.1 trivial).hom
          (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom t))) =
        baseToFunctionField M.toBase t := by
      have he := TopCat.Presheaf.germ_stalkSpecializes M.C.presheaf
        (U := ⊤) (y := x.1) trivial (genericPoint_specializes x.1)
      exact (congrArg (fun q : M.C.presheaf.stalk x.1 ⟶ M.C.functionField =>
        q.hom ((M.C.presheaf.germ ⊤ x.1 trivial).hom
          (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom t))))
            (ofHom_algebraMap_stalk_functionField x.1)).trans
        (congrArg (fun q : Γ(M.C, ⊤) ⟶ M.C.functionField =>
          q.hom (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom t))) he)
    rw [h1, ← M.ffEquiv_algebraMap, RingEquiv.symm_apply_apply]
  have hlx : lx ≫ y = M.C.fromSpecStalk x.1 ≫ M.toBase := by
    have hαk : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom α =
        CommRingCat.ofHom ((M.C.presheaf.germ ⊤ x.1 trivial).hom.comp
          (M.toBase.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) := by
      ext t
      apply hgx
      change gx (α (algebraMap k A t)) = gx ((M.C.presheaf.germ ⊤ x.1 trivial).hom
        (M.toBase.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom t)))
      rw [hα, hgerm, ← IsScalarTower.algebraMap_apply]
    exact (Category.assoc (Spec.map (CommRingCat.ofHom α)) φ y).trans
      ((congrArg (fun q => Spec.map (CommRingCat.ofHom α) ≫ q) hφ).trans
        ((Spec.map_comp (CommRingCat.ofHom (algebraMap k A)) (CommRingCat.ofHom α)).symm.trans
          ((congrArg Spec.map hαk).trans (fromSpecStalk_comp_eq M.toBase x.1).symm)))
  let g₁ : M.C.PartialMap Y := Scheme.PartialMap.ofFromSpecStalk M.toBase y lx hlx
  have hxg₁ : x.1 ∈ g₁.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  have hg₁x : g₁.fromSpecStalkOfMem hxg₁ = lx :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
  have hg₁r : g₁.toRationalMap = r := by
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.RationalMap.fromFunctionField_toRationalMap,
      partialMap_fromFunctionField_eq_of_mem g₁ hxg₁, hg₁x,
      partialMap_fromFunctionField_eq_of_mem f₁ hη, hf₁η]
    have hspec : M.C.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint M.C)) = 𝟙 _
      :=
      TopCat.Presheaf.stalkSpecializes_refl _ _
    have hαρ : CommRingCat.ofHom α ≫
        M.C.presheaf.stalkSpecializes (genericPoint_specializes x.1) = CommRingCat.ofHom ρ := by
      ext a'
      apply M.ffEquiv.symm.injective
      change M.ffEquiv.symm
        ((M.C.presheaf.stalkSpecializes (genericPoint_specializes x.1)).hom (α a')) =
          M.ffEquiv.symm (M.ffEquiv (algebraMap A L a'))
      rw [RingEquiv.symm_apply_apply, ← hα a', ← ofHom_algebraMap_stalk_functionField]
      rfl
    have hl : Spec.map (M.C.presheaf.stalkSpecializes (genericPoint_specializes x.1)) ≫ lx = f₀ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun q => q ≫ φ)
          ((Spec.map_comp (CommRingCat.ofHom α)
            (M.C.presheaf.stalkSpecializes (genericPoint_specializes x.1))).symm.trans
              (congrArg Spec.map hαρ))))
    have hr : Spec.map
        (M.C.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint M.C))) ≫ f₀ = f₀ :=
          by
      rw [hspec, Spec.map_id, Category.id_comp]
    exact hl.trans hr.symm
  have hxU : x.1 ∈ U := by
    have : x.1 ∈ g₁.toRationalMap.domain := g₁.le_domain_toRationalMap hxg₁
    rw [hg₁r] at this
    exact this
  have hψx : ψ ⟨x.1, hxU⟩ = φ 𝔪pt := by
    have key : ∀ (r' : M.C ⤏ Y) (hr : g₁.toRationalMap = r') (h : g₁.domain ≤
      r'.toPartialMap.domain),
        M.C.homOfLE h ≫ r'.toPartialMap.hom = g₁.hom := by
      rintro _ rfl h
      exact g₁.toPartialMap_toRationalMap_restrict
    have hle : g₁.domain ≤ U := fun z hz => by
      have : z ∈ g₁.toRationalMap.domain := g₁.le_domain_toRationalMap hz
      rw [hg₁r] at this
      exact this
    have h1 : ψ ⟨x.1, hxU⟩ = (M.C.homOfLE hle ≫ ψ) ⟨x.1, hxg₁⟩ :=
      ((Scheme.Hom.comp_apply (M.C.homOfLE hle) ψ ⟨x.1, hxg₁⟩).trans
        (congrArg ψ (Subtype.ext (Scheme.homOfLE_apply hle ⟨x.1, hxg₁⟩)))).symm
    have h2' : g₁.domain.ι (g₁.domain.fromSpecStalkOfMem x.1 hxg₁
        (IsLocalRing.closedPoint _)) = x.1 :=
      (Scheme.Hom.comp_apply (g₁.domain.fromSpecStalkOfMem x.1 hxg₁) g₁.domain.ι
        (IsLocalRing.closedPoint _)).symm.trans
          ((congrArg (fun q : Spec (M.C.presheaf.stalk x.1) ⟶ M.C =>
            q (IsLocalRing.closedPoint _)) (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _)).trans
              Scheme.fromSpecStalk_closedPoint)
    have h2 : (⟨x.1, hxg₁⟩ : g₁.domain) =
        g₁.domain.fromSpecStalkOfMem x.1 hxg₁ (IsLocalRing.closedPoint _) :=
      Subtype.ext h2'.symm
    have hαpt : Spec.map (CommRingCat.ofHom α) (IsLocalRing.closedPoint _) = 𝔪pt :=
      PrimeSpectrum.ext hcomap
    exact h1.trans
      ((congrArg (fun q : (g₁.domain : Scheme.{u}) ⟶ Y => q ⟨x.1, hxg₁⟩)
        (key r hg₁r hle)).trans
          ((congrArg g₁.hom h2).trans
            ((Scheme.Hom.comp_apply (g₁.domain.fromSpecStalkOfMem x.1 hxg₁) g₁.hom
              (IsLocalRing.closedPoint _)).symm.trans
                ((congrArg (fun q : Spec (M.C.presheaf.stalk x.1) ⟶ Y =>
                  q (IsLocalRing.closedPoint _)) hg₁x).trans
                    ((Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom α)) φ
                      (IsLocalRing.closedPoint _)).trans (congrArg φ hαpt))))))
  have hxcl : IsClosed ({(⟨x.1, hxU⟩ : U)} : Set U) := isClosed_singleton_opens U x.1 hxU x.2
  refine ⟨pointOfClosedPoint (U.ι ≫ M.toBase) ⟨x.1, hxU⟩ hxcl, pointOfClosedPoint_comp _ _ _, ?_⟩
  have hφy : (a ≫ φ) ≫ y = 𝟙 _ := by rw [Category.assoc, hφ, ha]
  refine ext_of_apply_closedPoint_eq y ?_ hφy ?_
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun q => pointOfClosedPoint (U.ι ≫ M.toBase) ⟨x.1, hxU⟩ hxcl ≫ q) hψ).trans
        (pointOfClosedPoint_comp (U.ι ≫ M.toBase) ⟨x.1, hxU⟩ hxcl))
  · exact (Scheme.Hom.comp_apply
      (pointOfClosedPoint (U.ι ≫ M.toBase) ⟨x.1, hxU⟩ hxcl) ψ (IsLocalRing.closedPoint k)).trans
        ((congrArg ψ (pointOfClosedPoint_apply (U.ι ≫ M.toBase) ⟨x.1, hxU⟩ hxcl
          (IsLocalRing.closedPoint k))).trans
            (hψx.trans (Scheme.Hom.comp_apply a φ (IsLocalRing.closedPoint k)).symm))

end Main

end P2mNormOpen

end
end AlgebraicCurves.Geometry.Curves.Proofs.OpenCurveFactorization

universe u v

open AlgebraicCurves.Geometry.Curves.Proofs.OpenCurveFactorization in
open CategoryTheory AlgebraicGeometry in
theorem AlgebraicGeometry.exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated y] [LocallyOfFiniteType y] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : ringKrullDim A = 1) (φ : Spec (CommRingCat.of A) ⟶ Y)
    (hφ : φ ≫ y = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) (_ : IsProper c)
      (_ : SmoothOfRelativeDimension 1 c) (_ : IsIntegral C) (U : C.Opens)
      (ψ : (U : Scheme.{u}) ⟶ Y), ψ ≫ y = U.ι ≫ c ∧
      ∀ a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A),
        a ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _ →
        ∃ p : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}), p ≫ U.ι ≫ c = 𝟙 _ ∧ p ≫ ψ = a ≫ φ :=
  P2mNormOpen.main y A hA φ hφ
end ProofImplementation

end Src_DotTwoChevalleyPort050

section Src_DotTwoNeronPort165

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection

universe u

open CategoryTheory
open Opposite
open AlgebraicGeometry
open TopologicalSpace
open CategoryTheory.MonoidalCategory

namespace PicTanH

variable {X Y Z : Scheme.{u}}

theorem pullbackLocalSection_openImmersion (j : X ⟶ Y) [IsOpenImmersion j] (L : Y.Modules) (U :
  Y.Opens)
    (s : Γ(L, U)) :
    Scheme.Modules.pullbackLocalSection j s =
      ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app L).app (j ⁻¹ᵁ U)
        (((Scheme.Modules.restrictAdjunction j).unit.app L).app U s) := by
  rw [Scheme.Modules.pullbackLocalSection_def]
  have h := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
    (Scheme.Modules.pullbackPushforwardAdjunction j) L
  change _ = ((Scheme.Modules.restrictAdjunction j).unit.app L ≫
    (Scheme.Modules.pushforward j).map ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app
      L)).app U s
  rw [show Scheme.Modules.restrictFunctorIsoPullback j =
    (Scheme.Modules.restrictAdjunction j).leftAdjointUniq
      (Scheme.Modules.pullbackPushforwardAdjunction j) from rfl, h]

theorem pullbackComp_hom_app_app_pullbackLocalSection (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules) (U :
  Z.Opens)
    (s : Γ(L, U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app L).app (f ⁻¹ᵁ (g ⁻¹ᵁ U))
        (Scheme.Modules.pullbackLocalSection f (Scheme.Modules.pullbackLocalSection g s)) =
      Scheme.Modules.pullbackLocalSection (f ≫ g) s := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv L
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  have h' := congrArg (fun k => Scheme.Modules.Hom.app k U s) h
  simp only [Scheme.Modules.Hom.comp_app, Adjunction.comp_unit_app,
    Scheme.Modules.pushforward_map_app, Functor.comp_obj,
    Scheme.Modules.pushforwardComp_hom_app_app] at h'
  have key : Scheme.Modules.pullbackLocalSection f (Scheme.Modules.pullbackLocalSection g s) =
      ((Scheme.Modules.pullbackComp f g).inv.app L).app _ (Scheme.Modules.pullbackLocalSection (f
        ≫ g) s) := by
    rw [Scheme.Modules.pullbackLocalSection_def, Scheme.Modules.pullbackLocalSection_def,
      Scheme.Modules.pullbackLocalSection_def]
    exact h'
  rw [key]
  have h2 := congrArg (fun k => Scheme.Modules.Hom.app k ((f ≫ g) ⁻¹ᵁ U)
    (Scheme.Modules.pullbackLocalSection (f ≫ g) s))
    ((Scheme.Modules.pullbackComp f g).inv_hom_id_app L)
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, Scheme.Modules.Hom.id_app,
    CategoryTheory.id_apply] at h2
  exact h2

end PicTanH

namespace PicTanH

variable {X Y : Scheme.{u}}

theorem isFrameOn_of_map {M : X.Modules} {U U' W : X.Opens} (h : U' ≤ U) (hW : W ≤ U') {t : Γ(M, U)}
    (ht : Scheme.Modules.IsFrameOn (M.presheaf.map (homOfLE h).op t) W) : Scheme.Modules.IsFrameOn
      t W := by
  intro W' hW'U hW'W
  have e : M.presheaf.map (homOfLE hW'U).op t =
      M.presheaf.map (homOfLE (hW'W.trans hW)).op (M.presheaf.map (homOfLE h).op t) := by
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]; rfl
  rw [e]
  exact ht (hW'W.trans hW) hW'W

theorem bijective_smul_congr {M : Y.Modules} {U₀ W₁ W₂ : Y.Opens} (h : W₁ = W₂) (h₁ : W₁ ≤ U₀) (h₂
  : W₂ ≤ U₀)
    (r : Γ(M, U₀)) (hb : Function.Bijective fun g : Γ(Y, W₁) => g • M.presheaf.map (homOfLE h₁).op
      r) :
    Function.Bijective fun g : Γ(Y, W₂) => g • M.presheaf.map (homOfLE h₂).op r := by
  subst h; exact hb

theorem isFrameOn_pullbackLocalSection_congr {f f' : X ⟶ Y} (h : f = f') {L : Y.Modules} {U V :
  Y.Opens}
    (s : Γ(L, U)) (hs : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f s) (f ⁻¹ᵁ
      V)) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f' s) (f' ⁻¹ᵁ V) := by
  subst h; exact hs

section Restrict

variable (j : X ⟶ Y) [IsOpenImmersion j] (L : Y.Modules)

theorem restrict_map_unit {U : Y.Opens} {W : X.Opens} (hW : W ≤ j ⁻¹ᵁ U) (s : Γ(L, U)) :
    (L.restrict j).presheaf.map (homOfLE hW).op
      (show Γ(L.restrict j, j ⁻¹ᵁ U) from ((Scheme.Modules.restrictAdjunction j).unit.app L).app U
        s) =
      (show Γ(L.restrict j, W) from
        L.presheaf.map (homOfLE ((j.image_mono hW).trans (j.image_preimage_le U))).op s) := by
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  change (L.presheaf.map _ ≫ L.presheaf.map _) s = _
  rw [← Functor.map_comp]
  rfl

theorem isFrameOn_restrict_unit {U V : Y.Opens} {s : Γ(L, U)} (hs : Scheme.Modules.IsFrameOn s V) :
    Scheme.Modules.IsFrameOn
      (show Γ(L.restrict j, j ⁻¹ᵁ U) from ((Scheme.Modules.restrictAdjunction j).unit.app L).app U
        s) (j ⁻¹ᵁ V) := by
  intro W hWU hWV
  rw [restrict_map_unit j L hWU s]
  have hb := hs ((j.image_mono hWU).trans (j.image_preimage_le U))
    ((j.image_mono hWV).trans (j.image_preimage_le V))
  have : (fun g : Γ(X, W) => g • (show Γ(L.restrict j, W) from
      L.presheaf.map (homOfLE ((j.image_mono hWU).trans (j.image_preimage_le U))).op s)) =
      (fun g' : Γ(Y, j ''ᵁ W) => g' • L.presheaf.map
        (homOfLE ((j.image_mono hWU).trans (j.image_preimage_le U))).op s) ∘
        (fun g => (j.appIso W).inv.hom g) := rfl
  rw [this]
  exact hb.comp (ConcreteCategory.bijective_of_isIso (j.appIso W).inv)

end Restrict

end PicTanH

namespace PicTanH

variable {X Y : Scheme.{u}}

section Restrict2

variable (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules)

theorem image_preimage_eq_of_le {W : X.Opens} {W' : Y.Opens} (h : W' ≤ j ''ᵁ W) : j ''ᵁ (j ⁻¹ᵁ W')
  = W' := by
  rw [j.image_preimage_eq_opensRange_inf]
  exact inf_eq_right.2 (h.trans (by rw [← j.image_top_eq_opensRange]; exact j.image_mono le_top))

theorem isFrameOn_of_restrict_unit {U₀ : Y.Opens} (r : Γ(M, U₀)) {W : X.Opens}
    (h : Scheme.Modules.IsFrameOn
      (show Γ(M.restrict j, j ⁻¹ᵁ U₀) from ((Scheme.Modules.restrictAdjunction j).unit.app M).app
        U₀ r) W) :
    Scheme.Modules.IsFrameOn r (j ''ᵁ W) := by
  intro W' hW'U hW'W
  have hW''U : j ⁻¹ᵁ W' ≤ j ⁻¹ᵁ U₀ := fun _ hx => hW'U hx
  have hW''W : j ⁻¹ᵁ W' ≤ W := by
    intro x hx
    have : x ∈ j ⁻¹ᵁ (j ''ᵁ W) := hW'W hx
    rwa [j.preimage_image_eq] at this
  have hb := h hW''U hW''W
  rw [restrict_map_unit j M hW''U r] at hb
  have e : (fun g : Γ(X, j ⁻¹ᵁ W') => g • (show Γ(M.restrict j, j ⁻¹ᵁ W') from
      M.presheaf.map (homOfLE ((j.image_mono hW''U).trans (j.image_preimage_le U₀))).op r)) =
      (fun g' : Γ(Y, j ''ᵁ (j ⁻¹ᵁ W')) => g' • M.presheaf.map
        (homOfLE ((j.image_mono hW''U).trans (j.image_preimage_le U₀))).op r) ∘
        (fun g => (j.appIso (j ⁻¹ᵁ W')).inv.hom g) := rfl
  rw [e] at hb
  have hb' : Function.Bijective (fun g' : Γ(Y, j ''ᵁ (j ⁻¹ᵁ W')) => g' • M.presheaf.map
      (homOfLE ((j.image_mono hW''U).trans (j.image_preimage_le U₀))).op r) := by
    exact (Function.Bijective.of_comp_iff
      (fun g' : Γ(Y, j ''ᵁ (j ⁻¹ᵁ W')) => g' • M.presheaf.map
        (homOfLE ((j.image_mono hW''U).trans (j.image_preimage_le U₀))).op r)
      (ConcreteCategory.bijective_of_isIso (j.appIso (j ⁻¹ᵁ W')).inv)).mp hb
  exact bijective_smul_congr (image_preimage_eq_of_le j (W := W) hW'W) _ hW'U r hb'

end Restrict2

end PicTanH

namespace PicTanH

variable {X Y : Scheme.{u}}

theorem iso_inv_hom_app_apply {M N : X.Modules} (e : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    e.inv.app U (e.hom.app U x) = x := by
  rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
    Scheme.Modules.Hom.id_app]
  rfl

theorem isFrameOn_of_map_iso {M N : X.Modules} (e : M ≅ N) {U V : X.Opens} {s : Γ(M, U)}
    (h : Scheme.Modules.IsFrameOn (e.hom.app U s) V) : Scheme.Modules.IsFrameOn s V := by
  have := h.map_iso e.symm
  rwa [Iso.symm_hom, iso_inv_hom_app_apply] at this

theorem isFrameOn_pullbackLocalSection_congr' {f f' : X ⟶ Y} (h : f = f') {L : Y.Modules} {U :
  Y.Opens}
    {W : X.Opens} (s : Γ(L, U)) (hs : Scheme.Modules.IsFrameOn
      (Scheme.Modules.pullbackLocalSection f s) W) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f' s) W := by
  subst h; exact hs

section OwnDomain

variable {L : Y.Modules} (U : Y.Opens) (s : Γ(L, U))

theorem exists_iso_of_isFrameOn_self (hs : Scheme.Modules.IsFrameOn s U) :
    ∃ e : (𝟙_ (U : Scheme.{u}).Modules) ≅ (Scheme.Modules.pullback U.ι).obj L,
      e.hom.app ⊤ (Scheme.Modules.unitSection ⊤) =
        ((Scheme.Modules.pullback U.ι).obj L).presheaf.map
          (homOfLE (show (⊤ : (U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U
            by rw [Scheme.Opens.ι_preimage_self])).op
          (Scheme.Modules.pullbackLocalSection U.ι s) := by
  have ht : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection U.ι s) (U.ι ⁻¹ᵁ U) := by
    rw [pullbackLocalSection_openImmersion]
    exact (isFrameOn_restrict_unit U.ι L hs).map_iso ((Scheme.Modules.restrictFunctorIsoPullback
      U.ι).app L)
  have hle : ∀ W : (U : Scheme.{u}).Opens, W ≤ U.ι ⁻¹ᵁ U := fun W => by
    rw [Scheme.Opens.ι_preimage_self]; exact le_top
  let fam : ((Scheme.Modules.pullback U.ι).obj L).sections :=
    PresheafOfModules.sectionsMk
      (fun W => ((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE (hle W.unop)).op
        (Scheme.Modules.pullbackLocalSection U.ι s))
      (fun W W' i => by
        change (((Scheme.Modules.pullback U.ι).obj L).presheaf.map _ ≫
          ((Scheme.Modules.pullback U.ι).obj L).presheaf.map i) _ = _
        rw [← Functor.map_comp]
        rfl)
  obtain ⟨μ, hμdef⟩ : ∃ μ : (𝟙_ (U : Scheme.{u}).Modules) ⟶ (Scheme.Modules.pullback U.ι).obj L,
      μ = (((Scheme.Modules.pullback U.ι).obj L).unitHomEquiv).symm fam := ⟨_, rfl⟩
  have hμ : ∀ W : (U : Scheme.{u}).Opens, μ.app W (Scheme.Modules.unitSection W) =
      ((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE (hle W)).op
        (Scheme.Modules.pullbackLocalSection U.ι s) := by
    intro W
    have h1 := SheafOfModules.unitHomEquiv_apply_coe _ μ (op W)
    rw [hμdef] at h1
    erw [Equiv.apply_symm_apply] at h1
    rw [hμdef]
    exact h1.symm
  have : IsIso μ := Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top μ (fun _ : Unit => ⊤)
    (iSup_const)
    (fun _ => Scheme.Modules.unitSection ⊤)
    (fun _ => ((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE (hle ⊤)).op
      (Scheme.Modules.pullbackLocalSection U.ι s))
    (fun _ => Scheme.Modules.isFrameOn_unitSection _)
    (fun _ => by
      have := ht.map (homOfLE (hle ⊤))
      intro W hW _
      exact this hW (hle W))
    (fun _ => hμ ⊤)
  exact ⟨asIso μ, hμ ⊤⟩

end OwnDomain

end PicTanH

namespace PicTanH

variable {X Y : Scheme.{u}}

theorem isFrameOn_pullbackLocalSection_self (φ : X ⟶ Y) {L : Y.Modules} (U : Y.Opens) (s : Γ(L, U))
    (hs : Scheme.Modules.IsFrameOn s U) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection φ s) (φ ⁻¹ᵁ U) := by
  obtain ⟨e, he⟩ := exists_iso_of_isFrameOn_self U s hs
  have hle : (⊤ : (U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U := by rw [Scheme.Opens.ι_preimage_self]
  let Θ : (𝟙_ ((φ ⁻¹ᵁ U : X.Opens) : Scheme.{u}).Modules) ≅
      (Scheme.Modules.pullback (φ ∣_ U)).obj ((Scheme.Modules.pullback U.ι).obj L) :=
    (Scheme.Modules.pullbackTensorUnitObjIso (φ ∣_ U)).symm ≪≫ (Scheme.Modules.pullback (φ ∣_
      U)).mapIso e
  have hΘ : Θ.hom.app ((φ ∣_ U) ⁻¹ᵁ ⊤) (Scheme.Modules.unitSection _) =
      Scheme.Modules.pullbackLocalSection (φ ∣_ U)
        (((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE hle).op
          (Scheme.Modules.pullbackLocalSection U.ι s)) := by
    rw [← he, Scheme.Modules.pullbackLocalSection_app]
    change ((Scheme.Modules.pullbackTensorUnitObjIso (φ ∣_ U)).inv ≫ (Scheme.Modules.pullback (φ
      ∣_ U)).map e.hom).app _ _ = _
    rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
    congr 1
    have h825 := Scheme.Modules.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
      (φ ∣_ U) ⊤
    rw [← h825, iso_inv_hom_app_apply]
  have hA : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection (φ ∣_ U)
      (((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE hle).op
        (Scheme.Modules.pullbackLocalSection U.ι s))) ⊤ := by
    rw [← hΘ]
    exact (Scheme.Modules.isFrameOn_unitSection _).map_iso Θ
  have hB : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection (φ ∣_ U)
      (Scheme.Modules.pullbackLocalSection U.ι s)) ⊤ := by
    rw [← Scheme.Modules.map_homOfLE_pullbackLocalSection] at hA
    exact isFrameOn_of_map _ le_top hA
  have hC : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection ((φ ⁻¹ᵁ U).ι ≫ φ) s) ⊤
    := by
    have := hB.map_iso ((Scheme.Modules.pullbackComp (φ ∣_ U) U.ι).app L)
    rw [Iso.app_hom] at this
    have key := pullbackComp_hom_app_app_pullbackLocalSection (φ ∣_ U) U.ι L U s
    exact isFrameOn_pullbackLocalSection_congr' (morphismRestrict_ι φ U) s (key ▸ this)
  have hD : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection (φ ⁻¹ᵁ U).ι
      (Scheme.Modules.pullbackLocalSection φ s)) ⊤ := by
    have key := pullbackComp_hom_app_app_pullbackLocalSection (φ ⁻¹ᵁ U).ι φ L U s
    exact isFrameOn_of_map_iso ((Scheme.Modules.pullbackComp (φ ⁻¹ᵁ U).ι φ).app L) (key.symm ▸ hC)
  rw [pullbackLocalSection_openImmersion] at hD
  have hE := isFrameOn_of_map_iso ((Scheme.Modules.restrictFunctorIsoPullback (φ ⁻¹ᵁ U).ι).app _) hD
  have hF := isFrameOn_of_restrict_unit (φ ⁻¹ᵁ U).ι _ _ hE
  rwa [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι] at hF

end PicTanH

end Scheme_Modules_IsFrameOn_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end ProofImplementation

noncomputable section
namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection
open CategoryTheory.MonoidalCategory
universe u
open CategoryTheory
open Opposite
open AlgebraicGeometry
open TopologicalSpace
theorem s4root_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection {X Y : Scheme.{u}}
  (φ : X ⟶ Y)
    {L : Y.Modules} {U V : Y.Opens} {s : Γ(L, U)} (hs : Scheme.Modules.IsFrameOn s V) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection φ s) (φ ⁻¹ᵁ V) := by
  have hs' : Scheme.Modules.IsFrameOn (L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) (U
    ⊓ V) :=
    (hs.map _).mono inf_le_right
  have h := PicTanH.isFrameOn_pullbackLocalSection_self φ (U ⊓ V) _ hs'
  rw [← Scheme.Modules.map_homOfLE_pullbackLocalSection] at h
  have h2 : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection φ s) (φ ⁻¹ᵁ (U ⊓ V)) :=
    PicTanH.isFrameOn_of_map _ le_rfl h
  apply Scheme.Modules.IsFrameOn.of_inf
  rw [inf_comm]
  exact h2

end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection

alias AlgebraicGeometry.Scheme.Modules.IsFrameOn.pullbackLocalSection := AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection.s4root_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection

end

end Src_DotTwoNeronPort165

section Src_DotTwoNeronPort260

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf.Leray
namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_nonempty_HTot_equiv

universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

noncomputable section

section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace Leray
namespace Stair

section Generic

variable {R : Type u} [CommRing R] {D : DoubleComplex.Bounded R}

theorem dTot_single_apply_succ {n pp q : ℕ} (h : pp + 1 + q = n + 1)
    (j : DoubleComplex.Diag n) (x : D.C j.1.1 j.1.2) (hne : pp + 1 ≠ j.1.1) :
    DoubleComplex.dTot D n
        (Pi.single (M := fun i : DoubleComplex.Diag n => D.C i.1.1 i.1.2) j x)
        ⟨(pp + 1, q), h⟩
      = D.dH pp q (Pi.single (M := fun i : DoubleComplex.Diag n => D.C i.1.1 i.1.2)
          j x ⟨(pp, q), by omega⟩) := by
  match q, h with
  | 0, h => exact DoubleComplex.dTot_apply_succ_zero h _
  | q' + 1, h =>
    rw [DoubleComplex.dTot_apply_succ_succ]
    refine add_eq_left.mpr ?_
    rw [Pi.single_eq_of_ne (fun heq => hne (congrArg (fun i => i.1.1) heq)), map_zero, smul_zero]

end Generic

section Edge

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')


def eK' (n : ℕ) :
    (OModulePresheaf.unit (p ≫ πZ)).cochain K' n →ₗ[R] DoubleComplex.Tot ((LerayDblCpx p πZ K K')) n :=
  (LinearMap.single R (fun i : DoubleComplex.Diag n => ((LerayDblCpx p πZ K K')).C i.1.1 i.1.2)
    ⟨(0, n), Nat.zero_add n⟩).comp (biAug p πZ K K' n)

theorem eK'_apply_zero {n : ℕ} (h : 0 + n = n) (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' n) :
    eK' p πZ K K' n y ⟨(0, n), h⟩ = biAug p πZ K K' n y :=
  Pi.single_eq_same (M := fun i : DoubleComplex.Diag n => ((LerayDblCpx p πZ K K')).C i.1.1 i.1.2) _ _

theorem eK'_apply_pos {n p' q : ℕ} (h : p' + 1 + q = n)
    (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' n) :
    eK' p πZ K K' n y ⟨(p' + 1, q), h⟩ = 0 := by
  change Pi.single (M := fun i : DoubleComplex.Diag n => ((LerayDblCpx p πZ K K')).C i.1.1 i.1.2)
    ⟨(0, n), Nat.zero_add n⟩ (biAug p πZ K K' n y) ⟨(p' + 1, q), h⟩ = 0
  exact Pi.single_eq_of_ne
    (fun heq => by simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq; omega) _

end Edge

section Main

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ] [IsSeparated (p ≫ πZ)]
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')


theorem dH_biAug (b : ℕ) (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' b) :
    ((LerayDblCpx p πZ K K')).dH 0 b (biAug p πZ K K' b y) = 0 :=
  LinearMap.mem_ker.mp (((rows_exact p πZ K K').2.1 b).ge ⟨y, rfl⟩)

theorem eK'_chain (n : ℕ) :
    DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n ∘ₗ eK' p πZ K K' n
      = eK' p πZ K K' (n + 1) ∘ₗ (OModulePresheaf.unit (p ≫ πZ)).d K' n := by
  refine LinearMap.ext fun y => funext fun ⟨⟨pp, q⟩, h⟩ => ?_
  change DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n (eK' p πZ K K' n y) ⟨(pp, q), h⟩
    = eK' p πZ K K' (n + 1) ((OModulePresheaf.unit (p ≫ πZ)).d K' n y) ⟨(pp, q), h⟩
  match pp, q, h with
  | 0, q' + 1, h =>
    obtain rfl : q' = n := by omega
    rw [DoubleComplex.dTot_apply_zero_succ, eK'_apply_zero, eK'_apply_zero]
    exact LinearMap.congr_fun (dV_comp_biAug p πZ K K' q') y
  | p' + 1, 0, h =>
    obtain rfl : p' = n := by omega
    rw [DoubleComplex.dTot_apply_succ_zero, eK'_apply_pos]
    rcases p' with _ | p''
    · rw [eK'_apply_zero]
      exact dH_biAug p πZ K K' 0 y
    · rw [eK'_apply_pos, map_zero]
  | p' + 1, q' + 1, h =>
    rw [DoubleComplex.dTot_apply_succ_succ, eK'_apply_pos, eK'_apply_pos, map_zero, smul_zero, add_zero]
    rcases p' with _ | p''
    · obtain rfl : q' + 1 = n := by omega
      rw [eK'_apply_zero]
      exact dH_biAug p πZ K K' (q' + 1) y
    · rw [eK'_apply_pos, map_zero]

theorem stair_surj (n : ℕ)
    (c : DoubleComplex.Tot ((LerayDblCpx p πZ K K')) (n + 1)) (hc : DoubleComplex.dTot ((LerayDblCpx p πZ K K')) (n + 1) c = 0) :
    ∃ (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' (n + 1)) (bb : DoubleComplex.Tot ((LerayDblCpx p πZ K K')) n),
      (OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y = 0 ∧
      c = eK' p πZ K K' (n + 1) y + DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n bb := by
  suffices H : ∀ P, ∀ c : DoubleComplex.Tot ((LerayDblCpx p πZ K K')) (n + 1),
      DoubleComplex.dTot ((LerayDblCpx p πZ K K')) (n + 1) c = 0 →
      (∀ pp q h, P < pp → c ⟨(pp, q), h⟩ = 0) →
      ∃ y bb, (OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y = 0 ∧
        c = eK' p πZ K K' (n + 1) y + DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n bb from
    H (n + 1) c hc fun pp q hpq hp => absurd hpq (by omega)
  intro P
  induction P with
  | zero =>
    intro c hc htop
    have hdH : ((LerayDblCpx p πZ K K')).dH 0 (n + 1) (c ⟨(0, n + 1), by omega⟩) = 0 := by
      have h1 := congrFun hc ⟨(1, n + 1), by omega⟩
      rwa [Pi.zero_apply, DoubleComplex.dTot_apply_succ_succ,
        htop 1 n (by omega) one_pos, map_zero, smul_zero, add_zero] at h1
    obtain ⟨y, hy⟩ := ((rows_exact p πZ K K').2.1 (n + 1)).le (LinearMap.mem_ker.mpr hdH)
    have hdy : (OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y = 0 := by
      have hcomm : ((LerayDblCpx p πZ K K')).dV 0 (n + 1) (biAug p πZ K K' (n + 1) y)
          = biAug p πZ K K' (n + 2) ((OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y) :=
        LinearMap.congr_fun (dV_comp_biAug p πZ K K' (n + 1)) y
      refine (rows_exact p πZ K K').2.2 (n + 2) ?_
      rw [map_zero, ← hcomm, hy]
      have h0 := congrFun hc ⟨(0, n + 2), by omega⟩
      rwa [Pi.zero_apply, DoubleComplex.dTot_apply_zero_succ] at h0
    refine ⟨y, 0, hdy, funext fun ⟨⟨pp, q⟩, hpq⟩ => ?_⟩
    simp only [Pi.add_apply, map_zero, Pi.zero_apply, add_zero]
    match pp, hpq with
    | 0, hpq =>
      obtain rfl : q = n + 1 := by omega
      rw [eK'_apply_zero, hy]
    | p' + 1, hpq =>
      rw [htop (p' + 1) q hpq (Nat.succ_pos _), eK'_apply_pos]
  | succ P ih =>
    intro c hc htop
    by_cases hPn : P + 1 ≤ n + 1
    · have hdH : ∀ Q (hQ : P + 1 + Q = n + 1),
          ((LerayDblCpx p πZ K K')).dH (P + 1) Q (c ⟨(P + 1, Q), hQ⟩) = 0 :=
        fun Q hQ => by
          have h1 : DoubleComplex.dTot ((LerayDblCpx p πZ K K')) (n + 1) c ⟨(P + 2, Q), by omega⟩ = 0 := congrFun hc _
          match Q, hQ, h1 with
          | 0, hQ, h1 => rwa [DoubleComplex.dTot_apply_succ_zero] at h1
          | m + 1, hQ, h1 =>
            rwa [DoubleComplex.dTot_apply_succ_succ,
              htop (P + 2) m (by omega) (by omega), map_zero, smul_zero, add_zero] at h1
      obtain ⟨bτ, hbτ⟩ := (rows_exact p πZ K K').1 P (n - P)
        (LinearMap.mem_ker.mpr (hdH (n - P) (by omega)))
      set b' : DoubleComplex.Tot ((LerayDblCpx p πZ K K')) n :=
        Pi.single ⟨(P, n - P), by omega⟩ bτ
      have hb'ne : ∀ pp q h, (pp, q) ≠ (P, n - P) → b' ⟨(pp, q), h⟩ = 0 := fun pp q h hne =>
        Pi.single_eq_of_ne (fun heq => hne (by simp only [Subtype.mk.injEq] at heq; exact heq)) _
      have hdHb' : ∀ Q (hQ : P + 1 + Q = n + 1),
          DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n b' ⟨(P + 1, Q), hQ⟩ = c ⟨(P + 1, Q), hQ⟩ := fun Q hQ => by
        obtain rfl : Q = n - P := by omega
        rw [show b' = _ from rfl,
          dTot_single_apply_succ hQ _ _ (Nat.succ_ne_self P), Pi.single_eq_same]
        exact hbτ
      set c' := c - DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n b'
      have hc' : DoubleComplex.dTot ((LerayDblCpx p πZ K K')) (n + 1) c' = 0 := by
        simp only [c', map_sub, hc, zero_sub, neg_eq_zero]
        exact LinearMap.congr_fun (DoubleComplex.dTot_comp_dTot ((LerayDblCpx p πZ K K')) n) b'
      have htop' : ∀ pp q h, P < pp → c' ⟨(pp, q), h⟩ = 0 := by
        intro pp q hpq hp
        simp only [c', Pi.sub_apply, sub_eq_zero]
        rcases (Nat.lt_iff_add_one_le.mp hp).eq_or_lt with heq | hlt
        · exact heq ▸ (hdHb' q (heq ▸ hpq)).symm
        · rw [htop pp q hpq (by omega)]
          match pp, q, hpq with
          | p' + 1, 0, _ =>
            rw [DoubleComplex.dTot_apply_succ_zero,
              hb'ne p' 0 (by omega) (by intro heq; injection heq; omega), map_zero]
          | p' + 1, q' + 1, _ =>
            rw [DoubleComplex.dTot_apply_succ_succ,
              hb'ne p' (q'+1) (by omega) (by intro heq; injection heq; omega),
              hb'ne (p'+1) q' (by omega) (by intro heq; injection heq; omega),
              map_zero, map_zero, smul_zero, add_zero]
      obtain ⟨y, b₀, hdy, hceq'⟩ := ih c' hc' htop'
      exact ⟨y, b₀ + b', hdy, by rw [map_add, ← add_assoc, ← hceq']; simp only [c', sub_add_cancel]⟩
    · exact ih c hc fun pp q hpq hp => htop pp q hpq (lt_of_le_of_lt (by omega) hp)

theorem stair_inj (n : ℕ) (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' (n + 1))
    (bb : DoubleComplex.Tot ((LerayDblCpx p πZ K K')) n)
    (hb : eK' p πZ K K' (n + 1) y = DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n bb) :
    ∃ y', y = (OModulePresheaf.unit (p ≫ πZ)).d K' n y' := by
  suffices H : ∀ P, ∀ bb : DoubleComplex.Tot ((LerayDblCpx p πZ K K')) n,
      eK' p πZ K K' (n + 1) y = DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n bb →
      (∀ pp q h, P < pp → bb ⟨(pp, q), h⟩ = 0) →
      ∃ y', y = (OModulePresheaf.unit (p ≫ πZ)).d K' n y' from
    H n bb hb fun pp q hpq hp => absurd hpq (by omega)
  intro P
  induction P with
  | zero =>
    intro bb hb htop
    have hdH : ((LerayDblCpx p πZ K K')).dH 0 n (bb ⟨(0, n), by omega⟩) = 0 := by
      have h1 := congrFun hb ⟨(1, n), by omega⟩
      rcases n with _ | n'
      · rwa [eK'_apply_pos, DoubleComplex.dTot_apply_succ_zero, eq_comm] at h1
      · rwa [eK'_apply_pos, DoubleComplex.dTot_apply_succ_succ,
          htop 1 n' (by omega) one_pos, map_zero, smul_zero, add_zero, eq_comm] at h1
    obtain ⟨w, hw⟩ := ((rows_exact p πZ K K').2.1 n).le (LinearMap.mem_ker.mpr hdH)
    refine ⟨w, (rows_exact p πZ K K').2.2 (n + 1) ?_⟩
    have h0 := congrFun hb ⟨(0, n + 1), by omega⟩
    rw [eK'_apply_zero, DoubleComplex.dTot_apply_zero_succ] at h0
    have hcomm : ((LerayDblCpx p πZ K K')).dV 0 n (biAug p πZ K K' n w)
        = biAug p πZ K K' (n + 1) ((OModulePresheaf.unit (p ≫ πZ)).d K' n w) :=
      LinearMap.congr_fun (dV_comp_biAug p πZ K K' n) w
    rw [← hcomm, hw]
    exact h0
  | succ P ih =>
    intro bb hb htop
    by_cases hPn : P + 1 ≤ n
    · rcases n with _ | n'
      · omega
      have hdH : ∀ Q (hQ : P + 1 + Q = n' + 1),
          ((LerayDblCpx p πZ K K')).dH (P + 1) Q (bb ⟨(P + 1, Q), hQ⟩) = 0 := fun Q hQ => by
        have h1 : DoubleComplex.dTot ((LerayDblCpx p πZ K K')) (n' + 1) bb ⟨(P + 2, Q), by omega⟩ = 0 := by
          rw [← congrFun hb _, eK'_apply_pos]
        match Q, hQ, h1 with
        | 0, hQ, h1 => rwa [DoubleComplex.dTot_apply_succ_zero] at h1
        | m + 1, hQ, h1 =>
          rwa [DoubleComplex.dTot_apply_succ_succ,
            htop (P + 2) m (by omega) (by omega), map_zero, smul_zero, add_zero] at h1
      obtain ⟨bτ, hbτ⟩ := (rows_exact p πZ K K').1 P (n' - P)
        (LinearMap.mem_ker.mpr (hdH (n' - P) (by omega)))
      set b'' : DoubleComplex.Tot ((LerayDblCpx p πZ K K')) n' :=
        Pi.single ⟨(P, n' - P), by omega⟩ bτ
      have hb''ne : ∀ pp q h, (pp, q) ≠ (P, n' - P) → b'' ⟨(pp, q), h⟩ = 0 := fun pp q h hne =>
        Pi.single_eq_of_ne (fun heq => hne (by simp only [Subtype.mk.injEq] at heq; exact heq)) _
      have hdHb'' : ∀ Q (hQ : P + 1 + Q = n' + 1),
          DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n' b'' ⟨(P + 1, Q), hQ⟩ = bb ⟨(P + 1, Q), hQ⟩ := fun Q hQ => by
        obtain rfl : Q = n' - P := by omega
        rw [show b'' = _ from rfl,
          dTot_single_apply_succ hQ _ _ (Nat.succ_ne_self P), Pi.single_eq_same]
        exact hbτ
      refine ih (bb - DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n' b'') ?_ ?_
      · rw [map_sub, ← LinearMap.comp_apply, DoubleComplex.dTot_comp_dTot,
          LinearMap.zero_apply, sub_zero, hb]
      · intro pp q hpq hp
        simp only [Pi.sub_apply, sub_eq_zero]
        rcases (Nat.lt_iff_add_one_le.mp hp).eq_or_lt with heq | hlt
        · exact heq ▸ (hdHb'' q (heq ▸ hpq)).symm
        · rw [htop pp q hpq (by omega)]
          match pp, q, hpq with
          | p' + 1, 0, _ =>
            rw [DoubleComplex.dTot_apply_succ_zero,
              hb''ne p' 0 (by omega) (by intro heq; injection heq; omega), map_zero]
          | p' + 1, q' + 1, _ =>
            rw [DoubleComplex.dTot_apply_succ_succ,
              hb''ne p' (q'+1) (by omega) (by intro heq; injection heq; omega),
              hb''ne (p'+1) q' (by omega) (by intro heq; injection heq; omega),
              map_zero, map_zero, smul_zero, add_zero]
    · exact ih bb hb fun pp q hpq hp => htop pp q hpq (lt_of_le_of_lt (by omega) hp)

def HeK' (n : ℕ) :
    (OModulePresheaf.unit (p ≫ πZ)).HSucc K' n →ₗ[R] DoubleComplex.HTot ((LerayDblCpx p πZ K K')) (n + 1) :=
  Submodule.mapQ _ _
    ((eK' p πZ K K' (n + 1)).restrict fun y hy => LinearMap.mem_ker.mpr <| by
      have hy' : (OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y = 0 := LinearMap.mem_ker.mp hy
      have hch := LinearMap.congr_fun (eK'_chain p πZ K K' (n + 1)) y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hy', map_zero] at hch
      exact hch)
    (by
      rintro x ⟨y', hy'⟩
      refine ⟨eK' p πZ K K' n y', ?_⟩
      have hch := LinearMap.congr_fun (eK'_chain p πZ K K' n) y'
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hch
      exact hch.trans (congrArg _ hy'))

def HTotSuccEquiv (n : ℕ) :
    DoubleComplex.HTot ((LerayDblCpx p πZ K K')) (n + 1) ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).HSucc K' n :=
  (LinearEquiv.ofBijective (HeK' p πZ K K' n)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro x hmap
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp only [HeK', Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hmap
      obtain ⟨bb, hbb⟩ := hmap
      obtain ⟨y', hy'⟩ := stair_inj p πZ K K' n y bb hbb.symm
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y', hy'.symm⟩,
     fun x => by
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, bb, hdy, hceq⟩ := stair_surj p πZ K K' n c (LinearMap.mem_ker.mp hc)
      refine ⟨Submodule.Quotient.mk ⟨y, LinearMap.mem_ker.mpr hdy⟩, ?_⟩
      simp only [HeK', Submodule.mapQ_apply, Submodule.Quotient.eq]
      exact ⟨-bb, by
        change DoubleComplex.dTot ((LerayDblCpx p πZ K K')) n (-bb) = eK' p πZ K K' (n + 1) y - c
        rw [map_neg, hceq, sub_add_eq_sub_sub, sub_self, zero_sub]⟩⟩).symm

def HTotZeroEquiv :
    DoubleComplex.HTot ((LerayDblCpx p πZ K K')) 0 ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).H0 K' :=
  (Submodule.quotEquivOfEqBot _ rfl).trans
    (LinearEquiv.ofBijective
      (((eK' p πZ K K' 0).comp
        (LinearMap.ker ((OModulePresheaf.unit (p ≫ πZ)).d K' 0)).subtype).codRestrict
        (LinearMap.ker (DoubleComplex.dTot ((LerayDblCpx p πZ K K')) 0))
        fun y => LinearMap.mem_ker.mpr <| by
          have hch := LinearMap.congr_fun (eK'_chain p πZ K K' 0) y.1
          rw [LinearMap.comp_apply, LinearMap.comp_apply] at hch
          exact hch.trans ((congrArg _ (LinearMap.mem_ker.mp y.2)).trans (map_zero _)))
      ⟨fun y₁ y₂ hy => Subtype.ext ((rows_exact p πZ K K').2.2 0
          ((eK'_apply_zero p πZ K K' (Nat.zero_add 0) y₁.1).symm.trans
            ((congrFun (Subtype.ext_iff.mp hy) ⟨(0,0), Nat.zero_add 0⟩).trans
              (eK'_apply_zero p πZ K K' (Nat.zero_add 0) y₂.1)))),
       fun ⟨c, hc⟩ => by
          have hdH : ((LerayDblCpx p πZ K K')).dH 0 0 (c ⟨(0,0), Nat.zero_add 0⟩) = 0 := by
            have h1 := congrFun (LinearMap.mem_ker.mp hc) ⟨(1, 0), rfl⟩
            rwa [Pi.zero_apply, DoubleComplex.dTot_apply_succ_zero] at h1
          obtain ⟨y, hy⟩ := ((rows_exact p πZ K K').2.1 0).le (LinearMap.mem_ker.mpr hdH)
          have hdy : (OModulePresheaf.unit (p ≫ πZ)).d K' 0 y = 0 := by
            have hcomm : ((LerayDblCpx p πZ K K')).dV 0 0 (biAug p πZ K K' 0 y)
                = biAug p πZ K K' 1 ((OModulePresheaf.unit (p ≫ πZ)).d K' 0 y) :=
              LinearMap.congr_fun (dV_comp_biAug p πZ K K' 0) y
            refine (rows_exact p πZ K K').2.2 1 ?_
            rw [map_zero, ← hcomm, hy]
            have h0 := congrFun (LinearMap.mem_ker.mp hc) ⟨(0, 1), rfl⟩
            rwa [Pi.zero_apply, DoubleComplex.dTot_apply_zero_succ] at h0
          refine ⟨⟨y, LinearMap.mem_ker.mpr hdy⟩, Subtype.ext (funext fun ⟨⟨pp,q⟩,hpq⟩ => ?_)⟩
          obtain ⟨rfl, rfl⟩ : pp = 0 ∧ q = 0 := by omega
          exact (eK'_apply_zero p πZ K K' (Nat.zero_add 0) y).trans hy⟩).symm

end Main

end AlgebraicGeometry.OModulePresheaf.Leray.Stair

end

end

end AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_nonempty_HTot_equiv
end ProofImplementation

universe u
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_nonempty_HTot_equiv CategoryTheory AlgebraicGeometry TopologicalSpace Opposite in
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry.OModulePresheaf.Leray
  OModulePresheaf_Leray_nonempty_HTot_equiv.AlgebraicGeometry.OModulePresheaf.Leray in
theorem AlgebraicGeometry.OModulePresheaf.Leray.nonempty_HTot_equiv
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    [IsSeparated πZ] [IsSeparated (p ≫ πZ)] (K : Z.OrderedAffineCover) (K' :
      V'.OrderedAffineCover) :
    Nonempty (DoubleComplex.HTot (OModulePresheaf.Leray.LerayDblCpx p πZ K K') 0
        ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).H0 K') ∧
      ∀ n : ℕ, Nonempty (DoubleComplex.HTot (OModulePresheaf.Leray.LerayDblCpx p πZ K K') (n + 1)
        ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).HSucc K' n) :=
  ⟨⟨Stair.HTotZeroEquiv p πZ K K'⟩, fun n => ⟨Stair.HTotSuccEquiv p πZ K K' n⟩⟩

end Src_DotTwoNeronPort260

section Src_DotTwoNeronPort269

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf.Hom
namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES

noncomputable section

universe u

open CategoryTheory
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace OModulePresheaf

section General

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

namespace Hom
end Hom
namespace Hom
end Hom
end General
end OModulePresheaf
end AlgebraicGeometry
end
end OModulePresheaf_Leray_exists_chowSES
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
end ProofImplementation
noncomputable section
open AlgebraicCurves
open AlgebraicCurves.Cohomology
open AlgebraicCurves.Cohomology.Sheaves
open AlgebraicCurves.Cohomology.Sheaves.Proofs
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES
universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES.AlgebraicGeometry
open AlgebraicGeometry
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES.AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES.AlgebraicGeometry.OModulePresheaf.Hom
open scoped AlgebraicGeometry.OModulePresheaf.Hom in
private def AlgebraicGeometry.OModulePresheaf.Hom.symmOfBijective {F G : OModulePresheaf π}
    (φ : Hom F G)
    (hφ : ∀ U : V.Opens, Function.Bijective (φ.app U)) : Hom G F where
  app U := ((LinearEquiv.ofBijective (φ.app U) (hφ U)).symm : G.obj U →ₗ[R] F.obj U)
  app_smul U a y := by
    apply (hφ U).1
    change φ.app U ((LinearEquiv.ofBijective (φ.app U) (hφ U)).symm (a • y))
      = φ.app U (a • (LinearEquiv.ofBijective (φ.app U) (hφ U)).symm y)
    rw [φ.app_smul]
    erw [(LinearEquiv.ofBijective (φ.app U) (hφ U)).apply_symm_apply,
      (LinearEquiv.ofBijective (φ.app U) (hφ U)).apply_symm_apply]
  naturality {U U'} h := by
    refine LinearMap.ext fun y => (hφ U).1 ?_
    change φ.app U ((LinearEquiv.ofBijective (φ.app U) (hφ U)).symm (G.res h y))
      = φ.app U (F.res h ((LinearEquiv.ofBijective (φ.app U') (hφ U')).symm y))
    rw [φ.naturality_apply]
    erw [(LinearEquiv.ofBijective (φ.app U) (hφ U)).apply_symm_apply,
      (LinearEquiv.ofBijective (φ.app U') (hφ U')).apply_symm_apply]
end

section ProofImplementation
open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
namespace AlgebraicCurves
namespace Cohomology
namespace Sheaves
namespace Proofs
namespace OModulePresheaf_Leray_exists_chowSES
noncomputable section
universe u

open CategoryTheory
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace OModulePresheaf

section General
variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

namespace Hom
end Hom
end General
end OModulePresheaf
end AlgebraicGeometry
end
end OModulePresheaf_Leray_exists_chowSES
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
end ProofImplementation
noncomputable section
open AlgebraicCurves
open AlgebraicCurves.Cohomology
open AlgebraicCurves.Cohomology.Sheaves
open AlgebraicCurves.Cohomology.Sheaves.Proofs
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES
universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES.AlgebraicGeometry
open AlgebraicGeometry
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES.AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

open AlgebraicGeometry.OModulePresheaf
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES.AlgebraicGeometry.OModulePresheaf.Hom
open scoped AlgebraicGeometry.OModulePresheaf.Hom in
private theorem AlgebraicGeometry.OModulePresheaf.Hom.symmOfBijective_bijective {F G :
    OModulePresheaf π} (φ : Hom F G)
    (hφ : ∀ U : V.Opens, Function.Bijective (φ.app U)) (U : V.Opens) :
    Function.Bijective ((φ.symmOfBijective hφ).app U) :=
  (LinearEquiv.ofBijective (φ.app U) (hφ U)).symm.bijective
end

section ProofImplementation
open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf.Leray
namespace AlgebraicCurves
namespace Cohomology
namespace Sheaves
namespace Proofs
namespace OModulePresheaf_Leray_exists_chowSES
noncomputable section
universe u

open CategoryTheory
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace OModulePresheaf

section General
variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

end General

namespace Leray

section UnitToPullOpen

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))

def unitToPullOpen : Hom (unit πZ) (pullOpen p πZ (⊤ : V'.Opens)) where
  app U :=
    { toFun := fun s => (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom s
      map_add' := fun s₁ s₂ => map_add _ s₁ s₂
      map_smul' := fun r s => by
        have hcore : ∀ s' : Γ(Z, U),
            (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom
                ((Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
                  ((πZ.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) * s')
              = (V'.presheaf.map (homOfLE le_top).op).hom
                  (((p ≫ πZ).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))
                * (p.appLE U _ inf_le_right).hom s' := fun s' => by
          erw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]; rfl
        exact hcore s }
  app_smul U a s := by
    have hcore : ∀ s' : Γ(Z, U),
        (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom (a * s')
          = (p.appLE U _ inf_le_right).hom a * (p.appLE U _ inf_le_right).hom s' :=
      fun s' => map_mul _ a s'
    exact hcore s
  naturality {U U'} h := by
    refine LinearMap.ext fun s => ?_
    change (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom
        ((Z.presheaf.map (homOfLE h).op).hom s)
      = (V'.presheaf.map
          (homOfLE (inf_le_inf_left _ ((Opens.map p.base).monotone h))).op).hom
          ((p.appLE U' ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U') inf_le_right).hom s)
    have hleft := Scheme.Hom.map_appLE p
      (U := U) (U' := U') (V := (⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U)
      inf_le_right (homOfLE h).op
    have hright := Scheme.Hom.appLE_map p
      (U := U') (V := (⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U')
      (V' := (⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right
      (homOfLE (inf_le_inf_left _ ((Opens.map p.base).monotone h))).op
    exact (congrArg
      (fun f : Γ(Z, U') ⟶ Γ(V', (⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) =>
        f.hom (show Γ(Z, U') from s)) hleft).trans
      (congrArg
        (fun f : Γ(Z, U') ⟶ Γ(V', (⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) =>
          f.hom (show Γ(Z, U') from s)) hright).symm

theorem unitToPullOpen_app (U : Z.Opens) (s : Γ(Z, U)) :
    (unitToPullOpen p πZ).app U s
      = (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom s := rfl

end UnitToPullOpen

section Chow

private noncomputable local instance s5GradedAlgebra1 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

variable {R : Type u} [CommRing R] {Z : Scheme.{u}}
variable (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsIntegral Z]
variable (D : ChowDatumProj πZ)

omit [AlgebraicGeometry.IsIntegral Z] in
theorem chow_restrict_isIso {W : Z.Opens} (hWU : W ≤ D.U) :
    IsIso (D.p ∣_ W) := by
  have heq : (isPullback_morphismRestrict D.p W).flip.isoPullback.hom ≫
      (Limits.pullback.congrHom rfl (Z.homOfLE_ι hWU).symm).hom ≫
      (Limits.pullbackLeftPullbackSndIso D.p D.U.ι (Z.homOfLE hWU)).inv ≫
      Limits.pullback.snd _ _ = D.p ∣_ W := by
    simp only [Limits.pullbackLeftPullbackSndIso_inv_snd_snd, Limits.pullback.congrHom_hom]
    erw [Limits.pullback.lift_snd]
    rw [Category.comp_id, (isPullback_morphismRestrict D.p W).flip.isoPullback_hom_snd]
  exact heq ▸ inferInstance

omit [IsIntegral Z] in
theorem chow_appLE_bijective_of_le_U {W : Z.Opens} (hWU : W ≤ D.U) :
    Function.Bijective
      (D.p.appLE W ((⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj W) inf_le_right).hom := by
  have := chow_restrict_isIso πZ D hWU
  have happiso : IsIso ((D.p ∣_ W).app ⊤) := inferInstance
  have : IsIso (D.p.appLE W ((⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj W) inf_le_right) := by
    refine (D.p.appLE_congr (image_morphismRestrict_preimage D.p W ⊤).le
        (Scheme.Opens.ι_image_top W)
        (show (D.p ⁻¹ᵁ W).ι ''ᵁ ((D.p ∣_ W) ⁻¹ᵁ ⊤)
            = (⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj W from by
          rw [Opens.map_top, Scheme.Opens.ι_image_top]; exact (top_inf_eq _).symm)
        (fun g => IsIso g)).mp ?_
    exact morphismRestrict_app' D.p W ⊤ ▸ happiso
  exact ConcreteCategory.bijective_of_isIso _

theorem unitToPullOpen_injective_chow (U : Z.Opens) :
    Function.Injective ((unitToPullOpen D.p πZ).app U) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  have h0 : (D.p.appLE U ((⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj U) inf_le_right).hom s
      = 0 := hs
  have h0W : (D.p.appLE (U ⊓ D.U)
      ((⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj (U ⊓ D.U)) inf_le_right).hom
      ((Z.presheaf.map (homOfLE inf_le_left).op).hom s) = 0 := by
    erw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      ← Scheme.Hom.appLE_map _ inf_le_right (homOfLE (inf_le_inf_left _
        ((Opens.map D.p.base).monotone (inf_le_left : U ⊓ D.U ≤ U)))).op,
      CommRingCat.comp_apply, h0, map_zero]
  have hsW : (Z.presheaf.map (homOfLE (inf_le_left : U ⊓ D.U ≤ U)).op).hom s = 0 :=
    (chow_appLE_bijective_of_le_U πZ D (inf_le_right : U ⊓ D.U ≤ D.U)).1
      (h0W.trans (map_zero _).symm)
  rcases (U : Set Z).eq_empty_or_nonempty with hU | hU
  · obtain rfl : U = ⊥ := SetLike.ext' hU
    exact @Subsingleton.elim _ (inferInstance : Subsingleton Γ(Z, (⊥ : Z.Opens))) s 0
  · have : Nonempty (U ⊓ D.U : Z.Opens) :=
      (nonempty_preirreducible_inter U.isOpen D.U.isOpen hU D.hU_dense.nonempty).to_subtype
    exact map_injective_of_isIntegral Z (homOfLE inf_le_left) (hsW.trans (map_zero _).symm)

theorem exists_chowSES' [IsNoetherianRing R] [IsProper πZ] :
    ∃ (Q : OModulePresheaf πZ) (_S : OModulePresheaf.SES (OModulePresheaf.unit πZ)
          (relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) 0) Q),
      Q.IsCoherent ∧ Q.IsQuasicoherent ∧ Q.SupportedIn ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩
        := by
  set K' := ProjSpace.stdCoverPullback D.ιN
  obtain ⟨φ, hφ, -⟩ := exists_hom_relHPresheaf_zero D.p πZ K'
  let ψ : Hom (pullOpen D.p πZ (⊤ : D.V'.Opens)) (relHPresheaf D.p πZ K' 0) := φ.symmOfBijective hφ
  have hψ : ∀ U, Function.Bijective (ψ.app U) := φ.symmOfBijective_bijective hφ
  let χ : Hom (unit πZ) (relHPresheaf D.p πZ K' 0) := ψ.comp (unitToPullOpen D.p πZ)
  have hχinj : ∀ U, Function.Injective (χ.app U) := fun U =>
    (hψ U).1.comp (unitToPullOpen_injective_chow πZ D U)
  refine ⟨coker χ,
    { inc := χ
      proj := (imCokerSES χ).proj
      injective := hχinj
      surjective := (imCokerSES χ).surjective
      exact := fun U => (Submodule.ker_mkQ (LinearMap.range (χ.app U))).symm },
    isCoherent_coker χ (isCoherent_relHPresheaf_chow πZ D 0),
    isQuasicoherent_coker χ (isQuasicoherent_relHPresheaf_chow πZ D 0) (isQuasicoherent_unit πZ),
    fun W hW => ?_⟩
  have hWU : (W : Z.Opens) ≤ D.U := fun x hx =>
    not_not.mp fun hc => (Set.ext_iff.mp hW x).mp ⟨hx, hc⟩
  refine Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr ?_)
  exact (hψ W.1).2.comp (chow_appLE_bijective_of_le_U πZ D hWU).2

end Chow

end Leray

end AlgebraicGeometry.OModulePresheaf

end
end OModulePresheaf_Leray_exists_chowSES
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
end ProofImplementation
noncomputable section
open AlgebraicCurves
open AlgebraicCurves.Cohomology
open AlgebraicCurves.Cohomology.Sheaves
open AlgebraicCurves.Cohomology.Sheaves.Proofs
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_chowSES
universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open CategoryTheory AlgebraicGeometry
  OModulePresheaf_Leray_exists_chowSES.AlgebraicGeometry in
theorem AlgebraicGeometry.OModulePresheaf.Leray.exists_chowSES {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsProper πZ] [IsIntegral Z] (D : ChowDatumProj πZ) :
    ∃ (Q : OModulePresheaf πZ) (_S : OModulePresheaf.SES (OModulePresheaf.unit πZ)
          (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) 0) Q),
      Q.IsCoherent ∧ Q.IsQuasicoherent ∧ Q.SupportedIn ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩
        :=
  AlgebraicGeometry.OModulePresheaf.Leray.exists_chowSES' πZ D
end

end Src_DotTwoNeronPort269

section Src_DotTwoNeronPort297

section

namespace NeronModelInfra.MappingProperty.QuasiCompactTests

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra

namespace Gluing
open NeronModelInfra

variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]

noncomputable def fibreShift {Y Y' : Scheme.{u}} (r : Y ⟶ Y')
    {tY' : Y' ⟶ Spec (CommRingCat.of R)} {tY : Y ⟶ Spec (CommRingCat.of R)} (hr : r ≫ tY' = tY) :
    pullback tY (specGenericFibreInclusion R K) ⟶ pullback tY' (specGenericFibreInclusion R K) :=
  pullback.lift (pullback.fst tY (specGenericFibreInclusion R K) ≫ r)
    (pullback.snd tY (specGenericFibreInclusion R K)) (by rw [Category.assoc, hr,
      pullback.condition])

@[simp]
theorem fibreShift_fst {Y Y' : Scheme.{u}} (r : Y ⟶ Y')
    {tY' : Y' ⟶ Spec (CommRingCat.of R)} {tY : Y ⟶ Spec (CommRingCat.of R)} (hr : r ≫ tY' = tY) :
    fibreShift R K r hr ≫ pullback.fst tY' (specGenericFibreInclusion R K) =
      pullback.fst tY (specGenericFibreInclusion R K) ≫ r :=
  pullback.lift_fst _ _ _

@[simp]
theorem fibreShift_fst_assoc {Y Y' : Scheme.{u}} (r : Y ⟶ Y')
    {tY' : Y' ⟶ Spec (CommRingCat.of R)} {tY : Y ⟶ Spec (CommRingCat.of R)} (hr : r ≫ tY' = tY) {Z : _} (h : _ ⟶ Z) :
    fibreShift R K r hr ≫ pullback.fst tY' (specGenericFibreInclusion R K) ≫ h =
      pullback.fst tY (specGenericFibreInclusion R K) ≫ r ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply fibreShift_fst
  all_goals assumption


@[simp]
theorem fibreShift_snd {Y Y' : Scheme.{u}} (r : Y ⟶ Y')
    {tY' : Y' ⟶ Spec (CommRingCat.of R)} {tY : Y ⟶ Spec (CommRingCat.of R)} (hr : r ≫ tY' = tY) :
    fibreShift R K r hr ≫ pullback.snd tY' (specGenericFibreInclusion R K) =
      pullback.snd tY (specGenericFibreInclusion R K) :=
  pullback.lift_snd _ _ _

@[simp]
theorem fibreShift_snd_assoc {Y Y' : Scheme.{u}} (r : Y ⟶ Y')
    {tY' : Y' ⟶ Spec (CommRingCat.of R)} {tY : Y ⟶ Spec (CommRingCat.of R)} (hr : r ≫ tY' = tY) {Z : _} (h : _ ⟶ Z) :
    fibreShift R K r hr ≫ pullback.snd tY' (specGenericFibreInclusion R K) ≫ h =
      pullback.snd tY (specGenericFibreInclusion R K) ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply fibreShift_snd
  all_goals assumption


theorem fibreShift_comp {Y Y' Y'' : Scheme.{u}} (r : Y ⟶ Y') (r' : Y' ⟶ Y'')
    {tY'' : Y'' ⟶ Spec (CommRingCat.of R)} {tY' : Y' ⟶ Spec (CommRingCat.of R)}
    {tY : Y ⟶ Spec (CommRingCat.of R)} (hr : r ≫ tY' = tY) (hr' : r' ≫ tY'' = tY') :
    fibreShift R K r hr ≫ fibreShift R K r' hr' =
      fibreShift R K (r ≫ r') (by rw [Category.assoc, hr', hr]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, fibreShift_fst, fibreShift_fst_assoc]
  · simp only [Category.assoc, fibreShift_snd]

theorem fibreShift_congr {Y Y' : Scheme.{u}} {r r' : Y ⟶ Y'}
    {tY' : Y' ⟶ Spec (CommRingCat.of R)} {tY : Y ⟶ Spec (CommRingCat.of R)}
    (hrr : r = r') (hr : r ≫ tY' = tY) :
    fibreShift R K r hr = fibreShift R K r' (hrr ▸ hr) := by
  subst hrr; rfl

def chartRestrict {X T T' : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of R))
    {t : T ⟶ Spec (CommRingCat.of R)} {s : T' ⟶ Spec (CommRingCat.of R)}
    (w : T' ⟶ T) (hs : w ≫ t = s) (φ : SchemeHomOver t fX) : SchemeHomOver s fX :=
  ⟨w ≫ φ.1, by rw [Category.assoc, φ.2, hs]⟩

@[local simp]
theorem chartRestrict_coe {X T T' : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of R))
    {t : T ⟶ Spec (CommRingCat.of R)} {s : T' ⟶ Spec (CommRingCat.of R)} (w : T' ⟶ T) (hs : w ≫
      t = s)
    (φ : SchemeHomOver t fX) : (chartRestrict R fX w hs φ).1 = w ≫ φ.1 :=
  rfl

theorem genericFibreRestrict_chartRestrict {X T T' : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of R))
    {t : T ⟶ Spec (CommRingCat.of R)} {s : T' ⟶ Spec (CommRingCat.of R)} (w : T' ⟶ T) (hs : w ≫
      t = s)
    (φ : SchemeHomOver t fX) :
    (genericFibreRestrict R K fX s (chartRestrict R fX w hs φ)).1 =
      fibreShift R K w hs ≫ (genericFibreRestrict R K fX t φ).1 := by
  apply pullback.hom_ext
  · simp only [genericFibreRestrict_coe_comp_fst, chartRestrict_coe, Category.assoc,
    fibreShift_fst_assoc]
  · simp only [genericFibreRestrict_coe_comp_snd, Category.assoc, fibreShift_snd]

theorem chartSolution_restrict_eq {X T Y Z : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of R))
    {t : T ⟶ Spec (CommRingCat.of R)} (w : Y ⟶ T)
    (ψ : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd fX (specGenericFibreInclusion R K)))
    (φw : SchemeHomOver (w ≫ t) fX)
    (hφw : (genericFibreRestrict R K fX (w ≫ t) φw).1 = fibreShift R K w rfl ≫ ψ.1)
    (r : Z ⟶ Y) (n : Z ⟶ T) (hn : r ≫ w = n) :
    (genericFibreRestrict R K fX (n ≫ t) (chartRestrict R fX r (by rw [← Category.assoc, hn])
      φw)).1 =
      fibreShift R K n rfl ≫ ψ.1 := by
  rw [genericFibreRestrict_chartRestrict, hφw, ← Category.assoc, fibreShift_comp,
    fibreShift_congr R K hn]

theorem exists_pulledChart_compare {T Y : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : Y ⟶
  T) :
    ∃ h : pullback (pullback.fst t (specGenericFibreInclusion R K)) w ⟶
        pullback (w ≫ t) (specGenericFibreInclusion R K),
      h ≫ pullback.fst (w ≫ t) (specGenericFibreInclusion R K) =
        pullback.snd (pullback.fst t (specGenericFibreInclusion R K)) w ∧
      h ≫ pullback.snd (w ≫ t) (specGenericFibreInclusion R K) =
        pullback.fst (pullback.fst t (specGenericFibreInclusion R K)) w ≫
          pullback.snd t (specGenericFibreInclusion R K) := by
  have hcond : pullback.snd (pullback.fst t (specGenericFibreInclusion R K)) w ≫ (w ≫ t) =
      (pullback.fst (pullback.fst t (specGenericFibreInclusion R K)) w ≫
        pullback.snd t (specGenericFibreInclusion R K)) ≫ specGenericFibreInclusion R K := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition, Category.assoc]
  exact ⟨pullback.lift _ _ hcond, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

theorem pulledChart_fst_glue_eq {X T Y : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of R))
    (t : T ⟶ Spec (CommRingCat.of R)) (w : Y ⟶ T)
    (ψ : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd fX (specGenericFibreInclusion R K)))
    (φw : SchemeHomOver (w ≫ t) fX)
    (hφw : (genericFibreRestrict R K fX (w ≫ t) φw).1 = fibreShift R K w rfl ≫ ψ.1)
    (glue : T ⟶ X) (hglue : w ≫ glue = φw.1) :
    pullback.fst (pullback.fst t (specGenericFibreInclusion R K)) w ≫
        (pullback.fst t (specGenericFibreInclusion R K) ≫ glue) =
      pullback.fst (pullback.fst t (specGenericFibreInclusion R K)) w ≫
        (ψ.1 ≫ pullback.fst fX (specGenericFibreInclusion R K)) := by
  obtain ⟨h, hh1, hh2⟩ := exists_pulledChart_compare R K t w
  have hshift : h ≫ fibreShift R K w rfl = pullback.fst (pullback.fst t
    (specGenericFibreInclusion R K)) w := by
    apply pullback.hom_ext
    · rw [Category.assoc, fibreShift_fst, ← Category.assoc, hh1, ← pullback.condition]
    · rw [Category.assoc, fibreShift_snd, hh2]
  calc pullback.fst (pullback.fst t (specGenericFibreInclusion R K)) w ≫
        (pullback.fst t (specGenericFibreInclusion R K) ≫ glue)
      = (pullback.snd (pullback.fst t (specGenericFibreInclusion R K)) w ≫ w) ≫ glue := by
        rw [← Category.assoc, pullback.condition]
    _ = pullback.snd (pullback.fst t (specGenericFibreInclusion R K)) w ≫ φw.1 := by
        rw [Category.assoc, hglue]
    _ = h ≫ ((genericFibreRestrict R K fX (w ≫ t) φw).1 ≫
          pullback.fst fX (specGenericFibreInclusion R K)) := by
        rw [genericFibreRestrict_coe_comp_fst, ← Category.assoc, hh1]
    _ = (h ≫ fibreShift R K w rfl) ≫ (ψ.1 ≫ pullback.fst fX (specGenericFibreInclusion R K)) := by
        rw [hφw]; simp only [Category.assoc]
    _ = _ := by rw [hshift]

end Gluing

end QuasiCompactTests
end MappingProperty
end NeronModelInfra
end
section
open NeronModelInfra
open NeronModelInfra.MappingProperty
open NeronModelInfra.MappingProperty.QuasiCompactTests
universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra

open Gluing in
theorem NeronModelInfra.neronUniqueExtension_of_forall_quasiCompact
    (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (h : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of R)), Smooth t → QuasiCompact t →
      Function.Bijective (genericFibreRestrict R K f t)) :
    NeronUniqueExtension R K f := by
  have hinj (Y : Scheme.{u}) (s : Y ⟶ Spec (CommRingCat.of R)) (hs : Smooth s) :
      Function.Injective (genericFibreRestrict R K f s) := by
    have : Smooth s := hs
    intro a b hab
    apply Subtype.ext
    apply Scheme.Cover.hom_ext Y.affineCover
    intro i
    have hsm : Smooth (Y.affineCover.f i ≫ s) := inferInstance
    have hqc : QuasiCompact (Y.affineCover.f i ≫ s) := inferInstance
    have hlocal :
        genericFibreRestrict R K f (Y.affineCover.f i ≫ s)
            (chartRestrict R f (Y.affineCover.f i) rfl a) =
          genericFibreRestrict R K f (Y.affineCover.f i ≫ s)
            (chartRestrict R f (Y.affineCover.f i) rfl b) := by
      apply Subtype.ext
      rw [genericFibreRestrict_chartRestrict, genericFibreRestrict_chartRestrict, hab]
    exact congrArg Subtype.val ((h _ (Y.affineCover.f i ≫ s) hsm hqc).injective hlocal)
  intro T t ht
  have : Smooth t := ht
  have hsm : ∀ i : T.affineCover.I₀, Smooth (T.affineCover.f i ≫ t) := fun i => inferInstance
  have hqc : ∀ i : T.affineCover.I₀, QuasiCompact (T.affineCover.f i ≫ t) := fun i => by
    infer_instance
  constructor
  · exact hinj T t ht
  · intro ψ
    choose φ hφ using fun i : T.affineCover.I₀ =>
      (h _ (T.affineCover.f i ≫ t) (hsm i) (hqc i)).surjective
        ⟨fibreShift R K (T.affineCover.f i) rfl ≫ ψ.1, by rw [Category.assoc, ψ.2, fibreShift_snd]⟩
    have hcompat : ∀ i j : T.affineCover.I₀,
        pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ (φ i).1 =
          pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ (φ j).1 := by
      intro i j
      let n : pullback (T.affineCover.f i) (T.affineCover.f j) ⟶ T := pullback.fst _ _ ≫
        T.affineCover.f i
      have : Smooth (n ≫ t) := inferInstance
      have e₁ := chartSolution_restrict_eq R K f (T.affineCover.f i) ψ (φ i) (congrArg
        Subtype.val (hφ i))
        (pullback.fst _ _) n rfl
      have hn₂ : pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ T.affineCover.f j = n :=
        pullback.condition.symm
      have e₂ := chartSolution_restrict_eq R K f (T.affineCover.f j) ψ (φ j) (congrArg
        Subtype.val (hφ j))
        (pullback.snd _ _) n hn₂
      have key := hinj _ (n ≫ t) inferInstance (Subtype.ext (e₁.trans e₂.symm))
      simpa only [chartRestrict_coe] using congrArg Subtype.val key
    have hover : Scheme.Cover.glueMorphisms T.affineCover (fun i => (φ i).1) hcompat ≫ f = t := by
      apply Scheme.Cover.hom_ext T.affineCover
      intro i
      simp only [Scheme.Cover.ι_glueMorphisms_assoc]
      exact (φ i).2
    refine ⟨⟨Scheme.Cover.glueMorphisms T.affineCover (fun i => (φ i).1) hcompat, hover⟩, ?_⟩
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst]
      apply Scheme.Cover.hom_ext (Precoverage.ZeroHypercover.pullback₁
        (pullback.fst t (specGenericFibreInclusion R K)) T.affineCover)
      intro i
      exact pulledChart_fst_glue_eq R K f t (T.affineCover.f i) ψ (φ i) (congrArg Subtype.val
        (hφ i)) _
        (Scheme.Cover.ι_glueMorphisms _ _ hcompat i)
    · rw [genericFibreRestrict_coe_comp_snd, ψ.2]
end

section

namespace NeronModelInfra.MappingProperty.TwistExtensions

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace Twists

open GoodReductionJacobian.AbelianSchemePropertyBundle.NGlue

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

variable {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem genericFibreRestrict_one (LB : RelativeGroupLaw R g) {Z : Scheme.{u}}
    (z : Z ⟶ Spec (CommRingCat.of R)) :
    genericFibreRestrict R K g z (LB.one z) =
      (LB.genericFibre K).one (pullback.snd z (specGenericFibreInclusion R K)) := by
  rw [RelativeGroupLaw.baseChange_one,
    ← LB.one_natural z _ (pullback.fst z (specGenericFibreInclusion R K)) pullback.condition]
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [genericFibreRestrict_coe_comp_fst, RelativeGroupLaw.baseChangePointOfBase_coe,
    pullback.lift_fst,
      GoodReductionJacobian.schemeHomOverComp_coe]
  · rw [genericFibreRestrict_coe_comp_snd, RelativeGroupLaw.baseChangePointOfBase_coe,
    pullback.lift_snd]

variable [Smooth g] [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]

omit [LocallyOfFiniteType g] in
theorem exists_extension (LB : RelativeGroupLaw R g)
    (htw : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
      (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
        (pullback.snd g (specGenericFibreInclusion R K)))
      (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R
        → y = η) →
      ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
        (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).1 =
          pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z)
              (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
              (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                ⟨pullback.snd z g, pullback.condition.symm⟩)).1)
    {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
      (pullback.snd g (specGenericFibreInclusion R K))) :
    ∃ u : SchemeHomOver z g, genericFibreRestrict R K g z u = uK := by
  let ι := specGenericFibreInclusion R K
  let T' := pullback z g
  let t' : T' ⟶ Spec (CommRingCat.of R) := pullback.fst z g ≫ z
  have : Smooth t' := inferInstance
  have : QuasiCompact t' := inferInstance
  let p₁ : SchemeHomOver t' z := ⟨pullback.fst z g, rfl⟩
  let p₂ : SchemeHomOver t' g := ⟨pullback.snd z g, pullback.condition.symm⟩
  let twistK : SchemeHomOver (pullback.snd t' ι) (pullback.snd g ι) :=
    (LB.genericFibre K).mul (pullback.snd t' ι)
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K z t' p₁) uK)
      (genericFibreRestrict R K g t' p₂)
  obtain ⟨V, v, hVη, hVs, hvK⟩ :=
    NeronModelInfra.exists_opens_extension_of_forall_nhds_extension R K g t' twistK (htw Z z uK)
  obtain ⟨W, d, hd⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension R LB t' V
      hVη hVs v
  obtain ⟨Φ, hΦ⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension R
      LB t' V hVη
      hVs v W d hd
  have hgen : ∀ q : ↑(pullback t' ι), (pullback.fst t' ι).base q ∈ V := fun q =>
    hVη _ (by
      change (pullback.fst t' ι ≫ t').base q ≠ _
      rw [pullback.condition]
      exact specGenericFibreInclusion_base_ne_closedPoint R K ((pullback.snd t' ι) q))
  let ℓ : pullback t' ι ⟶ ↑V :=
    IsOpenImmersion.lift V.ι (pullback.fst t' ι) (by
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hgen q)
  have hℓ : ℓ ≫ V.ι = pullback.fst t' ι := IsOpenImmersion.lift_fac _ _ _
  let κ : pullback t' ι ⟶ pullback (V.ι ≫ t') ι :=
    pullback.lift ℓ (pullback.snd t' ι) (by rw [← Category.assoc, hℓ, pullback.condition])
  have hκ1 : κ ≫ pullback.fst (V.ι ≫ t') ι = ℓ := pullback.lift_fst _ _ _
  have hκ2 : κ ≫ pullback.snd (V.ι ≫ t') ι = pullback.snd t' ι := pullback.lift_snd _ _ _
  have hκ : κ ≫ pullback.map (V.ι ≫ t') ι t' ι V.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.map, pullback.lift_fst, ← Category.assoc, hκ1, hℓ,
      Category.id_comp]
    · rw [Category.assoc, pullback.map, pullback.lift_snd, ← Category.assoc, hκ2, Category.id_comp,
        Category.comp_id]
  have hΦK : genericFibreRestrict R K g t' Φ = twistK := by
    have h1 : κ ≫ (genericFibreRestrict R K g (V.ι ≫ t') v).1 = (genericFibreRestrict R K g t'
      Φ).1 := by
      apply pullback.hom_ext
      · rw [Category.assoc, genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst,
          ← Category.assoc, hκ1, ← hΦ, ← Category.assoc, hℓ]
      · rw [Category.assoc, genericFibreRestrict_coe_comp_snd,
        genericFibreRestrict_coe_comp_snd, hκ2]
    apply Subtype.ext
    rw [← h1, hvK, ← Category.assoc, hκ, Category.id_comp]
  let sec : Z ⟶ T' := pullback.lift (𝟙 Z) (LB.one z).1 (by rw [Category.id_comp, (LB.one z).2])
  have hsec1 : sec ≫ pullback.fst z g = 𝟙 Z := pullback.lift_fst _ _ _
  have hsec2 : sec ≫ pullback.snd z g = (LB.one z).1 := pullback.lift_snd _ _ _
  have hsec : sec ≫ t' = z := by
    change sec ≫ pullback.fst z g ≫ z = z
    rw [← Category.assoc, hsec1, Category.id_comp]
  let s : SchemeHomOver z t' := ⟨sec, hsec⟩
  refine ⟨NeronModelInfra.schemeHomOverComp s Φ, ?_⟩
  rw [genericFibreRestrict_schemeHomOverComp, hΦK]
  let sK := genericFibreRestrict R K t' z s
  have hs1 : NeronModelInfra.schemeHomOverComp s p₁ = schemeHomOverId z := Subtype.ext hsec1
  have hs2 : NeronModelInfra.schemeHomOverComp s p₂ = LB.one z := Subtype.ext hsec2
  have hnat : NeronModelInfra.schemeHomOverComp sK twistK =
      GoodReductionJacobian.schemeHomOverComp sK.1 sK.2 twistK := Subtype.ext rfl
  rw [hnat]
  change GoodReductionJacobian.schemeHomOverComp sK.1 sK.2
      ((LB.genericFibre K).mul (pullback.snd t' ι)
        (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K z t' p₁) uK)
        (genericFibreRestrict R K g t' p₂)) = uK
  rw [(LB.genericFibre K).mul_natural]
  have e1 : GoodReductionJacobian.schemeHomOverComp sK.1 sK.2
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K z t' p₁) uK) = uK := by
    have : NeronModelInfra.schemeHomOverComp sK (genericFibreRestrict R K z t' p₁) =
        schemeHomOverId (pullback.snd z ι) := by
      rw [← genericFibreRestrict_schemeHomOverComp, hs1, genericFibreRestrict_schemeHomOverId]
    apply Subtype.ext
    change sK.1 ≫ (genericFibreRestrict R K z t' p₁).1 ≫ uK.1 = uK.1
    have h2 := congrArg Subtype.val this
    rw [NeronModelInfra.schemeHomOverComp_coe, schemeHomOverId_coe] at h2
    rw [← Category.assoc, h2, Category.id_comp]
  have e2 : GoodReductionJacobian.schemeHomOverComp sK.1 sK.2 (genericFibreRestrict R K g t' p₂) =
      (LB.genericFibre K).one (pullback.snd z ι) := by
    have : NeronModelInfra.schemeHomOverComp sK (genericFibreRestrict R K g t' p₂) =
        genericFibreRestrict R K g z (LB.one z) := by
      rw [← genericFibreRestrict_schemeHomOverComp, hs2]
    rw [genericFibreRestrict_one K LB z] at this
    rw [← this]
    exact Subtype.ext rfl
  rw [e1, e2, (LB.genericFibre K).mul_one]

theorem main (LB : RelativeGroupLaw R g)
    (htw : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
      (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
        (pullback.snd g (specGenericFibreInclusion R K)))
      (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R
        → y = η) →
      ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
        (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).1 =
          pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z)
              (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
              (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                ⟨pullback.snd z g, pullback.condition.symm⟩)).1) :
    NeronModelPropertyBundle R K g where
  smooth := inferInstance
  separated := inferInstance
  locallyOfFiniteType := inferInstance
  quasiCompact := inferInstance
  neronMapping := by
    apply NeronModelInfra.neronUniqueExtension_of_forall_quasiCompact R K g
    intro T t ht hqc
    have : Smooth t := ht
    have : QuasiCompact t := hqc
    refine ⟨NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R K g t, fun
      uK => ?_⟩
    exact exists_extension K LB htw t uK

end Twists

end TwistExtensions
end MappingProperty
end NeronModelInfra
end
section
open NeronModelInfra
open NeronModelInfra.MappingProperty
open NeronModelInfra.MappingProperty.TwistExtensions
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.neronModelPropertyBundle_of_forall_nhds_twist_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    [Smooth g] [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g)
    (htw : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
      (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
        (pullback.snd g (specGenericFibreInclusion R K)))
      (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R
        → y = η) →
      ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
        (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).1 =
          pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z)
              (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
              (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                ⟨pullback.snd z g, pullback.condition.symm⟩)).1) :
    NeronModelPropertyBundle R K g :=
  Twists.main K LB htw
end

section

namespace NeronModelInfra.MappingProperty.AbelianModels

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

end AbelianModels
end MappingProperty
end NeronModelInfra
end
section
open NeronModelInfra
open NeronModelInfra.MappingProperty
open NeronModelInfra.MappingProperty.AbelianModels
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem NeronModelInfra.NeronModelPropertyBundle.of_abelianSchemePropertyBundle
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : GoodReductionJacobian.AbelianSchemePropertyBundle R f) :
    NeronModelInfra.NeronModelPropertyBundle R K f := by
  have : IsProper f := hA.proper
  have hsep : IsSeparated f := inferInstance
  refine ⟨hA.smooth, hsep, inferInstance, inferInstance, ?_⟩
  refine neronUniqueExtension_of_forall_quasiCompact R K f fun T t ht hqc => ?_
  have : Smooth t := ht
  have : QuasiCompact t := hqc
  have : Flat t := inferInstance
  exact ⟨genericFibreRestrict_injective_of_flat_of_isSeparated R K f t,
    hA.genericFibreRestrict_surjective_of_quasiCompact R K t⟩
end

section

namespace NeronModelInfra.MappingProperty.OpenAbelianModels

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace OpenModels

section GenericFibre

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
  {B U : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} {gU : U ⟶ Spec (CommRingCat.of R)}

theorem isOpenImmersion_genericFibreRestrict (u : SchemeHomOver gU g) [IsOpenImmersion u.1] :
    IsOpenImmersion (genericFibreRestrict R K g gU u).1 := by
  rw [genericFibreRestrict_coe_eq_pullbackMap g gU u (by rw [Category.comp_id, u.2])
    (by rw [Category.comp_id, Category.id_comp])]
  infer_instance

theorem isClosed_range_genericFibreRestrict (u : SchemeHomOver gU g) [IsProper gU]
    [IsSeparated g] :
    IsClosed (Set.range (genericFibreRestrict R K g gU u).1.base) := by
  have : IsProper ((genericFibreRestrict R K g gU u).1 ≫
      pullback.snd g (specGenericFibreInclusion R K)) := by
    rw [(genericFibreRestrict R K g gU u).2]; infer_instance
  have : IsProper (genericFibreRestrict R K g gU u).1 :=
    IsProper.of_comp _ (pullback.snd g (specGenericFibreInclusion R K))
  exact (genericFibreRestrict R K g gU u).1.isClosedMap.isClosed_range

theorem nonempty_genericFibre (L : RelativeGroupLaw R gU) :
    Nonempty ↥(pullback gU (specGenericFibreInclusion R K)) := by
  let e := L.one (specGenericFibreInclusion R K)
  let pt : Spec (CommRingCat.of K) ⟶ pullback gU (specGenericFibreInclusion R K) :=
    pullback.lift e.1 (𝟙 _) (by rw [e.2, Category.id_comp])
  exact ⟨pt.base (IsLocalRing.closedPoint K)⟩

end GenericFibre

section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {B U : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} {gU : U ⟶ Spec (CommRingCat.of R)}

theorem isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion
    (hN : NeronModelPropertyBundle R K g)
    [PreconnectedSpace ↥(pullback g (specGenericFibreInclusion R K))]
    (i : U ⟶ B) [IsOpenImmersion i] (hi : i ≫ g = gU)
    (hU : AbelianSchemePropertyBundle R gU) :
    IsIso i ∧ AbelianSchemePropertyBundle R g := by
  have hNU : NeronModelPropertyBundle R K gU :=
    NeronModelInfra.NeronModelPropertyBundle.of_abelianSchemePropertyBundle R K hU
  have : IsProper gU := hU.proper
  have : IsSeparated g := hN.separated
  obtain ⟨LU⟩ := hU.hasGroupLaw
  let u : SchemeHomOver gU g := ⟨i, hi⟩
  have : IsOpenImmersion u.1 := ‹IsOpenImmersion i›
  let uK := genericFibreRestrict R K g gU u
  have hopen : IsOpenImmersion uK.1 := isOpenImmersion_genericFibreRestrict K u
  have hclopen : IsClopen (Set.range uK.1.base) :=
    ⟨isClosed_range_genericFibreRestrict K u, uK.1.isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range uK.1.base).Nonempty := by
    obtain ⟨p⟩ := nonempty_genericFibre K LU
    exact ⟨uK.1.base p, p, rfl⟩
  have hrange : Set.range uK.1.base = Set.univ := by
    rcases isClopen_iff.mp hclopen with h | h
    · exact absurd h hne.ne_empty
    · exact h
  have : Epi uK.1.base := by
    rw [TopCat.epi_iff_surjective, ← Set.range_eq_univ]
    exact hrange
  have hisoK : IsIso uK.1 := IsOpenImmersion.isIso uK.1
  let vK : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K))
      (pullback.snd gU (specGenericFibreInclusion R K)) :=
    ⟨inv uK.1, by rw [IsIso.inv_comp_eq, uK.2]⟩
  have hiso : IsIso u.1 :=
    neronTwoModels_isoExtension_isIso (K := K) hNU.neronMapping hN.neronMapping hU.smooth
      hN.smooth vK (IsIso.hom_inv_id uK.1) (IsIso.inv_hom_id uK.1) (u := u) rfl
  have : IsIso i := hiso
  have hsq : IsPullback (inv i) g gU (𝟙 (Spec (CommRingCat.of R))) := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [Category.comp_id, IsIso.inv_comp_eq, hi]
  exact ⟨hiso, hU.of_isPullback hsq⟩

end Main

end OpenModels

end NeronModelInfra.MappingProperty.OpenAbelianModels

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NeronModelInfra.MappingProperty.OpenAbelianModels

namespace NeronModelInfra.NeronModelPropertyBundle

universe u

theorem isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B U : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} {gU : U ⟶ Spec (CommRingCat.of R)}
    (hN : NeronModelPropertyBundle R K g)
    [PreconnectedSpace ↥(pullback g (specGenericFibreInclusion R K))]
    (i : U ⟶ B) [IsOpenImmersion i] (hi : i ≫ g = gU)
    (hU : AbelianSchemePropertyBundle R gU) :
    IsIso i ∧ AbelianSchemePropertyBundle R g :=
  OpenModels.isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion K hN i hi hU

end NeronModelInfra.NeronModelPropertyBundle
end

end Src_DotTwoNeronPort297

section Src_DotTwoTamePort080

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem irreduciblePolynomial_not_irreducible_of_field_factor_natDegree_lt
    {K : Type*} [Field K] {f g h : K[X]}
    (hfactor : f = g * h)
    (hgpos : 0 < g.natDegree)
    (hglt : g.natDegree < f.natDegree) :
    ¬ Irreducible f := by
  intro hirr
  have hg_notunit : ¬ IsUnit g := by
    intro hgunit
    exact (Nat.ne_of_gt hgpos) (Polynomial.natDegree_eq_zero_of_isUnit hgunit)
  rcases hirr.isUnit_or_isUnit hfactor with hgunit | hhunit
  · exact hg_notunit hgunit
  · have hg_ne : g ≠ 0 := by
      intro hgzero
      rw [hgzero, Polynomial.natDegree_zero] at hgpos
      exact (Nat.lt_irrefl 0) hgpos
    have hh_ne : h ≠ 0 := hhunit.ne_zero
    have hdeg : f.natDegree = g.natDegree := by
      simpa [hfactor, Polynomial.natDegree_eq_zero_of_isUnit hhunit] using
        (Polynomial.natDegree_mul hg_ne hh_ne)
    exact (Nat.ne_of_lt hglt) hdeg.symm

theorem irreduciblePolynomial_not_irreducible_of_valuation_factorization
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {F G H : (absoluteValueValuationSubring v hnonarch)[X]}
    {f : K[X]} {r : ℕ}
    (hFmap : F.map (algebraMap
        (absoluteValueValuationSubring v hnonarch) K) = f)
    (hFdegree : F.natDegree = f.natDegree)
    (hfactor : F = G * H)
    (hGdegree : G.natDegree = r)
    (hrpos : 0 < r)
    (hrlt : r < F.natDegree) :
    ¬ Irreducible f := by
  let V := absoluteValueValuationSubring v hnonarch
  let φ : V →+* K := algebraMap V K
  have hφinj : Function.Injective φ := by
    intro x y hxy
    exact Subtype.ext (by simpa [φ] using hxy)
  let Gk : K[X] := G.map φ
  let Hk : K[X] := H.map φ
  have hfacK : f = Gk * Hk := by
    calc
      f = F.map φ := hFmap.symm
      _ = (G * H).map φ := by rw [hfactor]
      _ = G.map φ * H.map φ := by rw [Polynomial.map_mul]
      _ = Gk * Hk := rfl
  have hGkDegree : Gk.natDegree = r := by
    calc
      Gk.natDegree = G.natDegree := by
        simpa [Gk] using Polynomial.natDegree_map_eq_of_injective hφinj G
      _ = r := hGdegree
  have hGkpos : 0 < Gk.natDegree := by
    simpa [hGkDegree] using hrpos
  have hGklt : Gk.natDegree < f.natDegree := by
    simpa [hGkDegree, hFdegree] using hrlt
  exact irreduciblePolynomial_not_irreducible_of_field_factor_natDegree_lt
    hfacK hGkpos hGklt

theorem irreduciblePolynomial_polynomial_ne_zero_of_eq_X_pow_mul_of_coeff_zero_ne_zero
    {k : Type*} [Field k] {P Q : k[X]} {r : ℕ}
    (hfactor : P = Polynomial.X ^ r * Q)
    (hQ0 : Q.coeff 0 ≠ 0) :
    P ≠ 0 := by
  have hQne : Q ≠ 0 := by
    intro hQzero
    exact hQ0 (by rw [hQzero, Polynomial.coeff_zero])
  rw [hfactor]
  exact mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hQne

theorem irreduciblePolynomial_hensel_reduction_factor_input_not_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hrpos : 0 < r) (hrlt : r < F.natDegree)
    (hfactor :
      F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch)) =
        Polynomial.X ^ r *
          (F.map (IsLocalRing.residue
            (absoluteValueValuationSubring v hnonarch)) /ₘ
              Polynomial.X ^ r))
    (hnatDegree : (Polynomial.X ^ r :
        (IsLocalRing.ResidueField
          (absoluteValueValuationSubring v hnonarch))[X]).natDegree =
        r)
    (hcoprime : IsCoprime (Polynomial.X ^ r)
      (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r))
    (hQ0 : ((F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r).coeff 0) ≠ 0)
    {f : K[X]}
    (hFmap : F.map (algebraMap
        (absoluteValueValuationSubring v hnonarch) K) = f)
    (hFdegree : F.natDegree = f.natDegree) :
    ¬ Irreducible f := by
  let V := absoluteValueValuationSubring v hnonarch
  let k := IsLocalRing.ResidueField V
  let fbar : k[X] := F.map (IsLocalRing.residue V)
  let qbar : k[X] := fbar /ₘ Polynomial.X ^ r
  have hprim : F.map (IsLocalRing.residue V) ≠ 0 := by
    exact
      irreduciblePolynomial_polynomial_ne_zero_of_eq_X_pow_mul_of_coeff_zero_ne_zero
        hfactor hQ0
  rcases henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing
      (R := V) (f := F) (gbar := (Polynomial.X ^ r : k[X])) (hbar := qbar)
      hprim (by simpa [V, k, fbar, qbar] using hfactor) hcoprime with
    ⟨G, H, hGdegree_res, _hHle, hGH, _hGmap, _hHmap⟩
  have hGdegree : G.natDegree = r := hGdegree_res.trans hnatDegree
  exact irreduciblePolynomial_not_irreducible_of_valuation_factorization
    v hnonarch hFmap hFdegree hGH hGdegree hrpos hrlt

theorem irreduciblePolynomial_field_coeffs_hensel_input_not_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    (f : K[X])
    (hfcoeff : ∀ i : ℕ, v (f.coeff i) ≤ 1)
    (hconst : v (f.coeff 0) < 1)
    (hlead : v f.leadingCoeff < 1)
    {n : ℕ} (hn : v (f.coeff n) = 1) :
    ¬ Irreducible f := by
  rcases irreduciblePolynomial_exists_hensel_reduction_factor_input_of_field_coeffs
      v hnonarch f hfcoeff hconst hlead hn with
    ⟨F, r, hFmap, hFdegree, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩
  exact irreduciblePolynomial_hensel_reduction_factor_input_not_irreducible
    v hnonarch F hrpos hrlt hfactor hnatDegree hcoprime hQ0
    hFmap hFdegree

theorem irreduciblePolynomial_normalized_scale_hensel_input_not_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m)
    (hconst : v (f.coeff 0) < m)
    (hlead : v f.leadingCoeff < m) :
    let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
    ¬ Irreducible g := by
  intro g
  rcases irreduciblePolynomial_normalized_scale_hensel_reduction_factor_input
      v hnonarch hmpos hnmax hbound hconst hlead with
    ⟨F, r, hFmap, hFdegree, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩
  exact irreduciblePolynomial_hensel_reduction_factor_input_not_irreducible
    v hnonarch F hrpos hrlt hfactor hnatDegree hcoprime hQ0
    hFmap hFdegree

theorem irreduciblePolynomial_irreducible_normalized_scale_of_irreducible
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hirr : Irreducible f) :
    Irreducible (Polynomial.C (f.coeff n)⁻¹ * f) := by
  have hmne : m ≠ 0 := ne_of_gt hmpos
  have hn_ne : f.coeff n ≠ 0 := by
    intro hzero
    have h0m : (0 : ℝ) = m := by
      simpa [hzero] using hnmax
    exact hmne h0m.symm
  have hunit :
      IsUnit (Polynomial.C (f.coeff n)⁻¹ : K[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hn_ne))
  exact (irreducible_isUnit_mul hunit).2 hirr

theorem irreduciblePolynomial_not_both_endpoint_abs_lt_coeff_max_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hirr : Irreducible f)
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m) :
    ¬ (v (f.coeff 0) < m ∧ v f.leadingCoeff < m) := by
  intro hend
  have hscaled_irreducible :
      Irreducible (Polynomial.C (f.coeff n)⁻¹ * f) :=
    irreduciblePolynomial_irreducible_normalized_scale_of_irreducible
      v hmpos hnmax hirr
  have hscaled_not_irreducible :
      ¬ Irreducible (Polynomial.C (f.coeff n)⁻¹ * f) :=
    irreduciblePolynomial_normalized_scale_hensel_input_not_irreducible
      v hnonarch hmpos hnmax hbound hend.1 hend.2
  exact hscaled_not_irreducible hscaled_irreducible

theorem irreduciblePolynomial_coeff_max_le_endpoint_max_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hirr : Irreducible f)
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m) :
    m ≤ max (v (f.coeff 0)) (v f.leadingCoeff) := by
  by_contra hnot
  have hmaxlt : max (v (f.coeff 0)) (v f.leadingCoeff) < m :=
    lt_of_not_ge hnot
  have hconst : v (f.coeff 0) < m :=
    (le_max_left (v (f.coeff 0)) (v f.leadingCoeff)).trans_lt hmaxlt
  have hlead : v f.leadingCoeff < m :=
    (le_max_right (v (f.coeff 0)) (v f.leadingCoeff)).trans_lt hmaxlt
  exact irreduciblePolynomial_not_both_endpoint_abs_lt_coeff_max_of_irreducible
    v hnonarch hirr hmpos hnmax hbound ⟨hconst, hlead⟩

theorem irreduciblePolynomial_coeff_abs_le_endpoint_max_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} (hirr : Irreducible f) :
    ∀ i : ℕ, v (f.coeff i) ≤ max (v (f.coeff 0)) (v f.leadingCoeff) := by
  rcases irreduciblePolynomial_exists_coeff_abs_max_of_ne_zero
      v hirr.ne_zero with
    ⟨m, n, hmpos, _hnle, hnmax, hbound⟩
  have hmle : m ≤ max (v (f.coeff 0)) (v f.leadingCoeff) :=
    irreduciblePolynomial_coeff_max_le_endpoint_max_of_irreducible
      v hnonarch hirr hmpos hnmax hbound
  intro i
  exact (hbound i).trans hmle

theorem irreduciblePolynomial_monic_coeff_abs_le_one_of_const_abs_le_one_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} (hirr : Irreducible f)
    (hmonic : f.Monic)
    (hconst : v (f.coeff 0) ≤ 1) :
    ∀ i : ℕ, v (f.coeff i) ≤ 1 := by
  have hlead : v f.leadingCoeff = 1 := by
    rw [hmonic.leadingCoeff, v.map_one]
  have hendpoint :
      max (v (f.coeff 0)) (v f.leadingCoeff) ≤ 1 := by
    rw [hlead]
    exact max_le hconst le_rfl
  intro i
  exact
    (irreduciblePolynomial_coeff_abs_le_endpoint_max_of_irreducible
      v hnonarch hirr i).trans hendpoint

theorem irreduciblePolynomial_exists_valuation_lift_of_monic_const_abs_le_one_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} (hirr : Irreducible f)
    (hmonic : f.Monic)
    (hconst : v (f.coeff 0) ≤ 1) :
    ∃ F : (absoluteValueValuationSubring v hnonarch)[X],
      F.map (algebraMap
          (absoluteValueValuationSubring v hnonarch) K) = f ∧
        F.natDegree = f.natDegree := by
  rcases
      exists_polynomial_over_absoluteValueUnitBallSubringAsValuationSubring_of_coeff_abs_le_one
        v hnonarch f
        (irreduciblePolynomial_monic_coeff_abs_le_one_of_const_abs_le_one_of_irreducible
          v hnonarch hirr hmonic hconst) with
    ⟨F, hmap, hdegree, _hcoeff⟩
  exact ⟨F, hmap, hdegree⟩

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort080
