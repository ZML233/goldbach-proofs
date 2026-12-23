import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.CommGrp_
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M059
import Conjectures.Erdos.MerelMaximalWeil.M061
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M070
import Conjectures.Erdos.MerelMaximalWeil.M071
import Conjectures.Erdos.MerelMaximalWeil.M072
import Conjectures.Erdos.MerelMaximalWeil.M121

section Src_DotTwoArithmeticFrobeniusConjugacyDraft

open NumberField IsDedekindDomain
open scoped NumberField Pointwise
namespace DotTwoMerel

theorem ratio_frob_eq_one_at_same_place
    {K E : Type} {U : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [CommGroup U]
    (δ : (E ≃ₐ[K] E) →* U) (V W : HeightOneSpectrum (𝓞 E))
    (hVW : V.under (𝓞 K) = W.under (𝓞 K))
    [Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal]
    (σ : E ≃ₐ[K] E) (hσ : (RingOfIntegers.mapAlgHom σ).IsArithFrobAt V.asIdeal)
    (hd : δ σ = 1) : δ (numberFieldArithFrobAt K E W) = 1 := by
  let p := (W.under (𝓞 K)).asIdeal
  letI : V.asIdeal.IsPrime := V.isPrime
  letI : W.asIdeal.IsPrime := W.isPrime
  letI : V.asIdeal.LiesOver p := ⟨(congrArg HeightOneSpectrum.asIdeal hVW).symm⟩
  letI : W.asIdeal.LiesOver p := ⟨rfl⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p V.asIdeal W.asIdeal (E ≃ₐ[K] E)
  have hs : IsArithFrobAt (𝓞 K) (τ * σ * τ⁻¹) W.asIdeal := by
    rw [← hτ]
    exact IsArithFrobAt.conj (show IsArithFrobAt (𝓞 K) σ V.asIdeal from hσ) τ
  have hs' : (RingOfIntegers.mapAlgHom (τ * σ * τ⁻¹)).IsArithFrobAt W.asIdeal := hs
  rw [← eq_numberFieldArithFrobAt_of_unramified (K := K) (E := E) W (τ * σ * τ⁻¹) hs',
    map_mul, map_mul, map_inv, hd, mul_one, mul_inv_cancel]

end DotTwoMerel

end Src_DotTwoArithmeticFrobeniusConjugacyDraft

section Src_DotTwoChevalleyPort047

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.CurveModel_nonempty_of_perfectField

universe u v w

noncomputable section

open CategoryTheory AlgebraicGeometry IntermediateField AlgebraicCurve

namespace P2mModelK

theorem nonempty_of_separatingGenerator (K : Type u) [Field K] [PerfectField K]
    {L : Type u} [Field L] [Algebra K L] (t : L) [Fact (t ≠ 0)] (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ L] [Algebra.IsSeparable K⟮t⟯ L] : Nonempty (CurveModel K L) := by
  obtain ⟨hpr, hsm, ⟨P, hPb, hPr⟩, haff⟩ := CurveModel.isProper_smooth_places_affineCover_glued K t
    ht
  have := hpr
  have := hsm
  exact ⟨{ C := CurveModel.glued K t
           toBase := CurveModel.gluedToBase K t
           ffEquiv := CurveModel.gluedFunctionFieldEquiv K t
           ffEquiv_algebraMap := CurveModel.gluedFunctionFieldEquiv_algebraMap K t
           placeOfPoint := P
           placeOfPoint_bijective := hPb
           range_stalk_eq := hPr
           finset_subset_affineOpen := haff }⟩

section Separating

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]

theorem essFiniteType_of_hfg
    (hfg : ∃ x : L, Transcendental K x ∧ FiniteDimensional K⟮x⟯ L) : Algebra.EssFiniteType K L := by
  obtain ⟨x, -, hfin⟩ := hfg
  have : Algebra.EssFiniteType K K⟮x⟯ :=
    IntermediateField.essFiniteType_iff.mpr ⟨{x}, by rw [Finset.coe_singleton]⟩
  have : Algebra.EssFiniteType K⟮x⟯ L := inferInstance
  exact Algebra.EssFiniteType.comp K K⟮x⟯ L

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem isTranscendenceBasis_of_hfg {x : L} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ L] :
    IsTranscendenceBasis K ![x] := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2
    ⟨algebraicIndependent_iff_transcendental.2 hx, ?_⟩
  have hr : Set.range ![x] = {x} := Matrix.range_cons_empty x ![]
  rw [hr]
  have : Algebra.IsAlgebraic K⟮x⟯ L := Algebra.IsAlgebraic.of_finite K⟮x⟯ L
  exact Algebra.IsAlgebraic.trans (Algebra.adjoin K ({x} : Set L)) K⟮x⟯ L

end Separating

theorem nonempty_same_universe (K : Type u) [Field K] [PerfectField K]
    (L : Type u) [Field L] [Algebra K L]
    (hfg : ∃ x : L, Transcendental K x ∧ FiniteDimensional K⟮x⟯ L) : Nonempty (CurveModel K L) := by
  have hess := essFiniteType_of_hfg hfg
  obtain ⟨x, hx, hfin⟩ := hfg
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  have hxb : IsTranscendenceBasis K ![x] := isTranscendenceBasis_of_hfg hx
  have hcard : s.card = 1 := by
    have h := hxb.lift_cardinalMk_eq hs
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin, Fintype.card_coe] at h
    norm_num at h
    exact_mod_cast h.symm
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hcard
  have ht : Transcendental K t := hs.1.transcendental ⟨t, Finset.mem_singleton_self t⟩
  have : Fact (t ≠ 0) := ⟨fun h0 => ht (h0 ▸ isAlgebraic_zero)⟩
  have hcoe : ((({t} : Finset L) : Set L)) = {t} := Finset.coe_singleton t
  have hsep' : Algebra.IsSeparable K⟮t⟯ L := by
    rw [hcoe] at hsep
    exact hsep
  have : Algebra.IsAlgebraic K⟮t⟯ L := by
    have h := hs.isAlgebraic_field
    have hr : Set.range ((↑) : (({t} : Finset L)) → L) = {t} := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact Finset.mem_singleton.mp z.property
      · intro hy
        have hy' : y = t := hy
        subst y
        exact ⟨⟨t, Finset.mem_singleton_self t⟩, rfl⟩
    rw [hr] at h
    exact h
  have : Algebra.EssFiniteType K⟮t⟯ L := Algebra.EssFiniteType.of_comp K K⟮t⟯ L
  have : FiniteDimensional K⟮t⟯ L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact nonempty_of_separatingGenerator K t ht

def congr {K : Type u} [Field K] {L : Type v} {L' : Type w} [Field L] [Field L'] [Algebra K L]
    [Algebra K L'] (e : L' ≃ₐ[K] L) (M : CurveModel K L') : CurveModel K L where
  C := M.C
  toBase := M.toBase
  ffEquiv := e.symm.toRingEquiv.trans M.ffEquiv
  ffEquiv_algebraMap a := by
    change M.ffEquiv (e.symm (algebraMap K L a)) = _
    rw [e.symm.commutes]
    exact M.ffEquiv_algebraMap a
  placeOfPoint x := Place.congrEquiv e.toRingEquiv (fun a => e.commutes a) (M.placeOfPoint x)
  placeOfPoint_bijective :=
    (Place.congrEquiv e.toRingEquiv (fun a => e.commutes a)).bijective.comp M.placeOfPoint_bijective
  range_stalk_eq x := by
    have hM := M.range_stalk_eq x
    have hcomp : ((e.symm.toRingEquiv.trans M.ffEquiv).symm : M.C.functionField ≃+*
      L).toRingHom.comp
          (algebraMap (M.C.presheaf.stalk x.1) M.C.functionField) =
        (e.toRingEquiv : L' →+* L).comp
          ((M.ffEquiv.symm : M.C.functionField ≃+* L').toRingHom.comp
            (algebraMap (M.C.presheaf.stalk x.1) M.C.functionField)) := by
      ext y
      rfl
    rw [hcomp, ← RingHom.map_range, hM, Subring.map_equiv_eq_comap_symm]
    rfl
  finset_subset_affineOpen := M.finset_subset_affineOpen

theorem small_of_hfg {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (hfg : ∃ x : L, Transcendental K x ∧ FiniteDimensional K⟮x⟯ L) : Small.{u} L := by
  obtain ⟨x, hx, hfin⟩ := hfg
  have e1 : K⟮x⟯ ≃ₐ[K] RatFunc K := (RatFunc.algEquivOfTranscendental x hx).symm
  have : Small.{u} K⟮x⟯ := small_of_injective e1.injective
  let b := Module.finBasis K⟮x⟯ L
  exact small_of_injective b.equivFun.injective

theorem transcendental_algEquiv {K : Type u} [Field K] {L : Type v} {L' : Type w} [Field L] [Field
  L']
    [Algebra K L] [Algebra K L'] (e : L' ≃ₐ[K] L) {x : L} (hx : Transcendental K x) :
    Transcendental K (e.symm x) := by
  intro halg
  apply hx
  obtain ⟨p, hp0, hp⟩ := halg
  refine ⟨p, hp0, ?_⟩
  have h := congrArg e hp
  rw [Polynomial.aeval_algHom_apply, map_zero, e.apply_symm_apply] at h
  exact h

theorem finiteDimensional_algEquiv {K : Type u} [Field K] {L : Type v} {L' : Type w} [Field L]
  [Field L']
    [Algebra K L] [Algebra K L'] (e : L' ≃ₐ[K] L) (x : L) [FiniteDimensional K⟮x⟯ L] :
    FiniteDimensional K⟮e.symm x⟯ L' := by
  have hmap : (K⟮x⟯).map (e.symm : L →ₐ[K] L') = K⟮e.symm x⟯ := by
    rw [adjoin_map, Set.image_singleton]
    exact rfl
  let e₁ : K⟮x⟯ ≃+* K⟮e.symm x⟯ :=
    (((K⟮x⟯).equivMap (e.symm : L →ₐ[K] L')).trans (equivOfEq hmap)).toRingEquiv
  exact Module.Finite.of_equiv_equiv e₁ (e.symm : L ≃ₐ[K] L').toRingEquiv (by ext y; rfl)

theorem main (K : Type u) (L : Type v) [Field K] [PerfectField K] [Field L] [Algebra K
  L]
    (hfg : ∃ x : L, Transcendental K x ∧ FiniteDimensional K⟮x⟯ L) :
    Nonempty (CurveModel K L) := by
  have := small_of_hfg hfg
  let e : Shrink.{u} L ≃ₐ[K] L := Shrink.algEquiv K L
  have hfg' : ∃ x : Shrink.{u} L, Transcendental K x ∧ FiniteDimensional K⟮x⟯ (Shrink.{u} L) := by
    obtain ⟨x, hx, hfin⟩ := hfg
    exact ⟨e.symm x, transcendental_algEquiv e hx, finiteDimensional_algEquiv e x⟩
  obtain ⟨M⟩ := nonempty_same_universe K (Shrink.{u} L) hfg'
  exact ⟨congr e M⟩

end P2mModelK

end
end AlgebraicCurves.Models.Proofs.CurveModel_nonempty_of_perfectField

universe u v w

open CategoryTheory AlgebraicGeometry IntermediateField AlgebraicCurve

open AlgebraicCurves.Models.Proofs.CurveModel_nonempty_of_perfectField in
theorem AlgebraicCurve.CurveModel.nonempty_of_perfectField
    (K : Type u) (L : Type v) [Field K] [PerfectField K] [Field L] [Algebra K L]
    (hfg : ∃ x : L, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      L)) L) :
    Nonempty (CurveModel K L) :=
  P2mModelK.main K L hfg
end ProofImplementation

end Src_DotTwoChevalleyPort047

section Src_DotTwoFibreBundle

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u

theorem model_special_fibre_bundle
    {R Q K k : Type u} [CommRing R] [IsLocalRing R]
    [Field Q] [Field K] [Field k]
    {X A : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    {q : A ⟶ Spec (CommRingCat.of Q)}
    [Smooth f] [IsProper f] [GeometricallyConnected f] [Smooth q]
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (Gq : RelativeGroupLaw Q q)
    (j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Q))
    (r : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (e : pullback f j ≅ pullback q b) (g : ℕ)
    (hg : topologicalKrullDim A = g) :
    let B := Spec (CommRingCat.of k)
    let Y := Over.mk (pullback.snd f r)
    let J : ∀ T : Over B, AddCommGroup (T ⟶ Y) := overFibreAddCommGroup G hc r
    IsProper Y.hom ∧ Smooth Y.hom ∧ GeometricallyConnected Y.hom ∧
    (∀ (T U : Over B) (m : T ⟶ U) (x y : U ⟶ Y),
      m ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (m ≫ x) (m ≫ y)) ∧
      topologicalKrullDim Y.left = g := by
  obtain ⟨hs, hp, hgconn⟩ := model_baseChange_properties f r
  exact ⟨hp, hs, hgconn,
    fun T U m x y => overFibre_add_natural G hc r m x y,
    model_special_fibre_dimension_of_generic_iso G Gq j b r e g hg⟩

end DotTwoMerel

end Src_DotTwoFibreBundle

section Src_DotTwoFibreSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u
noncomputable section

abbrev FibreTerminalPoint {B X S : Scheme.{u}} (j : B ⟶ S) (f : X ⟶ S) :=
  Over.mk (𝟙 B) ⟶ Over.mk (pullback.snd f j)

def relativeCastBaseAddEquiv {R : Type u} [CommRing R]
    {X T : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {a b : T ⟶ Spec (CommRingCat.of R)} (h : a = b) :
    let _ := G.pointGroup a
    let _ := G.pointGroup b
    Additive (SchemeHomOver a f) ≃+ Additive (SchemeHomOver b f) := by
  subst b
  let _ := G.pointGroup a
  exact AddEquiv.refl _

def fibreTerminalAddEquiv {R : Type u} [CommRing R]
    {B X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (j : B ⟶ Spec (CommRingCat.of R)) :
    let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 B))
    let _ := G.pointGroup j
    FibreTerminalPoint j f ≃+ Additive (SchemeHomOver j f) := by
  let _ := G.pointGroup j
  let U : Over B := Over.mk (𝟙 B)
  let _ := overFibreAddCommGroup G hc j U
  let _ := relativePointCommGroup G hc (U.hom ≫ j)
  let e := ((overFibreHomEquiv j f U).trans Additive.ofMul).addEquiv
  have hh : U.hom ≫ j = j := Category.id_comp j
  exact e.trans (relativeCastBaseAddEquiv G hh)

def properFibreSpecializationHom
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsProper f]
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
    let _ := overFibreAddCommGroup G hc r (Over.mk (𝟙 _))
    FibreTerminalPoint j f →+ FibreTerminalPoint r f := by
  intro j r genericGroup residueGroup
  let _ := G.pointGroup j
  let _ := G.pointGroup r
  exact (fibreTerminalAddEquiv G hc r).symm.toAddMonoidHom.comp
    ((properSpecializationHom (K := K) G).toAdditive.comp
      (fibreTerminalAddEquiv G hc j).toAddMonoidHom)

theorem properFibreSpecializationHom_kernel
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsProper f]
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
    (n : ℕ) (hn : IsUnit (n : R)) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
    let _ := overFibreAddCommGroup G hc r (Over.mk (𝟙 _))
    ∀ x : FibreTerminalPoint j f, n • x = 0 →
      properFibreSpecializationHom (K := K) G hc x = 0 → x = 0 := by
  intro j r genericGroup residueGroup x hx hred
  let _ := G.pointGroup j
  let _ := G.pointGroup r
  let eK := fibreTerminalAddEquiv G hc j
  let ek := fibreTerminalAddEquiv G hc r
  let sp := properSpecializationHom (K := K) G
  have ha : n • eK x = 0 := by rw [← map_nsmul, hx, map_zero]
  have hb : sp.toAdditive (eK x) = 0 := by
    have hh := congrArg (fun y => ek y) hred
    change ek (ek.symm (sp.toAdditive (eK x))) = ek 0 at hh
    rw [ek.apply_symm_apply, map_zero] at hh
    exact hh
  have ham : (eK x).toMul ^ n = 1 := congrArg Additive.toMul ha
  have hbm : sp (eK x).toMul = 1 := congrArg Additive.toMul hb
  have hx1 := properSpecializationHom_torsion_kernel (K := K) G hc n hn (eK x).toMul ham hbm
  apply eK.injective
  rw [map_zero]
  exact congrArg Additive.ofMul hx1

theorem properFibreSpecializationHom_prime_to_residue_kernel
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsProper f]
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
    (p : ℕ) (hp : p.Prime) [CharP (IsLocalRing.ResidueField R) p] :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
    let _ := overFibreAddCommGroup G hc r (Over.mk (𝟙 _))
    ∀ x : FibreTerminalPoint j f, IsOfFinAddOrder x →
      Nat.Coprime (addOrderOf x) p →
      properFibreSpecializationHom (K := K) G hc x = 0 → x = 0 := by
  intro j r genericGroup residueGroup x _hx hcpx hred
  exact properFibreSpecializationHom_kernel (K := K) G hc (addOrderOf x)
    (natCast_isUnit_of_coprime_residue_char p (addOrderOf x) hp hcpx)
    x (addOrderOf_nsmul_eq_zero x) hred

end
end DotTwoMerel

end Src_DotTwoFibreSpecialization

section Src_DotTwoHenselianTateSpecializationDraft

open AlgebraicGeometry CategoryTheory
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel

universe u

def RelativeTestPoints {R : Type u} [CommRing R] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (_hc : L.IsCommutative) (t : T ⟶ Spec (CommRingCat.of R)) :=
  Additive (SchemeHomOver t f)

instance {R : Type u} [CommRing R] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative) (t : T ⟶ Spec (CommRingCat.of R)) :
    AddCommGroup (RelativeTestPoints L hc t) :=
  @Additive.addCommGroup _ (L.pointCommGroup hc t)

abbrev relativeTestToPoint {R : Type u} [CommRing R] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {L : RelativeGroupLaw R f}
    {hc : L.IsCommutative} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : RelativeTestPoints L hc t) : SchemeHomOver t f := Additive.toMul x

abbrev relativeTestOfPoint {R : Type u} [CommRing R] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {L : RelativeGroupLaw R f}
    {hc : L.IsCommutative} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t f) : RelativeTestPoints L hc t := Additive.ofMul x

noncomputable def relativeTestRestriction {R : Type u} [CommRing R] {X T U : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (t : T ⟶ Spec (CommRingCat.of R)) (s : U ⟶ Spec (CommRingCat.of R))
    (j : U ⟶ T) (hj : j ≫ t = s) : RelativeTestPoints L hc t →+ RelativeTestPoints L hc s := by
  letI : CommGroup (SchemeHomOver t f) := L.pointCommGroup hc t
  letI : CommGroup (SchemeHomOver s f) := L.pointCommGroup hc s
  exact (pointRestrictionHom L t s j hj).toAdditive

@[simp] theorem relativeTestRestriction_coe {R : Type u} [CommRing R] {X T U : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (t : T ⟶ Spec (CommRingCat.of R)) (s : U ⟶ Spec (CommRingCat.of R))
    (j : U ⟶ T) (hj : j ≫ t = s) (x : RelativeTestPoints L hc t) :
    (relativeTestToPoint (relativeTestRestriction L hc t s j hj x)).1 = j ≫ (relativeTestToPoint x).1 :=
  rfl

theorem relativeTest_nsmul_eq_zero_iff {R : Type u} [CommRing R] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {L : RelativeGroupLaw R f} {hc : L.IsCommutative}
    {t : T ⟶ Spec (CommRingCat.of R)} (n : ℕ) (x : RelativeTestPoints L hc t) :
    n • x = 0 ↔ L.IsTorsionPoint t n (relativeTestToPoint x) := by
  rw [RelativeGroupLaw.isTorsionPoint_def, relative_nsmul_eq_pow]
  rfl

theorem exists_henselianTateSpecializationEquiv
    {R V Ω : Type} [CommRing R] [CommRing V] [IsDomain V] [ValuationRing V]
    [HenselianLocalRing V] [Field Ω] [Algebra V Ω] [IsFractionRing V Ω]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f]
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (t : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of R))
    (ℓ : ℕ) [Fact ℓ.Prime] (hEtale : ∀ n : ℕ, Etale (L.schemeNsmul (ℓ ^ n))) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap V Ω))
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue V))
    (∀ (n : ℕ) (y : SchemeHomOver (j ≫ t) f), L.IsTorsionPoint (j ≫ t) (ℓ ^ n) y →
      ∃ x : SchemeHomOver t f, L.IsTorsionPoint t (ℓ ^ n) x ∧ j ≫ x.1 = y.1) →
    let g := relativeTestRestriction L hc t (j ≫ t) j rfl
    let q := relativeTestRestriction L hc t (r ≫ t) r rfl
    Function.Bijective (TateModule.map ℓ g) ∧
    ∃ e : TateModule ℓ (RelativeTestPoints L hc (j ≫ t)) ≃ₗ[ℤ_[ℓ]]
        TateModule ℓ (RelativeTestPoints L hc (r ≫ t)),
      e.toLinearMap.comp (TateModule.map ℓ g) = TateModule.map ℓ q := by
  intro j r hLift g q
  have hg := tateMap_bijective_of_unique_torsion_lifts ℓ g (by
    intro n y hy
    obtain ⟨x, hx, hxy⟩ := hLift n (relativeTestToPoint y)
      ((relativeTest_nsmul_eq_zero_iff _ _).mp hy)
    have hxy' : g (relativeTestOfPoint x) = y := by
      change relativeTestToPoint (g (relativeTestOfPoint x)) = relativeTestToPoint y
      apply Subtype.ext
      exact hxy
    refine ⟨relativeTestOfPoint x, ⟨(relativeTest_nsmul_eq_zero_iff _ _).mpr hx, hxy'⟩, ?_⟩
    intro z hz
    change relativeTestToPoint z = x
    apply relative_valuation_generic_restriction_injective (Ω := Ω) t
    exact hz.2.trans hxy'.symm)
  have hq := tateMap_bijective_of_unique_torsion_lifts ℓ q (by
    intro n y hy
    haveI : Etale (L.schemeNsmul (ℓ ^ n)) := hEtale n
    obtain ⟨x, ⟨hx, hxy⟩, hu⟩ := henselianRelativeTorsion_residue_existsUnique L t (ℓ ^ n)
      (relativeTestToPoint y) ((relativeTest_nsmul_eq_zero_iff _ _).mp hy)
    have hxy' : q (relativeTestOfPoint x) = y := by
      change relativeTestToPoint (q (relativeTestOfPoint x)) = relativeTestToPoint y
      apply Subtype.ext
      exact hxy
    refine ⟨relativeTestOfPoint x, ⟨(relativeTest_nsmul_eq_zero_iff _ _).mpr hx, hxy'⟩, ?_⟩
    intro z hz
    change relativeTestToPoint z = x
    have hzr : r ≫ (relativeTestToPoint z).1 = (relativeTestToPoint y).1 :=
      congrArg (fun b : RelativeTestPoints L hc (r ≫ t) => (relativeTestToPoint b).1) hz.2
    exact hu _ ⟨(relativeTest_nsmul_eq_zero_iff _ _).mp hz.1, hzr⟩)
  let eg := LinearEquiv.ofBijective (TateModule.map ℓ g) hg
  let eq := LinearEquiv.ofBijective (TateModule.map ℓ q) hq
  refine ⟨hg, eg.symm.trans eq, ?_⟩
  apply LinearMap.ext
  intro x
  change eq (eg.symm (eg x)) = eq x
  rw [eg.symm_apply_apply]

end DotTwoMerel

end Src_DotTwoHenselianTateSpecializationDraft

section Src_DotTwoNativeFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
universe u v
noncomputable section

def adjunctionPointMulEquiv
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    [CartesianMonoidalCategory D] [BraidedCategory D]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    {L : C ⥤ D} {F : D ⥤ C} (adj : L ⊣ F) [F.Braided]
    (A : CommGrp D) (T : C) :
    (L.obj T ⟶ A.X) ≃* (T ⟶ (F.mapCommGrp.obj A).X) where
  toEquiv := adj.homEquiv T A.X
  map_mul' x y := by
    let X := A.X
    let E := adj.homEquiv T X
    have hpair : adj.homEquiv T (X ⊗ X) (lift x y) =
        lift (E x) (E y) ≫ Functor.LaxMonoidal.μ F X X := by
      apply (cancel_mono (CartesianMonoidalCategory.prodComparison F X X)).mp
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
          Functor.Monoidal.μ_fst, lift_fst, E, ← adj.homEquiv_naturality_right]
      · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
          Functor.Monoidal.μ_snd, lift_snd, E, ← adj.homEquiv_naturality_right]
    change E (lift x y ≫ MonObj.mul (X := X)) =
      lift (E x) (E y) ≫ Functor.LaxMonoidal.μ F X X ≫ F.map (MonObj.mul (X := X))
    change adj.homEquiv T X _ = _
    rw [adj.homEquiv_naturality_right, hpair, Category.assoc]

def nativeRelativePointMulEquiv {R : Type u} [CommRing R]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [GrpObj (Over.mk f)] (t : T ⟶ Spec (CommRingCat.of R)) :
    let _ := (relativeGroupLawOfGrpObj R f).pointGroup t
    SchemeHomOver t f ≃* (Over.mk t ⟶ Over.mk f) := by
  let _ := (relativeGroupLawOfGrpObj R f).pointGroup t
  refine ⟨schemeHomOverEquivOverHom t f, ?_⟩
  intro x y
  exact schemeHomOverToOverHom_overHomToSchemeHomOver _

def nativeIsoPointMulEquiv {S : Scheme.{u}} {A B : CommGrp (Over S)}
    (e : A ≅ B) (T : Over S) : (T ⟶ A.X) ≃* (T ⟶ B.X) := by
  let F := CommGrp.forget (Over S)
  let e' : A.X ≅ B.X := F.mapIso e
  letI : IsMonHom e'.hom := e.hom.hom.hom.isMonHom_hom
  exact Hom.mulEquivCongrRight e' T

def mulEquivAsAdditive {M N : Type u} [Mul M] [Mul N] (e : M ≃* N) :
    Additive M ≃+ Additive N where
  toEquiv := (Additive.toMul.trans e.toEquiv).trans Additive.ofMul
  map_add' x y := e.map_mul x.toMul y.toMul

abbrev relativeGroupLawOfBundledCommGrp {R : Type u} [CommRing R]
    (A : CommGrp (Over (Spec (CommRingCat.of R)))) : RelativeGroupLaw R A.X.hom :=
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  relativeGroupLawOfGrpObj R A.X.hom

theorem relativeGroupLawOfBundledCommGrp_comm {R : Type u} [CommRing R]
    (A : CommGrp (Over (Spec (CommRingCat.of R)))) :
    (relativeGroupLawOfBundledCommGrp A).IsCommutative := by
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  intro T t x y
  exact relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj A.comm t x y

def fibreNativePointAddEquiv {R : Type u} [CommRing R] {B : Scheme.{u}}
    (A : CommGrp (Over (Spec (CommRingCat.of R)))) (j : B ⟶ Spec (CommRingCat.of R))
    (T : Over B) :
    let G := relativeGroupLawOfBundledCommGrp A
    let hc : G.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
    let _ := overFibreAddCommGroup G hc j T
    (T ⟶ Over.mk (pullback.snd A.X.hom j)) ≃+
      Additive (T ⟶ ((Over.pullback j).mapCommGrp.obj A).X) := by
  let G := relativeGroupLawOfBundledCommGrp A
  let hc : G.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
  let _ := relativePointCommGroup G hc (T.hom ≫ j)
  let _ := overFibreAddCommGroup G hc j T
  let e₁ := ((overFibreHomEquiv j A.X.hom T).trans Additive.ofMul).addEquiv
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  let e₂ : SchemeHomOver (T.hom ≫ j) A.X.hom ≃* ((Over.map j).obj T ⟶ A.X) :=
    nativeRelativePointMulEquiv A.X.hom (T.hom ≫ j)
  let e₃ := adjunctionPointMulEquiv (Over.mapPullbackAdj j) A T
  exact e₁.trans (mulEquivAsAdditive (e₂.trans e₃))

def bundledFibrePointAddEquiv {R Q : Type u} [CommRing R] [CommRing Q] {B : Scheme.{u}}
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (A' : CommGrp (Over (Spec (CommRingCat.of Q))))
    (j : B ⟶ Spec (CommRingCat.of R)) (b : B ⟶ Spec (CommRingCat.of Q))
    (e : (Over.pullback j).mapCommGrp.obj A ≅ (Over.pullback b).mapCommGrp.obj A')
    (T : Over B) :
    let _ := overFibreAddCommGroup (relativeGroupLawOfBundledCommGrp A)
      (relativeGroupLawOfBundledCommGrp_comm A) j T
    let _ := overFibreAddCommGroup (relativeGroupLawOfBundledCommGrp A')
      (relativeGroupLawOfBundledCommGrp_comm A') b T
    (T ⟶ Over.mk (pullback.snd A.X.hom j)) ≃+
      (T ⟶ Over.mk (pullback.snd A'.X.hom b)) := by
  let _ := overFibreAddCommGroup (relativeGroupLawOfBundledCommGrp A)
    (relativeGroupLawOfBundledCommGrp_comm A) j T
  let _ := overFibreAddCommGroup (relativeGroupLawOfBundledCommGrp A')
    (relativeGroupLawOfBundledCommGrp_comm A') b T
  exact (fibreNativePointAddEquiv A j T).trans
    ((mulEquivAsAdditive (nativeIsoPointMulEquiv e T)).trans
      (fibreNativePointAddEquiv A' b T).symm)

theorem fibreNativePointAddEquiv_toMul {R : Type u} [CommRing R] {B : Scheme.{u}}
    (A : CommGrp (Over (Spec (CommRingCat.of R)))) (j : B ⟶ Spec (CommRingCat.of R))
    (T : Over B) (x : T ⟶ Over.mk (pullback.snd A.X.hom j)) :
    (fibreNativePointAddEquiv A j T x).toMul = x := by
  apply Over.OverMorphism.ext
  simp only [fibreNativePointAddEquiv, AddEquiv.trans_apply, mulEquivAsAdditive,
    AddEquiv.coe_mk, Equiv.trans_apply, Equiv.addEquiv_apply,
    nativeRelativePointMulEquiv, adjunctionPointMulEquiv, Over.mapPullbackAdj,
    Adjunction.mkOfHomEquiv_homEquiv]
  change pullback.lift (x.left ≫ pullback.fst A.X.hom j) T.hom _ = x.left
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd _ _ _).trans (Over.w x).symm

theorem nativeIsoPointMulEquiv_apply {S : Scheme.{u}} {A B : CommGrp (Over S)}
    (e : A ≅ B) (T : Over S) (x : T ⟶ A.X) :
    nativeIsoPointMulEquiv e T x = x ≫ ((CommGrp.forget (Over S)).mapIso e).hom := rfl

theorem bundledFibrePointAddEquiv_apply {R Q : Type u} [CommRing R] [CommRing Q] {B : Scheme.{u}}
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (A' : CommGrp (Over (Spec (CommRingCat.of Q))))
    (j : B ⟶ Spec (CommRingCat.of R)) (b : B ⟶ Spec (CommRingCat.of Q))
    (e : (Over.pullback j).mapCommGrp.obj A ≅ (Over.pullback b).mapCommGrp.obj A')
    (T : Over B) (x : T ⟶ Over.mk (pullback.snd A.X.hom j)) :
    bundledFibrePointAddEquiv A A' j b e T x =
      x ≫ ((CommGrp.forget (Over B)).mapIso e).hom := by
  let _ := overFibreAddCommGroup (relativeGroupLawOfBundledCommGrp A)
    (relativeGroupLawOfBundledCommGrp_comm A) j T
  let _ := overFibreAddCommGroup (relativeGroupLawOfBundledCommGrp A')
    (relativeGroupLawOfBundledCommGrp_comm A') b T
  simp only [bundledFibrePointAddEquiv, AddEquiv.trans_apply]
  apply (fibreNativePointAddEquiv A' b T).injective
  rw [AddEquiv.apply_symm_apply]
  apply Additive.ext
  change nativeIsoPointMulEquiv e T ((fibreNativePointAddEquiv A j T x).toMul) =
    (fibreNativePointAddEquiv A' b T _).toMul
  rw [nativeIsoPointMulEquiv_apply, fibreNativePointAddEquiv_toMul]
  exact (fibreNativePointAddEquiv_toMul A' b T _).symm

end
end DotTwoMerel

end Src_DotTwoNativeFibre

section Src_DotTwoNeronPort194

section

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem exists_extension_of_subset_opens
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
      x.1 ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 := by
  obtain ⟨G⟩ := hA.hasGroupLaw
  have : Smooth f := hA.smooth
  have : IsSeparated f := hA.proper.toIsSeparated
  obtain ⟨W, d, hd⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension R G t V
      hVη hVs v
  exact GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension
    R G t V hVη hVs v W d hd

end GoodReductionJacobian.AbelianSchemePropertyBundle
end

section

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace NGlue

theorem specGenericFibreInclusion_base_ne_closedPoint
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] (p : Spec (CommRingCat.of K)) :
    (specGenericFibreInclusion R K).base p ≠ IsLocalRing.closedPoint R := by
  intro h
  let q : PrimeSpectrum K := p
  have hid : ((specGenericFibreInclusion R K).base p).asIdeal = ⊥ := by
    change (PrimeSpectrum.comap (algebraMap R K) q).asIdeal = ⊥
    rw [PrimeSpectrum.comap_asIdeal]
    have hp : q.asIdeal = ⊥ := by
      have : q.asIdeal.IsPrime := q.isPrime
      exact Ideal.eq_bot_of_prime q.asIdeal
    rw [hp, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)
  rw [h] at hid
  have hmax : IsLocalRing.maximalIdeal R = ⊥ := hid
  exact IsDiscreteValuationRing.not_isField R ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr hmax)

end NGlue

theorem genericFibreRestrict_surjective_of_quasiCompact
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t] :
    Function.Surjective (genericFibreRestrict R K f t) := by
  intro uK
  have : IsProper f := hA.proper
  obtain ⟨V, v, hVη, hVs, hcompat⟩ :=
    NeronModelInfra.exists_opens_extension_of_isProper_of_smooth R K f t uK
  obtain ⟨φ, hφ⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_extension_of_subset_opens R hA t V
      hVη hVs v
  refine ⟨φ, ?_⟩
  have hrange : Set.range (pullback.fst t (specGenericFibreInclusion R K)).base ⊆ Set.range
    V.ι.base := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply hVη
    have hc : (pullback.fst t (specGenericFibreInclusion R K) ≫ t).base p =
        (pullback.snd t (specGenericFibreInclusion R K) ≫ specGenericFibreInclusion R K).base p
          := by
      rw [pullback.condition]
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at hc
    rw [hc]
    exact NGlue.specGenericFibreInclusion_base_ne_closedPoint R K _
  let l : pullback t (specGenericFibreInclusion R K) ⟶ (V : Scheme.{u}) :=
    IsOpenImmersion.lift V.ι (pullback.fst t (specGenericFibreInclusion R K)) hrange
  have hl : l ≫ V.ι = pullback.fst t (specGenericFibreInclusion R K) := IsOpenImmersion.lift_fac
    _ _ _
  let n : pullback t (specGenericFibreInclusion R K) ⟶ pullback (V.ι ≫ t)
    (specGenericFibreInclusion R K) :=
    pullback.lift l (pullback.snd t (specGenericFibreInclusion R K)) (by rw [← Category.assoc,
      hl, pullback.condition])
  let m : pullback (V.ι ≫ t) (specGenericFibreInclusion R K) ⟶ pullback t
    (specGenericFibreInclusion R K) :=
    pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K) V.ι
      (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hnm : n ≫ m = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [m, n, Category.assoc, pullback.lift_fst, Category.id_comp,
      pullback.lift_fst_assoc, hl]
    · simp only [m, n, Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  have hmφ : m ≫ (genericFibreRestrict R K f t φ).1 = (genericFibreRestrict R K f (V.ι ≫ t) v).1
    := by
    apply pullback.hom_ext
    · rw [Category.assoc, genericFibreRestrict_coe_comp_fst R K,
      genericFibreRestrict_coe_comp_fst R K, ← hφ]
      simp only [m, pullback.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, genericFibreRestrict_coe_comp_snd R K, genericFibreRestrict_coe_comp_snd]
      simp only [m, pullback.lift_snd, Category.comp_id]
  apply Subtype.ext
  calc (genericFibreRestrict R K f t φ).1
      = (n ≫ m) ≫ (genericFibreRestrict R K f t φ).1 := by rw [hnm, Category.id_comp]
    _ = n ≫ (genericFibreRestrict R K f (V.ι ≫ t) v).1 := by rw [Category.assoc, hmφ]
    _ = (n ≫ m) ≫ uK.1 := by rw [hcompat, Category.assoc]
    _ = uK.1 := by rw [hnm, Category.id_comp]

end GoodReductionJacobian.AbelianSchemePropertyBundle
end

end Src_DotTwoNeronPort194

section Src_DotTwoNeronPort227

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs
namespace OModulePresheaf_cechFinite_of_forall_cechFinite_idealPowQuot

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace G4T

universe u

section Wrappers
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
  [IsSeparated π]
  {F₁ F₂ F₃ : OModulePresheaf π}
theorem cechFinite_of_affSES_mid' (K : V.OrderedAffineCover) (S : AffSES F₁ F₂ F₃) (h₁ :
    F₁.CechFinite K)
    (h₃ : F₃.CechFinite K) : F₂.CechFinite K := OModulePresheaf.cechFinite_of_affSES_mid S K h₁ h₃
theorem cechFinite_of_affSES_right' (K : V.OrderedAffineCover) (S : AffSES F₁ F₂ F₃) (h₁ :
    F₁.CechFinite K)
    (h₂ : F₂.CechFinite K) : F₃.CechFinite K := OModulePresheaf.cechFinite_of_affSES_right S K h₁ h₂
end Wrappers

section ZeroBase

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem cechFinite_zero (K : V.OrderedAffineCover) :
    OModulePresheaf.CechFinite (K := K) (OModulePresheaf.zero π) := by
  have hCF : ∀ q, Subsingleton
      (OModulePresheaf.cochain (OModulePresheaf.zero π) K q) :=
    fun q => ⟨fun a b => funext fun s => Subsingleton.elim _ _⟩
  exact ⟨(haveI := hCF 0; ⟨⟨∅, Subsingleton.elim _ _⟩⟩),
    fun i => (haveI := hCF (i + 1); ⟨⟨∅, Subsingleton.elim _ _⟩⟩)⟩

theorem cechFinite_idealPow_of_forall_subsingleton [IsSeparated π]
    (K : V.OrderedAffineCover) (I : V.IdealSheafData) (F : OModulePresheaf π) (N : ℕ)
    (hN : ∀ (q : ℕ) (s : K.Idx q),
      idealPowSub π I F N (K.inter s) = ⊥) :
    OModulePresheaf.CechFinite (K := K) (idealPow π I F N) := by
  have hCF : ∀ q, Subsingleton
      (OModulePresheaf.cochain (idealPow π I F N) K q) := fun q => by
    refine ⟨fun a b => funext fun s => Subtype.ext ?_⟩
    have hav := (Submodule.mem_bot R).mp (hN q s ▸ (a s).2 :
      (idealPowSub π I F N (K.inter s)).subtype (a s) ∈ ⊥)
    have hbv := (Submodule.mem_bot R).mp (hN q s ▸ (b s).2 :
      (idealPowSub π I F N (K.inter s)).subtype (b s) ∈ ⊥)
    exact hav.trans hbv.symm
  exact ⟨(haveI := hCF 0; ⟨⟨∅, Subsingleton.elim _ _⟩⟩),
    fun i => (haveI := hCF (i + 1); ⟨⟨∅, Subsingleton.elim _ _⟩⟩)⟩

theorem exists_cechFinite_idealPow [IsSeparated π] [IsLocallyNoetherian V]
    (K : V.OrderedAffineCover) (Y : Closeds V) (F : OModulePresheaf π)
    (hFc : OModulePresheaf.IsCoherent F) (hFq : OModulePresheaf.IsQuasicoherent F)
    (hFs : OModulePresheaf.SupportedIn F Y) :
    ∃ N, OModulePresheaf.CechFinite (K := K)
      (idealPow π (Scheme.IdealSheafData.vanishingIdeal Y) F N) := by
  let T : Type u := Σ q : Fin (Fintype.card K.ι), K.Idx q
  have : Fintype T := inferInstance
  choose Nqs hNqs using fun t : T => OModulePresheaf.exists_idealPowSub_eq_bot π Y F hFc hFq hFs
    ⟨K.inter t.2, K.isAffineOpen_inter π t.2⟩
  refine ⟨Finset.univ.sup Nqs,
    cechFinite_idealPow_of_forall_subsingleton π K _ F _ fun q s => ?_⟩
  rcases lt_or_ge q (Fintype.card K.ι) with hq | hq
  · exact le_bot_iff.mp
      ((hNqs ⟨⟨q, hq⟩, s⟩).symm ▸ idealPowSub_antitone π _ F
        (Finset.le_sup (Finset.mem_univ (⟨⟨q, hq⟩, s⟩ : T))) _)
  · have hcard := Fintype.card_le_of_injective s.1 s.2.injective
    rw [Fintype.card_fin] at hcard; omega

theorem cechFinite_of_forall_cechFinite_idealPowQuot [IsNoetherianRing R] [IsSeparated π]
    [IsLocallyNoetherian V] (K : V.OrderedAffineCover) (Y : Closeds V) (F : OModulePresheaf π)
    (hFc : OModulePresheaf.IsCoherent F) (hFq : OModulePresheaf.IsQuasicoherent F)
    (hFs : OModulePresheaf.SupportedIn F Y)
    (hStep : ∀ k, OModulePresheaf.CechFinite (K := K)
      (idealPowQuot π (Scheme.IdealSheafData.vanishingIdeal Y) F k)) :
    OModulePresheaf.CechFinite (K := K) F := by
  set I := Scheme.IdealSheafData.vanishingIdeal Y
  obtain ⟨N, hN⟩ := exists_cechFinite_idealPow π K Y F hFc hFq hFs
  have hSmul : ∀ j, OModulePresheaf.CechFinite (K := K)
      (idealPow π I F (N - j)) := fun j => by
    induction j with
    | zero => simpa using hN
    | succ j ih =>
      rcases Nat.lt_or_ge j N with hj | hj
      · have heq : N - j = (N - (j + 1)) + 1 := by omega
        exact cechFinite_of_affSES_mid' K
          (idealPowSES π I F (N - (j + 1))) (heq ▸ ih) (hStep _)
      · rw [Nat.sub_eq_zero_of_le (Nat.le_succ_of_le hj)]
        rw [Nat.sub_eq_zero_of_le hj] at ih; exact ih
  exact cechFinite_of_affSES_right' K
    (idealPowZeroSES π I F)
    (cechFinite_zero π K) (by simpa using hSmul N)

end ZeroBase

end AlgebraicGeometry.OModulePresheaf.G4T

end

universe u

end OModulePresheaf_cechFinite_of_forall_cechFinite_idealPowQuot
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_forall_cechFinite_idealPowQuot
open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite
universe u
open AlgebraicCurves.Cohomology.Cech.Proofs in
open AlgebraicGeometry
  OModulePresheaf_cechFinite_of_forall_cechFinite_idealPowQuot.AlgebraicGeometry in
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_of_forall_cechFinite_idealPowQuot {R :
    Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated
    π] [IsLocallyNoetherian V] (K : V.OrderedAffineCover) (Y : TopologicalSpace.Closeds V) (F :
    OModulePresheaf π) (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent) (hFs : F.SupportedIn Y)
    (hStep : ∀ k, (OModulePresheaf.idealPowQuot π (Scheme.IdealSheafData.vanishingIdeal Y) F
    k).CechFinite K) : F.CechFinite K :=
  AlgebraicGeometry.OModulePresheaf.G4T.cechFinite_of_forall_cechFinite_idealPowQuot π K Y F hFc
    hFq hFs hStep
end
end ProofImplementation

end Src_DotTwoNeronPort227

section Src_DotTwoNeronPort230

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_isQuasicoherent_idealPowQuot

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace G4T

universe u

section Closure

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem isQuasicoherent_idealPow (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
    (hFq : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.IsQuasicoherent (idealPow π I F k) :=
  AlgebraicGeometry.OModulePresheaf.isQuasicoherent_idealPow π I F k hFq

theorem isQuasicoherent_idealPowQuot (I : V.IdealSheafData) (F : OModulePresheaf π) (k : ℕ)
    (hFq : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.IsQuasicoherent (idealPowQuot π I F k) := fun U f => by
  let := (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).toModule; have := F.isScalarTower U.1
  have hk := isQuasicoherent_idealPow π I F k hFq U f
  have hk1 := isQuasicoherent_idealPow π I F (k + 1) hFq U f
  set Df : V.affineOpens := ⟨V.basicOpen f, U.2.basicOpen f⟩
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨x', rfl⟩ := (idealPowSES π I F k).surjective Df x
    obtain ⟨n, y', hy'⟩ := hk.1 x'
    refine ⟨n, (idealPowSES π I F k).proj.app U y', ?_⟩
    rw [← LinearMap.comp_apply,
      ← (idealPowSES π I F k).proj.naturality (U := Df) (U' := U)
        (show Df.1 ≤ U.1 from V.basicOpen_le f),
      LinearMap.comp_apply, hy', (idealPowSES π I F k).proj.app_smul]
  · obtain ⟨y', rfl⟩ := (idealPowSES π I F k).surjective U y
    have hcomp0 : ((idealPowSES π I F k).proj.app U).comp
        ((idealPowSES π I F k).inc.app U) = 0 :=
      LinearMap.range_le_ker_iff.mp ((idealPowSES π I F k).exact U).le
    have hy' : (idealPow π I F k).res (V.basicOpen_le f) y'
        ∈ idealPowSuccSub π I F k Df.1 := by
      have hnat := (idealPowSES π I F k).proj.naturality (U := Df) (U' := U)
        (show Df.1 ≤ U.1 from V.basicOpen_le f)
      have hmk0 : (idealPowSuccSub π I F k Df.1).mkQ
          ((idealPow π I F k).res (V.basicOpen_le f) y') = 0 :=
        (LinearMap.congr_fun hnat y').trans (by rw [LinearMap.comp_apply]; exact hy)
      exact (Submodule.Quotient.mk_eq_zero _).mp hmk0
    obtain ⟨n, z, hz⟩ := hk1.1
      ⟨(idealPowSub π I F k Df.1).subtype
        ((idealPow π I F k).res (V.basicOpen_le f) y'), hy'⟩
    have hdiff : (idealPow π I F k).res (V.basicOpen_le f)
          ((idealPowSES π I F k).inc.app U z - f ^ n • y') = 0 := by
      rw [map_sub, (idealPow π I F k).res_smul]
      refine Subtype.ext (sub_eq_zero_of_eq ?_)
      have hnat := (idealPowSES π I F k).inc.naturality (U := Df) (U' := U)
        (show Df.1 ≤ U.1 from V.basicOpen_le f)
      calc (idealPowSub π I F k Df.1).subtype
              ((idealPow π I F k).res _
                ((idealPowSES π I F k).inc.app U z))
          = (idealPowSub π I F k Df.1).subtype
              ((idealPowSES π I F k).inc.app Df
                ((idealPow π I F (k + 1)).res _ z)) :=
            congrArg _ (LinearMap.congr_fun hnat.symm z)
        _ = (idealPowSub π I F (k + 1) Df.1).subtype
              ((idealPow π I F (k + 1)).res _ z) := rfl
        _ = _ := (congrArg _ hz).trans rfl
    obtain ⟨m, hm⟩ := hk.2 _ hdiff
    refine ⟨m + n, ?_⟩
    have hkey : (f ^ (m + n) : Γ(V, U.1)) • y'
        = (idealPowSES π I F k).inc.app U (f ^ m • z)
          - f ^ m • ((idealPowSES π I F k).inc.app U z - f ^ n • y') := by
      rw [smul_sub, (idealPowSES π I F k).inc.app_smul, sub_sub_cancel,
        ← mul_smul, ← pow_add]
    rw [← (idealPowSES π I F k).proj.app_smul, hkey, map_sub,
      ← LinearMap.comp_apply, hcomp0, LinearMap.zero_apply, zero_sub, neg_eq_zero, hm,
      map_zero]

end Closure

end AlgebraicGeometry.OModulePresheaf.G4T

end

universe u

end OModulePresheaf_isQuasicoherent_idealPowQuot
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_isQuasicoherent_idealPowQuot
open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite
universe u
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry OModulePresheaf_isQuasicoherent_idealPowQuot.AlgebraicGeometry in
theorem AlgebraicGeometry.OModulePresheaf.isQuasicoherent_idealPowQuot {R : Type u}
    [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (I : V.IdealSheafData) (F :
    OModulePresheaf π) (k : ℕ) (hFq : F.IsQuasicoherent) : (OModulePresheaf.idealPowQuot π I F
    k).IsQuasicoherent :=
  AlgebraicGeometry.OModulePresheaf.G4T.isQuasicoherent_idealPowQuot π I F k hFq
end
end ProofImplementation

end Src_DotTwoNeronPort230

section Src_DotTwoNeronPort258

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_rows_exact

universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace Leray
open Leray

section Aux

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

theorem res_self' {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) : (V.presheaf.map (homOfLE h).op).hom x
    = x := by
  rw [show (homOfLE h : O ⟶ O) = 𝟙 O from rfl, op_id, V.presheaf.map_id]; rfl

theorem unit_d_apply' (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover) (i : ℕ)
    (f : (OModulePresheaf.unit π).cochain K i) (s : K.Idx (i + 1)) :
    ((OModulePresheaf.unit π).d K i f s : Γ(V, K.inter s))
      = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V.presheaf.map (homOfLE (K.inter_le_inter_face s j)).op).hom (f (K.face s j)) := by
  rw [← Scheme.OrderedAffineCover.d_toCoverOf]
  exact Scheme.OrderedAffineCoverOf.d_apply π K.toCoverOf i f s

end Aux

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

theorem pullOpen_d_apply' (W : V'.Opens) (a : ℕ) (f : (pullOpen p πZ W).cochain K a) (σ : K.Idx (a
    + 1)) :
    ((pullOpen p πZ W).d K a f σ : Γ(V', W ⊓ (Opens.map p.base).obj (K.inter σ)))
      = ∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V'.presheaf.map (homOfLE (inf_le_inf_left W
            ((Opens.map p.base).monotone (K.inter_le_inter_face σ j)))).op).hom (f (K.face σ j))
              := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  simp only [OModulePresheaf.d, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

section Rows

variable [IsSeparated πZ] [IsSeparated (p ≫ πZ)]

def rowC_equiv {b : ℕ} (τ : K'.Idx b) (a : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (pullOpen p πZ (K'.inter τ)).cochain K a ≃ₗ[R] (rowCoverOf p πZ K K' τ).cochain a :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun f σ => (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ σ).le).op).hom (f σ)
    invFun := fun g σ => (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ σ).ge).op).hom (g
      σ)
    left_inv := fun f => funext fun σ => by
      change (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (f σ)) = f σ
      erw [Scheme.TwoAffineOpenCover.res_res]; exact res_self' _ _
    right_inv := fun g => funext fun σ => by
      change (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (g σ)) = g σ
      erw [Scheme.TwoAffineOpenCover.res_res]; exact res_self' _ _
    map_add' := fun _ _ => funext fun σ => map_add _ _ _
    map_smul' := fun r f => funext fun σ =>
      (Scheme.OrderedAffineCoverOf.res (p ≫ πZ) (inter_rowCoverOf p πZ K K' τ σ).le).map_smul r (f
        σ) }

theorem rowC_equiv_apply {b : ℕ} (τ : K'.Idx b) (a : ℕ) (f) (σ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    rowC_equiv p πZ K K' τ a f σ = (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ
      σ).le).op).hom (f σ) :=
  rfl

theorem rowC_comm {b : ℕ} (τ : K'.Idx b) (a : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    ∀ f, rowC_equiv p πZ K K' τ (a + 1) ((pullOpen p πZ (K'.inter τ)).d K a f)
      = (rowCoverOf p πZ K K' τ).d (p ≫ πZ) a (rowC_equiv p πZ K K' τ a f) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro f; funext σ
  erw [rowC_equiv_apply, pullOpen_d_apply', Scheme.OrderedAffineCoverOf.d_apply]
  refine (map_sum ((V'.presheaf.map _).hom) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  change (V'.presheaf.map _).hom (((-1 : ℤ) ^ (j : ℕ)) • (V'.presheaf.map _).hom (f (K.face σ j)))
    = ((-1 : ℤ) ^ (j : ℕ)) • (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (f (K.face σ j)))
  erw [map_zsmul, Scheme.TwoAffineOpenCover.res_res]
  exact (congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·) (Scheme.TwoAffineOpenCover.res_res _ _ _)).symm

theorem ker_dH_succ_le_range_dH (a b : ℕ) :
    LinearMap.ker ((LerayDblCpx p πZ K K').dH (a + 1) b) ≤ LinearMap.range ((LerayDblCpx p πZ K
      K').dH a b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro c hc
  have hcτ : ∀ τ, rowC_equiv p πZ K K' τ (a + 1) (biC_uncurry' p πZ K K' (a + 1) b c τ)
      ∈ LinearMap.range ((rowCoverOf p πZ K K' τ).d (p ≫ πZ) a) := fun τ =>
    Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen (p ≫ πZ) _
      (Scheme.OrderedAffineCover.isAffineOpen_inter (p ≫ πZ) K' τ) a
      (LinearMap.mem_ker.mpr <|
        (rowC_comm p πZ K K' τ (a + 1) _).symm.trans <|
          (congrArg _ ((dH_uncurry p πZ K K' (a + 1) b c τ).symm.trans
            ((congrFun (congrArg _ (LinearMap.mem_ker.mp hc)) τ).trans
              (congrFun (map_zero _) τ)))).trans (map_zero _))
  choose g hg using hcτ
  refine ⟨(biC_uncurry' p πZ K K' a b).symm fun τ => (rowC_equiv p πZ K K' τ a).symm (g τ),
    (biC_uncurry' p πZ K K' (a + 1) b).injective (funext fun τ =>
      (dH_uncurry p πZ K K' a b _ τ).trans ((rowC_equiv p πZ K K' τ (a + 1)).injective ?_))⟩
  have hsimp : biC_uncurry' p πZ K K' a b
      ((biC_uncurry' p πZ K K' a b).symm fun τ' => (rowC_equiv p πZ K K' τ' a).symm (g τ')) τ
      = (rowC_equiv p πZ K K' τ a).symm (g τ) :=
    congrFun ((biC_uncurry' p πZ K K' a b).apply_symm_apply _) τ
  rw [rowC_comm, hsimp, LinearEquiv.apply_symm_apply]
  exact hg τ

theorem ker_dH_zero_eq_range_biAug (b : ℕ) :
    LinearMap.ker ((LerayDblCpx p πZ K K').dH 0 b) = LinearMap.range (biAug p πZ K K' b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  have hbridge : ∀ (τ : K'.Idx b) (y : Γ(V', K'.inter τ)),
      rowC_equiv p πZ K K' τ 0 (fun σ =>
          (V'.presheaf.map (homOfLE (inf_le_left : biOpen p K K' 0 b σ τ ≤ K'.inter τ)).op).hom y)
        = (rowCoverOf p πZ K K' τ).aug (p ≫ πZ) y :=
    fun τ y => funext fun σ => by
      change (V'.presheaf.map _).hom ((V'.presheaf.map _).hom y) = (V'.presheaf.map _).hom y
      rw [Scheme.TwoAffineOpenCover.res_res]
  refine le_antisymm (fun c hc => ?_) (fun _ ⟨y, hy⟩ => hy ▸ LinearMap.mem_ker.mpr ?_)
  · choose y hy using fun τ => ((Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug (p ≫ πZ)
        (rowCoverOf p πZ K K' τ)).le
      (LinearMap.mem_ker.mpr <|
        (rowC_comm p πZ K K' τ 0 _).symm.trans <|
          (congrArg _ ((dH_uncurry p πZ K K' 0 b c τ).symm.trans
            ((congrFun (congrArg _ (LinearMap.mem_ker.mp hc)) τ).trans
              (congrFun (map_zero _) τ)))).trans (map_zero _)))
    refine ⟨y, funext fun ⟨σ, τ⟩ => ?_⟩
    have hkey := congrArg (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ σ).ge).op).hom
      (congrFun (hy τ) σ)
    erw [Scheme.OrderedAffineCoverOf.aug_apply, rowC_equiv_apply, Scheme.TwoAffineOpenCover.res_res,
      Scheme.TwoAffineOpenCover.res_res] at hkey
    exact hkey.trans (res_self' _ _)
  · refine (biC_uncurry' p πZ K K' 1 b).injective (funext fun τ => ?_)
    refine (dH_uncurry p πZ K K' 0 b _ τ).trans
      (((rowC_equiv p πZ K K' τ 1).injective ?_).trans (congrFun (map_zero (biC_uncurry' p πZ K K'
        1 b)) τ).symm)
    refine (rowC_comm p πZ K K' τ 0 _).trans
      ((congrArg _ (hbridge τ (y τ))).trans ((LinearMap.mem_ker.mp
        ((Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug (p ≫ πZ) _).ge ⟨y τ, rfl⟩)).trans
        (map_zero (rowC_equiv p πZ K K' τ 1)).symm))

theorem biAug_injective (b : ℕ) : Function.Injective (biAug p πZ K K' b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro y₁ y₂ hy
  refine funext fun τ => Scheme.OrderedAffineCoverOf.aug_injective (p ≫ πZ) (rowCoverOf p πZ K K'
    τ) (funext fun σ => ?_)
  have key := congrArg (V'.presheaf.map (homOfLE (inter_rowCoverOf p πZ K K' τ σ).le).op).hom
    (congrFun hy (σ, τ))
  erw [biAug_apply, biAug_apply, Scheme.TwoAffineOpenCover.res_res,
    Scheme.TwoAffineOpenCover.res_res] at key
  exact key

end Rows

end AlgebraicGeometry.OModulePresheaf.Leray

end

end OModulePresheaf_Leray_rows_exact
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_rows_exact
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry.OModulePresheaf.Leray
  OModulePresheaf_Leray_rows_exact.AlgebraicGeometry.OModulePresheaf.Leray in
theorem AlgebraicGeometry.OModulePresheaf.Leray.rows_exact
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    [IsSeparated πZ] [IsSeparated (p ≫ πZ)] (K : Z.OrderedAffineCover) (K' :
      V'.OrderedAffineCover) :
    (∀ a b : ℕ, LinearMap.ker ((OModulePresheaf.Leray.LerayDblCpx p πZ K K').dH (a + 1) b)
        ≤ LinearMap.range ((OModulePresheaf.Leray.LerayDblCpx p πZ K K').dH a b)) ∧
      (∀ b : ℕ, LinearMap.ker ((OModulePresheaf.Leray.LerayDblCpx p πZ K K').dH 0 b)
        = LinearMap.range (OModulePresheaf.Leray.biAug p πZ K K' b)) ∧
      ∀ b : ℕ, Function.Injective (OModulePresheaf.Leray.biAug p πZ K K' b) :=
  ⟨ker_dH_succ_le_range_dH p πZ K K', ker_dH_zero_eq_range_biAug p πZ K K', biAug_injective p πZ K
    K'⟩
end
end ProofImplementation

end Src_DotTwoNeronPort258

section Src_DotTwoNeronPort259

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_dV_comp_biAug

universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace Leray
open Leray

section Aux

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

theorem res_self' {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) : (V.presheaf.map (homOfLE h).op).hom x
    = x := by
  rw [show (homOfLE h : O ⟶ O) = 𝟙 O from rfl, op_id, V.presheaf.map_id]; rfl

theorem unit_d_apply' (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover) (i : ℕ)
    (f : (OModulePresheaf.unit π).cochain K i) (s : K.Idx (i + 1)) :
    ((OModulePresheaf.unit π).d K i f s : Γ(V, K.inter s))
      = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V.presheaf.map (homOfLE (K.inter_le_inter_face s j)).op).hom (f (K.face s j)) := by
  rw [← Scheme.OrderedAffineCover.d_toCoverOf]
  exact Scheme.OrderedAffineCoverOf.d_apply π K.toCoverOf i f s

end Aux

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

theorem pullOpen_d_apply' (W : V'.Opens) (a : ℕ) (f : (pullOpen p πZ W).cochain K a) (σ : K.Idx (a
    + 1)) :
    ((pullOpen p πZ W).d K a f σ : Γ(V', W ⊓ (Opens.map p.base).obj (K.inter σ)))
      = ∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V'.presheaf.map (homOfLE (inf_le_inf_left W
            ((Opens.map p.base).monotone (K.inter_le_inter_face σ j)))).op).hom (f (K.face σ j))
              := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  simp only [OModulePresheaf.d, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem dV_comp_biAug' (b : ℕ) :
    (LerayDblCpx p πZ K K').dV 0 b ∘ₗ biAug p πZ K K' b
      = biAug p πZ K K' (b + 1) ∘ₗ (OModulePresheaf.unit (p ≫ πZ)).d K' b := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine LinearMap.ext fun y => funext fun στ => ?_
  change dV p πZ K K' 0 b (biAug p πZ K K' b y) στ
    = (V'.presheaf.map (homOfLE (inf_le_left : biOpen p K K' 0 (b + 1) στ.1 στ.2 ≤ K'.inter
      στ.2)).op).hom
        ((OModulePresheaf.unit (p ≫ πZ)).d K' b y στ.2)
  rw [dV_apply', unit_d_apply', map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [biAug_apply, map_zsmul, Scheme.TwoAffineOpenCover.res_res, Scheme.TwoAffineOpenCover.res_res]

end AlgebraicGeometry.OModulePresheaf.Leray

end

end OModulePresheaf_Leray_dV_comp_biAug
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_dV_comp_biAug
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry.OModulePresheaf.Leray
  OModulePresheaf_Leray_dV_comp_biAug.AlgebraicGeometry.OModulePresheaf.Leray in
theorem AlgebraicGeometry.OModulePresheaf.Leray.dV_comp_biAug
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover) (b : ℕ) :
    (OModulePresheaf.Leray.LerayDblCpx p πZ K K').dV 0 b ∘ₗ OModulePresheaf.Leray.biAug p πZ K K' b
      = OModulePresheaf.Leray.biAug p πZ K K' (b + 1) ∘ₗ (OModulePresheaf.unit (p ≫ πZ)).d K' b :=
  dV_comp_biAug' p πZ K K' b
end
end ProofImplementation

end Src_DotTwoNeronPort259

section Src_DotTwoNeronPort266

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs
namespace OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen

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
open OModulePresheaf
namespace Leray
open Leray
namespace CoverMatch

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}

theorem res_res {O₁ O₂ O₃ : V'.Opens} (h₂₁ : O₂ ≤ O₁) (h₃₂ : O₃ ≤ O₂) (x : Γ(V', O₁)) :
    (V'.presheaf.map (homOfLE h₃₂).op).hom ((V'.presheaf.map (homOfLE h₂₁).op).hom x)
      = (V'.presheaf.map (homOfLE (h₃₂.trans h₂₁)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem res_self {O : V'.Opens} (h : O ≤ O) (x : Γ(V', O)) :
    (V'.presheaf.map (homOfLE h).op).hom x = x := by
  rw [Subsingleton.elim (homOfLE h).op (𝟙 (op O)), V'.presheaf.map_id]
  rfl

variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ]
variable (K' : Scheme.OrderedAffineCover V') {U : Z.Opens} (hU : IsAffineOpen U)

def cochainEquiv (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAltC p πZ K' U b ≃ₗ[R] (restrictToPreimage p πZ K' hU).cochain b :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun f τ => (V'.presheaf.map
      (homOfLE (inter_restrictToPreimage p πZ K' hU τ).le).op).hom (f τ)
    invFun := fun g τ => (V'.presheaf.map
      (homOfLE (inter_restrictToPreimage p πZ K' hU τ).ge).op).hom (g τ)
    left_inv := fun f => funext fun τ => by
      change (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (f τ)) = f τ
      erw [res_res, res_self]
    right_inv := fun g => funext fun τ => by
      change (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (g τ)) = g τ
      erw [res_res, res_self]
    map_add' := fun _ _ => funext fun τ => map_add _ _ _
    map_smul' := fun r f => funext fun τ =>
      (Scheme.OrderedAffineCoverOf.res (p ≫ πZ)
        (inter_restrictToPreimage p πZ K' hU τ).le).map_smul r (f τ) }

theorem cochainEquiv_apply (b : ℕ) (f : relAltC p πZ K' U b) (τ : (restrictToPreimage p πZ K'
    hU).Idx b) :
    cochainEquiv p πZ K' hU b f τ
      = (V'.presheaf.map (homOfLE (inter_restrictToPreimage p πZ K' hU τ).le).op).hom (f τ) :=
  rfl

theorem cochainEquiv_relAltd (b : ℕ) (f : relAltC p πZ K' U b) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    cochainEquiv p πZ K' hU (b + 1) (relAltd p πZ K' U b f)
      = (restrictToPreimage p πZ K' hU).d (p ≫ πZ) b (cochainEquiv p πZ K' hU b f) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  funext τ
  erw [cochainEquiv_apply, relAltd_apply', Scheme.OrderedAffineCoverOf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul, cochainEquiv_apply, res_res, res_res]
  rfl

def kerEquiv (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    LinearMap.ker (relAltd p πZ K' U b)
      ≃ₗ[R] LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearEquiv.ofLinearMap
    ((cochainEquiv p πZ K' hU b).toLinearMap.restrict fun x hx =>
      LinearMap.mem_ker.mpr
        (((cochainEquiv_relAltd p πZ K' hU b x).symm.trans
          (congrArg (cochainEquiv p πZ K' hU (b + 1)) (LinearMap.mem_ker.mp hx))).trans
          (map_zero _)))
    ((cochainEquiv p πZ K' hU b).symm.toLinearMap.restrict fun y hy =>
      LinearMap.mem_ker.mpr ((cochainEquiv p πZ K' hU (b + 1)).injective
        ((cochainEquiv_relAltd p πZ K' hU b _).trans
          (((congrArg ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b)
              ((cochainEquiv p πZ K' hU b).apply_symm_apply y)).trans
            (LinearMap.mem_ker.mp hy)).trans (map_zero _).symm))))
    (LinearMap.ext fun y => Subtype.ext
      ((cochainEquiv p πZ K' hU b).apply_symm_apply y.1))
    (LinearMap.ext fun x => Subtype.ext
      ((cochainEquiv p πZ K' hU b).symm_apply_apply x.1))

theorem kerEquiv_apply_coe (b : ℕ)
    (x : letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ); ↥(LinearMap.ker (relAltd p
      πZ K' U b))) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    ((kerEquiv p πZ K' hU b x : LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b))
        : (restrictToPreimage p πZ K' hU).cochain b)
      = cochainEquiv p πZ K' hU b x.1 :=
  rfl

theorem kerEquiv_symm_apply_coe (b : ℕ)
    (y : letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
      ↥(LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b))) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (((kerEquiv p πZ K' hU b).symm y : LinearMap.ker (relAltd p πZ K' U b)) : relAltC p πZ K' U b)
      = (cochainEquiv p πZ K' hU b).symm y.1 :=
  rfl

def H0Equiv :
    (relHPresheaf p πZ K' 0).obj U ≃ₗ[R] (restrictToPreimage p πZ K' hU).H0 (p ≫ πZ) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  (Submodule.quotEquivOfEqBot (relAltHB p πZ K' U 0) rfl).trans (kerEquiv p πZ K' hU 0)

theorem relAltHB_map_kerEquiv (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (relAltHB p πZ K' U (b + 1)).map (kerEquiv p πZ K' hU (b + 1)).toLinearMap
      = (LinearMap.range ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b)).comap
          (LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) (b + 1))).subtype := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ?_) ?_
  · rintro x ⟨y, hy⟩
    exact ⟨cochainEquiv p πZ K' hU b y,
      (cochainEquiv_relAltd p πZ K' hU b y).symm.trans (congrArg (cochainEquiv p πZ K' hU (b + 1))
        hy)⟩
  · rintro y ⟨g, hg⟩
    refine ⟨(kerEquiv p πZ K' hU (b + 1)).symm y, ⟨(cochainEquiv p πZ K' hU b).symm g, ?_⟩,
      (kerEquiv p πZ K' hU (b + 1)).apply_symm_apply y⟩
    change _ = (cochainEquiv p πZ K' hU (b + 1)).symm y.1
    apply (cochainEquiv p πZ K' hU (b + 1)).injective
    rw [cochainEquiv_relAltd, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hg

def HSuccEquiv (b : ℕ) :
    (relHPresheaf p πZ K' (b + 1)).obj U ≃ₗ[R] (restrictToPreimage p πZ K' hU).HSucc (p ≫ πZ) b :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  Submodule.Quotient.equiv (relAltHB p πZ K' U (b + 1))
    ((LinearMap.range ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b)).comap
      (LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) (b + 1))).subtype)
    (kerEquiv p πZ K' hU (b + 1)) (relAltHB_map_kerEquiv p πZ K' hU b)

end AlgebraicGeometry.OModulePresheaf.Leray.CoverMatch

end

end

end OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen.AlgebraicGeometry.OModulePresheaf
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open AlgebraicGeometry.OModulePresheaf.Leray Leray in
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen in
theorem AlgebraicGeometry.OModulePresheaf.Leray.nonempty_relHPresheaf_obj_equiv_of_isAffineOpen
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
      [IsSeparated πZ]
    (K' : V'.OrderedAffineCover) {U : Z.Opens} (hU : IsAffineOpen U) :
    Nonempty ((OModulePresheaf.Leray.relHPresheaf p πZ K' 0).obj U
        ≃ₗ[R] (OModulePresheaf.Leray.restrictToPreimage p πZ K' hU).H0 (p ≫ πZ)) ∧
      ∀ b : ℕ, Nonempty ((OModulePresheaf.Leray.relHPresheaf p πZ K' (b + 1)).obj U
        ≃ₗ[R] (OModulePresheaf.Leray.restrictToPreimage p πZ K' hU).HSucc (p ≫ πZ) b) :=
  ⟨⟨CoverMatch.H0Equiv p πZ K' hU⟩, fun b => ⟨CoverMatch.HSuccEquiv p πZ K' hU b⟩⟩
end
end ProofImplementation

end Src_DotTwoNeronPort266

section Src_DotTwoProperUnits

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open PowerSeries

namespace DotTwoMerel
universe u
noncomputable section

theorem powerSeries_spec_constant_residue {k : Type u} [Field k] :
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : k⟦X⟧ →+* k)) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* k⟦X⟧)) =
      𝟙 (Spec (CommRingCat.of k)) := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1

theorem powerSeries_spec_rescale_constant {k : Type u} [Field k] (c : kˣ) :
    Spec.map (CommRingCat.ofHom (rescaleEquiv c).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* k⟦X⟧)) =
      Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* k⟦X⟧)) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact rescaleEquiv_C c a

theorem powerSeries_spec_rescale_residue {k : Type u} [Field k] (c : kˣ) :
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : k⟦X⟧ →+* k)) ≫
      Spec.map (CommRingCat.ofHom (rescaleEquiv c).toRingHom) =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : k⟦X⟧ →+* k)) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact rescaleEquiv_constantCoeff c a

theorem powerSeries_spec_fraction_rescale {k : Type u} [Field k] (c : kˣ) :
    Spec.map (CommRingCat.ofHom (fractionRescaleEquiv c).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k⟦X⟧ (FractionRing k⟦X⟧))) =
    Spec.map (CommRingCat.ofHom (algebraMap k⟦X⟧ (FractionRing k⟦X⟧))) ≫
      Spec.map (CommRingCat.ofHom (rescaleEquiv c).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact fractionRescaleEquiv_algebraMap c

def powerSeries_genericBase (k : Type u) [Field k] :
    Spec (CommRingCat.of (FractionRing k⟦X⟧)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k⟦X⟧ (FractionRing k⟦X⟧))) ≫
    Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* k⟦X⟧))

theorem powerSeries_spec_fraction_rescale_base {k : Type u} [Field k] (c : kˣ) :
    Spec.map (CommRingCat.ofHom (fractionRescaleEquiv c).toRingHom) ≫
        powerSeries_genericBase k = powerSeries_genericBase k := by
  unfold powerSeries_genericBase
  rw [← Category.assoc, powerSeries_spec_fraction_rescale, Category.assoc,
    powerSeries_spec_rescale_constant]

theorem proper_units_point_eq_one_of_naturality
    {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} [IsProper f]
    (G : RelativeGroupLaw k f)
    (u₀ : let _ := G.pointGroup (𝟙 (Spec (CommRingCat.of k)))
      kˣ →* SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (uη : let _ := G.pointGroup (powerSeries_genericBase k)
      (FractionRing k⟦X⟧)ˣ →* SchemeHomOver (powerSeries_genericBase k) f)
    (c : kˣ)
    (hconst :
      uη (Units.map (algebraMap k (FractionRing k⟦X⟧)).toMonoidHom c) =
      GoodReductionJacobian.schemeHomOverComp (powerSeries_genericBase k)
        (Category.comp_id _) (u₀ c))
    (hrescale :
      uη (Units.map (fractionRescaleEquiv c).toRingHom.toMonoidHom (genericParameterUnit k)) =
      GoodReductionJacobian.schemeHomOverComp _
        (powerSeries_spec_fraction_rescale_base c) (uη (genericParameterUnit k))) :
    u₀ c = G.one (𝟙 _) := by
  let t := Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* k⟦X⟧))
  let r := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : k⟦X⟧ →+* k))
  let s := Spec.map (CommRingCat.ofHom (rescaleEquiv c).toRingHom)
  let v := Spec.map (CommRingCat.ofHom (fractionRescaleEquiv c).toRingHom)
  refine proper_point_eq_one_of_valuative_scaling G t r powerSeries_spec_constant_residue
    s (powerSeries_spec_rescale_constant c) (powerSeries_spec_rescale_residue c)
    v (powerSeries_spec_fraction_rescale c) (u₀ c)
    (uη (genericParameterUnit k)) ?_
  let _ := G.pointGroup (powerSeries_genericBase k)
  change GoodReductionJacobian.schemeHomOverComp (powerSeries_genericBase k)
      (Category.comp_id _) (u₀ c) * uη (genericParameterUnit k) =
    GoodReductionJacobian.schemeHomOverComp v
      (powerSeries_spec_fraction_rescale_base c) (uη (genericParameterUnit k))
  rw [← hconst, ← map_mul, ← fractionRescaleEquiv_parameter]
  exact hrescale

theorem powerSeries_genericBase_eq_algebraMap {k : Type u} [Field k] :
    powerSeries_genericBase k =
      Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing k⟦X⟧))) := by
  unfold powerSeries_genericBase
  rw [← Spec.map_comp]
  congr 1

theorem proper_units_family_base_point_eq_one
    {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} [IsProper f]
    (G : RelativeGroupLaw k f)
    (F : ∀ (A : Type u) [CommRing A] (t : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k)),
      let _ := G.pointGroup t
      Aˣ →* SchemeHomOver t f)
    (hnat : ∀ {A B : Type u} [CommRing A] [CommRing B]
      {t : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k)}
      {s : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)}
      (a : A →+* B) (ha : Spec.map (CommRingCat.ofHom a) ≫ t = s) (u : Aˣ),
      F B s (Units.map a.toMonoidHom u) =
        GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom a)) ha (F A t u))
    (c : kˣ) :
    F k (𝟙 _) c = G.one (𝟙 _) := by
  refine proper_units_point_eq_one_of_naturality G (F k (𝟙 _))
    (F (FractionRing k⟦X⟧) (powerSeries_genericBase k)) c ?_ ?_
  · have hb : Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing k⟦X⟧))) ≫
        𝟙 (Spec (CommRingCat.of k)) = powerSeries_genericBase k :=
      (Category.comp_id _).trans powerSeries_genericBase_eq_algebraMap.symm
    have h := hnat (algebraMap k (FractionRing k⟦X⟧)) hb c
    refine h.trans (Subtype.ext ?_)
    change Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing k⟦X⟧))) ≫ (F k (𝟙 _) c).1 =
      powerSeries_genericBase k ≫ (F k (𝟙 _) c).1
    rw [powerSeries_genericBase_eq_algebraMap]
  · exact hnat (fractionRescaleEquiv c).toRingHom
      (powerSeries_spec_fraction_rescale_base c) (genericParameterUnit k)

end
end DotTwoMerel

end Src_DotTwoProperUnits
