import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.Tactic.Algebraize
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M018
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M039
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M048
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M061
import Conjectures.Erdos.MerelMaximalWeil.M071
import Conjectures.Erdos.MerelMaximalWeil.M072
import Conjectures.Erdos.MerelMaximalWeil.M078
import Conjectures.Erdos.MerelMaximalWeil.M079
import Conjectures.Erdos.MerelMaximalWeil.M083
import Conjectures.Erdos.MerelMaximalWeil.M084

section Src_DotTwoGoodPropertyDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

namespace DotTwoMerel
universe u

theorem goodMorphism_smooth_proper_descend_fpqc
    {X S T : Scheme.{u}} (f : X ⟶ S) (q : T ⟶ S)
    [Surjective q] [Flat q] [QuasiCompact q]
    [Smooth (pullback.snd f q)] [IsProper (pullback.snd f q)] :
    Smooth f ∧ IsProper f := by
  let P : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hq : P q := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hs : Smooth f :=
    of_pullback_snd_of_descendsAlong (P := @Smooth) (Q := P) hq inferInstance
  have hc : UniversallyClosed f :=
    of_pullback_snd_of_descendsAlong (P := @UniversallyClosed) (Q := P) hq inferInstance
  have hft : LocallyOfFiniteType f :=
    of_pullback_snd_of_descendsAlong (P := @LocallyOfFiniteType) (Q := P) hq inferInstance
  have hDq : UniversallyClosed (pullback.diagonal (pullback.snd f q)) := inferInstance
  have hD : UniversallyClosed (pullback.diagonal f) := by
    have : MorphismProperty.DescendsAlong
        (@UniversallyClosed : MorphismProperty Scheme.{u})
        (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
      descendsAlong_universallyClosed_surjective_inf_flat_inf_quasicompact
    have : MorphismProperty.RespectsIso (@UniversallyClosed : MorphismProperty Scheme.{u}) :=
      universallyClosed_respectsIso
    have : MorphismProperty.IsStableUnderBaseChange
        (@Surjective : MorphismProperty Scheme.{u}) := inferInstance
    have : MorphismProperty.IsStableUnderBaseChange (@Flat : MorphismProperty Scheme.{u}) :=
      Flat.isStableUnderBaseChange
    have : MorphismProperty.IsStableUnderBaseChange
        (@QuasiCompact : MorphismProperty Scheme.{u}) :=
      quasiCompact_isStableUnderBaseChange
    have : MorphismProperty.IsStableUnderBaseChange
        (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective) (Q := @Flat)
    have : MorphismProperty.IsStableUnderBaseChange
        (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective ⊓ @Flat) (Q := @QuasiCompact)
    have diagonal_descent (P Q : MorphismProperty Scheme.{u})
        [MorphismProperty.DescendsAlong P Q] [MorphismProperty.RespectsIso P]
        [MorphismProperty.IsStableUnderBaseChange Q] :
        MorphismProperty.DescendsAlong (MorphismProperty.diagonal P) Q := inferInstance
    have : MorphismProperty.DescendsAlong
        (MorphismProperty.diagonal (@UniversallyClosed : MorphismProperty Scheme.{u}))
        (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := diagonal_descent _ _
    exact of_pullback_snd_of_descendsAlong
      (P := MorphismProperty.diagonal (@UniversallyClosed : MorphismProperty Scheme.{u}))
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hq hDq
  let _ : UniversallyClosed (pullback.diagonal f) := hD
  have hi : IsClosedImmersion (pullback.diagonal f) :=
    IsClosedImmersion.of_isPreimmersion _ (pullback.diagonal f).isClosedMap.isClosed_range
  exact ⟨hs, (isProper_iff f).2 ⟨⟨hi⟩, hc, hft⟩⟩

theorem geometricallyConnected_descend_surjective
    {X S T : Scheme.{u}} (f : X ⟶ S) (q : T ⟶ S)
    [Surjective q] [GeometricallyConnected (pullback.snd f q)] :
    GeometricallyConnected f := by
  constructor
  intro K _ y Z zX zK sq
  let P := pullback q y
  obtain ⟨w, _⟩ := (pullback.snd q y).surjective (IsLocalRing.closedPoint K)
  let a := P.fromSpecResidueField w
  let aK := a ≫ pullback.snd q y
  let aT := a ≫ pullback.fst q y
  have ha : aT ≫ q = aK ≫ y := by
    change (a ≫ pullback.fst q y) ≫ q = (a ≫ pullback.snd q y) ≫ y
    simp only [Category.assoc, pullback.condition]
  let W := pullback zK aK
  let wZ := pullback.fst zK aK
  let wP := pullback.snd zK aK
  have hbig : IsPullback (wZ ≫ zX) wP f (aK ≫ y) :=
    (IsPullback.of_hasPullback zK aK).paste_horiz sq
  let l : W ⟶ pullback f q := pullback.lift (wZ ≫ zX) (wP ≫ aT) (by
    rw [Category.assoc, sq.w, ← Category.assoc, pullback.condition]
    simp [Category.assoc, ha, wP])
  have hbig' : IsPullback (l ≫ pullback.fst f q) wP f (aT ≫ q) := by
    rw [pullback.lift_fst, ha]
    exact hbig
  have hl : IsPullback l wP (pullback.snd f q) aT :=
    IsPullback.of_right hbig' (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f q)
  have hW : ConnectedSpace W :=
    GeometricallyConnected.geometrically_connectedSpace (f := pullback.snd f q) aT l wP hl
  let _ : ConnectedSpace W := hW
  let _ : Surjective aK := inferInstance
  exact wZ.surjective.connectedSpace wZ.continuous

end DotTwoMerel

end Src_DotTwoGoodPropertyDescent

section Src_DotTwoLevelPullbackSwapDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
namespace LevelPullbackSwapDraft

noncomputable section

variable {S : Scheme.{0}} (B : Over S) {X : Over S}
variable (J : ∀ T : Over S, AddCommGroup (T ⟶ X))
variable (hn : ∀ (T U : Over S) (a : T ⟶ U) (x y : U ⟶ X),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

def swapOver (X : Over S) :
    MerelTower.Relative.changeBase B X ≅ (Over.pullback B.hom).obj X :=
  Over.isoMk (pullbackSymmetry B.hom X.hom)
    (pullbackSymmetry_hom_comp_snd B.hom X.hom)

theorem swapAdjunctionRead (T : Over B.left)
    (z : T ⟶ MerelTower.Relative.changeBase B X) :
    ((Over.mapPullbackAdj B.hom).homEquiv T X).symm (z ≫ (swapOver B X).hom) =
      MerelTower.Relative.view B X T z := by
  apply Over.OverMorphism.ext
  simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
  change (z.left ≫ (pullbackSymmetry B.hom X.hom).hom) ≫
    pullback.fst X.hom B.hom = z.left ≫ pullback.snd B.hom X.hom
  rw [Category.assoc, pullbackSymmetry_hom_comp_fst]

def levelNativeSwap :
    levelNativeGroup B J hn ≅
      (Over.pullback B.hom).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn) := by
  let A := levelNativeGroup B J hn
  let Q := nativeOfNaturalPointGroups X J hn
  let A' := (Over.pullback B.hom).mapCommGrp.obj Q
  letI : GrpObj A.X := A.grp
  letI : GrpObj Q.X := Q.grp
  letI : GrpObj A'.X := A'.grp
  letI : IsCommMonObj A.X := A.comm
  letI : IsCommMonObj A'.X := A'.comm
  let e : A.X ≅ A'.X := swapOver B X
  have hop (T : Over B.left) (x y : T ⟶ A.X) :
      (x * y) ≫ e.hom = (x ≫ e.hom) * (y ≫ e.hom) := by
    let U := MerelTower.Relative.forget B T
    let E : (U ⟶ Q.X) ≃* (T ⟶ A'.X) :=
      adjunctionPointMulEquiv (Over.mapPullbackAdj B.hom) Q T
    have hE (z : T ⟶ A.X) : E.symm (z ≫ e.hom) = MerelTower.Relative.view B X T z :=
      swapAdjunctionRead B T z
    apply E.symm.injective
    calc
      E.symm ((x * y) ≫ e.hom) = MerelTower.Relative.view B X T (x * y) := hE _
      _ = MerelTower.Relative.view B X T x * MerelTower.Relative.view B X T y := by
        rw [nativeOfNatural_mul (MerelTower.Relative.changeBase B X)
          (MerelTower.Relative.relGroup B X J) (MerelTower.Relative.natural_group B X J hn)
          T x y, nativeOfNatural_mul X J hn U]
        exact MerelTower.Relative.view_plus B X J T x y
      _ = E.symm ((x ≫ e.hom) * (y ≫ e.hom)) := by rw [map_mul, hE, hE]
  letI : IsMonHom e.hom := RelativeNativeMarkDraft.isMonHom_of_pointwise_mul e.hom hop
  exact CommGrp.mkIso' e

theorem levelNativeSwap_hom_left :
    (levelNativeSwap B J hn).hom.hom.hom.hom.left =
      (pullbackSymmetry B.hom X.hom).hom := rfl

end
end LevelPullbackSwapDraft
end DotTwoMerel

end Src_DotTwoLevelPullbackSwapDraft

section Src_DotTwoNativeHomRelativeCoreDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.NativeHomRelativeCoreDraft
noncomputable section
universe u

def nativeHomFromRelative {k : Type u} [CommRing k]
    (G H : CommGrp (Over (Spec (CommRingCat.of k))))
    (e : SchemeHomOver G.X.hom H.X.hom)
    (he : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t G.X.hom),
      NeronModelInfra.schemeHomOverComp ((relativeGroupLawOfBundledCommGrp G).mul t x y) e =
        (relativeGroupLawOfBundledCommGrp H).mul t
          (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y e)) :
    G ⟶ H := by
  letI : GrpObj G.X := G.grp
  letI : GrpObj H.X := H.grp
  let g : G.X ⟶ H.X := Over.homMk e.1 e.2
  have hop (T : Over (Spec (CommRingCat.of k))) (x y : T ⟶ G.X) :
      (x * y) ≫ g = (x ≫ g) * (y ≫ g) := by
    let D := overHomEquivSchemeHomOver T G.X.hom
    let F := overHomEquivSchemeHomOver T H.X.hom
    have hpost (z : T ⟶ G.X) :
        F (z ≫ g) = NeronModelInfra.schemeHomOverComp (D z) e := Subtype.ext rfl
    have hD : D (x * y) = (relativeGroupLawOfBundledCommGrp G).mul T.hom (D x) (D y) :=
      RelativeNativeMarkDraft.bundledPoint_mul G T x y
    have hF : F ((x ≫ g) * (y ≫ g)) =
        (relativeGroupLawOfBundledCommGrp H).mul T.hom (F (x ≫ g)) (F (y ≫ g)) :=
      RelativeNativeMarkDraft.bundledPoint_mul H T _ _
    apply F.injective
    change F ((x * y) ≫ g) = F ((x ≫ g) * (y ≫ g))
    rw [hpost, hD, hF, hpost, hpost]
    exact he T.hom (D x) (D y)
  letI : IsMonHom g := RelativeNativeMarkDraft.isMonHom_of_pointwise_mul g hop
  exact InducedCategory.homMk (Grp.homMk (A := G.toGrp) (B := H.toGrp) g)

theorem nativeHomFromRelative_left {k : Type u} [CommRing k]
    (G H : CommGrp (Over (Spec (CommRingCat.of k))))
    (e : SchemeHomOver G.X.hom H.X.hom)
    (he : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t G.X.hom),
      NeronModelInfra.schemeHomOverComp ((relativeGroupLawOfBundledCommGrp G).mul t x y) e =
        (relativeGroupLawOfBundledCommGrp H).mul t
          (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y e)) :
    (nativeHomFromRelative G H e he).hom.hom.hom.left = e.1 := rfl

end
end DotTwoMerel.NativeHomRelativeCoreDraft

end Src_DotTwoNativeHomRelativeCoreDraft

section Src_DotTwoNativeLawRoundTripDraft

open AlgebraicGeometry CategoryTheory
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel.NativeLawRoundTripDraft
noncomputable section
universe u

private theorem relativeGroupLaw_eq_of_operations
    {R : Type u} [CommRing R] {Y : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)}
    (L M : RelativeGroupLaw R f)
    (hm : @RelativeGroupLaw.mul R _ Y f L = @RelativeGroupLaw.mul R _ Y f M)
    (ho : @RelativeGroupLaw.one R _ Y f L = @RelativeGroupLaw.one R _ Y f M)
    (hi : @RelativeGroupLaw.inv R _ Y f L = @RelativeGroupLaw.inv R _ Y f M) : L = M := by
  cases L
  cases M
  dsimp only at hm ho hi
  cases hm
  cases ho
  cases hi
  rfl

theorem nativeOfLaw_relative_roundtrip
    {R : Type u} [CommRing R] {Y : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) :
    relativeGroupLawOfBundledCommGrp (RelativeNativeMarkDraft.nativeOfLaw L hc) = L := by
  apply relativeGroupLaw_eq_of_operations
  · funext T t x y
    exact relativeGroupLawOfGrpObj_grpObjOverMk_mul L t x y
  · funext T t
    exact relativeGroupLawOfGrpObj_grpObjOverMk_one L t
  · funext T t x
    exact relativeGroupLawOfGrpObj_grpObjOverMk_inv L t x

def relativeTestPoints_congr_law
    {R : Type u} [CommRing R] {Y T : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)}
    {L M : RelativeGroupLaw R f} (h : L = M)
    (hl : L.IsCommutative) (hm : M.IsCommutative) (t : T ⟶ Spec (CommRingCat.of R)) :
    RelativeTestPoints L hl t ≃+ RelativeTestPoints M hm t := by
  subst M
  exact AddEquiv.refl _

end
end DotTwoMerel.NativeLawRoundTripDraft

end Src_DotTwoNativeLawRoundTripDraft

section Src_DotTwoNeronActionSpecialize

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
universe u v
noncomputable section
variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
variable [CartesianMonoidalCategory C] [BraidedCategory C]
variable [CartesianMonoidalCategory D] [BraidedCategory D]
variable [CartesianMonoidalCategory E] [BraidedCategory E]
variable {A : CommGrp C} {Aη : CommGrp D}
variable {R : Type*} [Ring R]
variable (e : End A ≃* End Aη)
variable (he : ∀ x y : End Aη, e.symm (nativeGroupEndProduct x y) =
  nativeGroupEndProduct (e.symm x) (e.symm y))
variable (H : C ⥤ E) [H.Braided]
variable (a : R → End Aη)

def extendSpecializeGroupAction (x : R) : End (H.mapCommGrp.obj A) :=
  (H.mapCommGrp.mapEnd (X := A)) (e.symm (a x))

theorem extendSpecializeGroupAction_one (hone : a 1 = 1) :
    extendSpecializeGroupAction e H a 1 = 1 := by
  simp only [extendSpecializeGroupAction, hone, map_one]

theorem extendSpecializeGroupAction_mul (hmul : ∀ x y, a (x*y) = a x * a y)
    (x y : R) :
    extendSpecializeGroupAction e H a (x*y) =
      extendSpecializeGroupAction e H a x * extendSpecializeGroupAction e H a y := by
  simp only [extendSpecializeGroupAction, hmul, map_mul]

include he in
theorem extendSpecializeGroupAction_add
    (hadd : ∀ x y, a (x+y) = nativeGroupEndProduct (a x) (a y))
    (x y : R) :
    extendSpecializeGroupAction e H a (x+y) =
      nativeGroupEndProduct (extendSpecializeGroupAction e H a x)
        (extendSpecializeGroupAction e H a y) := by
  simp only [extendSpecializeGroupAction, hadd, he, mapCommGrp_end_product]

end
end DotTwoMerel

end Src_DotTwoNeronActionSpecialize

section Src_DotTwoNeronFiniteCoverPointLiftDraft

open AlgebraicGeometry CategoryTheory IntermediateField
open GoodReductionJacobian NeronModelInfra EtaleFundamentalGroups.Inertia

namespace DotTwoMerel

universe u

private noncomputable local instance s4NIIA {A K L : Type*}
    [CommRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra.IsAlgebraic K L] :
    MulSemiringAction (L ≃ₐ[K] L) (integralClosure A L) :=
  normalizationInertiaImageAction A K L

theorem neron_point_valuation_torsion_lift_of_fixed_finiteCoverPoint
    {R K Ω : Type u} [CommRing R] [IsDomain R] [CharZero R]
    [IsDiscreteValuationRing R] [Field K] [Field Ω]
    [Algebra R K] [IsFractionRing R K] [Algebra K Ω] [Algebra R Ω]
    [IsScalarTower R K Ω] [IsGalois K Ω]
    (Q : Ideal (integralClosure R Ω)) [Q.IsMaximal] [Q.LiesOver (IsLocalRing.maximalIdeal R)]
    [(Q.inertia (Ω ≃ₐ[K] Ω)).Normal]
    (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f]
    (L : RelativeGroupLaw R f) (hN : NeronUniqueExtension R K f) (n : ℕ)
    (Z : FiniteEtale (Spec (CommRingCat.of K)))
    (q : Z.left ⟶ X) (hq : q ≫ f = Z.hom ≫ Spec.algebraMap R K)
    (y : Over.mk (Spec.algebraMap K Ω) ⟶ Z.toComma)
    (hy : ∀ σ ∈ Q.inertia (Ω ≃ₐ[K] Ω),
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ y.left = y.left) :
    let j := Spec.algebraMap V Ω
    let t := Spec.algebraMap R V
    ∀ (p : SchemeHomOver (j ≫ t) f), L.IsTorsionPoint (j ≫ t) n p →
      y.left ≫ q = p.1 →
      ∃ x : SchemeHomOver t f, L.IsTorsionPoint t n x ∧ j ≫ x.1 = p.1 := by
  intro j t p hp hyp
  let C := Γ(Z.left, ⊤)
  letI : FiniteDimensional K C := FiniteEtale.sections_moduleFinite K Z
  let φ : C →ₐ[K] Ω := FiniteEtale.pointHomAlgEquiv K Ω Z y
  have hfix : ∀ σ ∈ Q.inertia (Ω ≃ₐ[K] Ω), σ.toAlgHom.comp φ = φ := by
    intro σ hσ
    have hpoint : FiniteEtale.mapPointHom K Ω σ Z y = y := by
      apply Over.OverMorphism.ext
      exact hy σ hσ
    have he := FiniteEtale.pointHomAlgEquiv_mapPointHom K Ω σ Z y
    rw [hpoint] at he
    exact he.symm
  let F := singlePointNormalCoordinateField φ
  letI : Algebra.FormallyUnramified R (integralClosure R F) :=
    formallyUnramified_integralClosure_of_originalInertia_le Q F
      (singlePointNormalCoordinateField_fixingSubgroup_of_fixed φ _ hfix)
  let aK : F →ₐ[K] Ω := F.toIntermediateField.val
  let a : F →ₐ[R] Ω := aK.restrictScalars R
  let φF : C →ₐ[K] F := (IntermediateField.inclusion
    (singlePointCoordinateField_le_normal φ)).comp (singlePointCoordinateHom φ)
  let yF := (FiniteEtale.pointHomAlgEquiv K F Z).symm φF
  have hφF : Spec.map (CommRingCat.ofHom φF.toRingHom) = yF.left ≫ Z.left.isoSpec.hom := by
    have h := FiniteEtale.pointHomAlgEquiv_specMap K F Z yF
    have he : FiniteEtale.pointHomAlgEquiv K F Z yF = φF := (Equiv.apply_symm_apply _ _)
    rw [he] at h
    exact h
  have hyF : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ yF.left = y.left := by
    apply (cancel_mono Z.left.isoSpec.hom).mp
    rw [Category.assoc, ← hφF, ← Spec.map_comp]
    have hc : CommRingCat.ofHom φF.toRingHom ≫ CommRingCat.ofHom a.toRingHom =
        CommRingCat.ofHom φ.toRingHom := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
    rw [hc]
    exact FiniteEtale.pointHomAlgEquiv_specMap K Ω Z y
  let z : SchemeHomOver (Spec.algebraMap R F) f := ⟨yF.left ≫ q, by
    rw [Category.assoc, hq, ← Category.assoc,
      show yF.left ≫ Z.hom = Spec.algebraMap K F from Over.w yF]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h : R →+* F => Spec.map (CommRingCat.ofHom h))
      (IsScalarTower.algebraMap_eq R K F).symm⟩
  have hzp : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ z.1 = p.1 := by
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (yF.left ≫ q) = p.1
    rw [← Category.assoc, hyF, hyp]
  exact neron_point_valuation_torsion_lift_of_unramified_field V a L hN n z p hp hzp

end DotTwoMerel

end Src_DotTwoNeronFiniteCoverPointLiftDraft

section Src_DotTwoRetaggedGenericTestPointCoeDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel

universe u

noncomputable section

section Fibre
variable {R K Ω : Type u} [CommRing R] [CommRing K] [CommRing Ω] [Algebra K Ω]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
variable (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
variable (i : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
variable (b : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of R))


def retaggedBaseChangeAlgPoints_relativeTestAddEquiv (hb : Spec.algebraMap K Ω ≫ i = b) :
    (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange i L) (RelativeGroupLaw.IsCommutative.baseChange i hc) Ω) ≃+ RelativeTestPoints L hc b :=
  (baseChangeAlgPoints_relativeTestAddEquiv L hc i).trans (relativeTestPoints_retagAddEquiv L hc hb)

theorem retaggedBaseChangeAlgPoints_relativeTestAddEquiv_coe
    (hb : Spec.algebraMap K Ω ≫ i = b) (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange i L) (RelativeGroupLaw.IsCommutative.baseChange i hc) Ω)) :
    (relativeTestToPoint (retaggedBaseChangeAlgPoints_relativeTestAddEquiv L hc i b hb x)).1 =
      (RelativeGroupLaw.AlgPoints.toPoint x).1 ≫ pullback.fst f i :=
  (relativeTestPoints_retagAddEquiv_coe L hc hb
    (baseChangeAlgPoints_relativeTestAddEquiv L hc i x)).trans
      (baseChangeAlgPoints_relativeTestAddEquiv_coe L hc i x)

end Fibre
end
end DotTwoMerel

end Src_DotTwoRetaggedGenericTestPointCoeDraft

section Src_DotTwoTamePort083

namespace ValuationTheory

noncomputable section

namespace DiscreteValuationField

universe u v

def HenselFactorizationProperty {K : Type u} [Field K]
    (V : ValuationSubring K) : Prop :=
  ∀ {f : Polynomial V}
      {gbar hbar : Polynomial (IsLocalRing.ResidueField V)},
    f.map (IsLocalRing.residue V) ≠ 0 →
      f.map (IsLocalRing.residue V) = gbar * hbar →
        IsCoprime gbar hbar →
          ∃ G H : Polynomial V,
            G.natDegree = gbar.natDegree ∧
              H.natDegree ≤ f.natDegree - gbar.natDegree ∧
                f = G * H ∧
                  G.map (IsLocalRing.residue V) = gbar ∧
                    H.map (IsLocalRing.residue V) = hbar

def HenselianValuationByFactorization {K : Type u} [Field K]
    {Γ : Type v} [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation K Γ) : Prop :=
  HenselFactorizationProperty val.valuationSubring

theorem eval_map_quotient_mk_eq_zero_of_eval_mem
    {S : Type*} [CommRing S] {J : Ideal S} {p : Polynomial S} {a₀ : S}
    (hroot : p.eval a₀ ∈ J) :
    (p.map (Ideal.Quotient.mk J)).eval (Ideal.Quotient.mk J a₀) = 0 := by
  let q : S →+* S ⧸ J := Ideal.Quotient.mk J
  have hq : q (p.eval a₀) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hroot
  simpa [q, Polynomial.eval_map] using hq

theorem derivative_eval_map_quotient_mk
    {S : Type*} [CommRing S] (J : Ideal S) (p : Polynomial S) (a₀ : S) :
    (p.map (Ideal.Quotient.mk J)).derivative.eval (Ideal.Quotient.mk J a₀) =
      Ideal.Quotient.mk J (p.derivative.eval a₀) := by
  simp [Polynomial.derivative_map]

theorem derivative_isUnit_map_quotient_mk_of_simpleRoot_mod
    {S : Type*} [CommRing S] {J : Ideal S} {p : Polynomial S} {a₀ : S}
    (hsimple : IsUnit (Ideal.Quotient.mk J (p.derivative.eval a₀))) :
    IsUnit
      ((p.map (Ideal.Quotient.mk J)).derivative.eval
        (Ideal.Quotient.mk J a₀)) := by
  simpa [derivative_eval_map_quotient_mk (J := J) (p := p) (a₀ := a₀)]
    using hsimple

theorem isCoprime_X_sub_C_divByMonic_of_derivative_isUnit
    {S : Type*} [CommRing S] (p : Polynomial S) (a : S)
    (hunit : IsUnit (p.derivative.eval a)) :
    IsCoprime (Polynomial.X - Polynomial.C a)
      (p /ₘ (Polynomial.X - Polynomial.C a)) := by
  apply HenselianDVF.isCoprime_X_sub_C_of_isUnit_eval
  simpa only [divByMonic_X_sub_C_eval_eq_derivative_eval] using hunit

theorem residual_X_sub_C_mul_divByMonic_eq_map_of_eval_mem
    {S : Type*} [CommRing S] {J : Ideal S} {p : Polynomial S} {a₀ : S}
    (hroot : p.eval a₀ ∈ J) :
    (Polynomial.X - Polynomial.C (Ideal.Quotient.mk J a₀)) *
        ((p.map (Ideal.Quotient.mk J)) /ₘ
          (Polynomial.X - Polynomial.C (Ideal.Quotient.mk J a₀))) =
      p.map (Ideal.Quotient.mk J) := by
  rw [Polynomial.mul_divByMonic_eq_iff_isRoot]
  exact eval_map_quotient_mk_eq_zero_of_eval_mem hroot

theorem isCoprime_residual_X_sub_C_divByMonic_of_simpleRoot_mod
    {S : Type*} [CommRing S] {J : Ideal S} {p : Polynomial S} {a₀ : S}
    (hsimple : IsUnit (Ideal.Quotient.mk J (p.derivative.eval a₀))) :
    IsCoprime
      (Polynomial.X - Polynomial.C (Ideal.Quotient.mk J a₀))
      ((p.map (Ideal.Quotient.mk J)) /ₘ
        (Polynomial.X - Polynomial.C (Ideal.Quotient.mk J a₀))) :=
  isCoprime_X_sub_C_divByMonic_of_derivative_isUnit
    (p := p.map (Ideal.Quotient.mk J))
    (a := Ideal.Quotient.mk J a₀)
    (derivative_isUnit_map_quotient_mk_of_simpleRoot_mod hsimple)

theorem henselianRing_map_algebraMap_of_moduleFinite_of_base_isPrecomplete
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal R} [IsNoetherianRing R] [Module.Finite R S]
    [HenselianRing R I] [IsPrecomplete I R] :
    HenselianRing S (I.map (algebraMap R S)) := by
  have hHausdorff : IsHausdorff I R :=
    IsHausdorff.of_le_jacobson (R := R) (M := R) (I := I) HenselianRing.jac
  let : IsAdicComplete I R :=
    { toIsHausdorff := hHausdorff
      toIsPrecomplete := inferInstance }
  exact henselianRing_map_algebraMap_of_moduleFinite_of_isAdicComplete
    (R := R) (S := S) (I := I)

end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort083

section Src_DotTwoTorusGeometricTrivial

open AlgebraicGeometry AlgebraicGeometry.GroupSchemes CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
namespace DotTwoMerel
universe u

theorem isReduced_of_surjective_flat {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Flat f] [Surjective f] [IsReduced X] : IsReduced Y := by
  refine @isReduced_of_isReduced_stalk Y (fun y => ?_)
  obtain ⟨x, rfl⟩ := f.surjective y
  algebraize [(f.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f x) (f.toLRSHom.prop x)
  exact isReduced_of_injective (f.stalkMap x).hom (‹RingHom.FaithfullyFlat _›.injective)

theorem torus_isReduced {k : Type u} [Field k]
    (T : CommGrp (Over (Spec (CommRingCat.of k)))) [IsTorus T] : IsReduced T.X.left := by
  let Ω := AlgebraicClosure k
  let a := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let _ : Surjective a := ⟨fun y => ⟨default, Subsingleton.elim _ y⟩⟩
  obtain ⟨r, hr⟩ := IsTorus.exists_geometric_split (G := T)
  obtain ⟨e⟩ := hr Ω a
  let e' := (CommGrp.forget _ ⋙ Over.forget _).mapIso e
  have hsplit : IsReduced (splitTorus Ω r).X.left := by
    change IsReduced (Spec (CommRingCat.of (splitTorusAlgebra Ω r)))
    infer_instance
  let p : (pullback T.X.hom a : Scheme.{u}) ⟶ (splitTorus Ω r).X.left := e'.hom
  let _ : IsIso p := e'.isIso_hom
  let _ : IsOpenImmersion p := inferInstance
  let _ : IsReduced (pullback T.X.hom a : Scheme.{u}) := isReduced_of_isOpenImmersion p
  exact isReduced_of_surjective_flat (pullback.fst T.X.hom a)

theorem torus_proper_trivial_of_split_terminal_points
    (hpoint : ∀ {l : Type u} [Field l]
      (A : CommGrp (Over (Spec (CommRingCat.of l)))) [IsProper A.X.hom] {n : ℕ}
      (g : splitTorus l n ⟶ A)
      (x : Over.mk (𝟙 (Spec (CommRingCat.of l))) ⟶ (splitTorus l n).X),
      x ≫ g.hom.hom.hom = 1)
    {k : Type u} [Field k]
    (T A : CommGrp (Over (Spec (CommRingCat.of k)))) [IsTorus T] [IsProper A.X.hom]
    (g : T ⟶ A) : g.hom.hom.hom = 1 := by
  let _ : IsReduced T.X.left := torus_isReduced T
  apply hom_ext_geometricPoints
  intro Ω _ _ a x
  let U : Over (Spec (CommRingCat.of Ω)) := Over.mk (𝟙 _)
  let i : (Over.map a).obj U ⟶ Over.mk a := Over.homMk (𝟙 _) rfl
  let _ : Epi i.left := inferInstanceAs (Epi (𝟙 (Spec (CommRingCat.of Ω))))
  let F := baseChange a
  let H : CommGrp (Over (Spec (CommRingCat.of Ω))) := F.obj A
  let _ : IsProper H.X.hom := inferInstanceAs (IsProper (pullback.snd A.X.hom a))
  obtain ⟨n, hn⟩ := IsTorus.exists_geometric_split (G := T)
  obtain ⟨e⟩ := hn Ω a
  let e' : (F.obj T).X ≅ (splitTorus Ω n).X :=
    (CommGrp.forget (Over (Spec (CommRingCat.of Ω)))).mapIso e
  let ET := adjunctionPointMulEquiv (Over.mapPullbackAdj a) T U
  let EA := adjunctionPointMulEquiv (Over.mapPullbackAdj a) A U
  let y : U ⟶ (F.obj T).X := ET (i ≫ x)
  let w : (F.obj T).X ⟶ H.X := (F.map g).hom.hom.hom
  have hy := hpoint H (e.inv ≫ F.map g) (y ≫ e'.hom)
  change (y ≫ e'.hom) ≫ (e'.inv ≫ w) = 1 at hy
  have hc : (y ≫ e'.hom) ≫ (e'.inv ≫ w) = y ≫ w :=
    (Category.assoc y e'.hom (e'.inv ≫ w)).trans
      (congrArg (fun z : (F.obj T).X ⟶ H.X => y ≫ z) (e'.hom_inv_id_assoc w))
  have hy' : y ≫ w = 1 := hc.symm.trans hy
  rw [MonObj.comp_one]
  apply over_precomp_injective i
  change i ≫ (x ≫ g.hom.hom.hom) = i ≫ (1 : Over.mk a ⟶ A.X)
  rw [← Category.assoc, MonObj.comp_one]
  apply EA.injective
  rw [map_one]
  change (Over.mapPullbackAdj a).homEquiv U A.X ((i ≫ x) ≫ g.hom.hom.hom) =
    (1 : U ⟶ H.X)
  rw [Adjunction.homEquiv_naturality_right]
  exact hy'

end DotTwoMerel

end Src_DotTwoTorusGeometricTrivial
