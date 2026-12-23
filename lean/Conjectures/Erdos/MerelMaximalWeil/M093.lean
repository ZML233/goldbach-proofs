import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Connected.Clopen
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M052
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M072
import Conjectures.Erdos.MerelMaximalWeil.M079
import Conjectures.Erdos.MerelMaximalWeil.M084
import Conjectures.Erdos.MerelMaximalWeil.M089

section Src_DotTwoCharZeroActualTorsionRankDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel.CharZeroRank

theorem charZero_natCard_native_torsion
    {K : Type} [Field K] [CharZero K] {X : Scheme} {f : X ⟶ Spec (.of K)}
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    {g : ℕ} (hdim : topologicalKrullDim X = g)
    (n : ℕ) (hn : IsUnit (n : K)) :
    Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc (AlgebraicClosure K)) (n : ℤ)) = n ^ (2*g) := by
  let Ω := AlgebraicClosure K
  let k := Spec.algebraMap K Ω
  let Y := (Over.pullback k).obj (Over.mk f)
  have hUFD (x : Y.left) : UniqueFactorizationMonoid (Y.left.presheaf.stalk x) := by
    letI : Smooth Y.hom := inferInstanceAs (Smooth (pullback.snd f k))
    exact smooth_stalk_ufd_NYLL Y.hom x
  exact charZero_natCard_native_torsion_of_ufd L hc hdim hUFD n hn

theorem charZero_native_torsion_card_pow
    {K : Type} [Field K] [CharZero K] {X : Scheme} {f : X ⟶ Spec (.of K)}
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    {g : ℕ} (hdim : topologicalKrullDim X = g) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ j : ℕ, Nat.card (Submodule.torsionBy ℤ
      (L.AlgPoints hc (AlgebraicClosure K)) ((ℓ ^ j : ℕ) : ℤ)) = (ℓ ^ j) ^ (2*g) := by
  intro j
  exact charZero_natCard_native_torsion L hc hdim (ℓ ^ j)
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)))

end DotTwoMerel.CharZeroRank

end Src_DotTwoCharZeroActualTorsionRankDraft

section Src_DotTwoFiniteGaloisTorsionLevelDraft

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
namespace DotTwoMerel
universe u

theorem exists_finiteGalois_fixing_torsion_level
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K)) :
    ∃ E : FiniteGaloisIntermediateField K Ω, ∀ g : Ω ≃ₐ[K] Ω,
      g ∈ E.fixingSubgroup → ∀ x : ProCGroups.torsionLevel (L.AlgPoints hc Ω) n,
        g • x.val = x.val := by
  classical
  let T := ProCGroups.torsionLevel (L.AlgPoints hc Ω) n
  letI : Finite T := L.finite_torsionLevel_of_isUnit hc Ω n hn
  letI : Fintype T := Fintype.ofFinite T
  choose E hE using fun x : T => exists_finiteGalois_fixing_torsion_point L hc n hn x
  let F : FiniteGaloisIntermediateField K Ω := Finset.univ.sup E
  refine ⟨F, ?_⟩
  intro g hg x
  have hle : E x ≤ F := Finset.le_sup (f := E) (Finset.mem_univ x)
  exact hE x g (IntermediateField.fixingSubgroup_le
    ((FiniteGaloisIntermediateField.le_iff (E x) F).mp hle) hg)

end DotTwoMerel

end Src_DotTwoFiniteGaloisTorsionLevelDraft

section Src_DotTwoFiniteNativeTateRankDraft

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.FiniteNativeTateRankDraft
noncomputable section

theorem finiteNativeTate_nonempty_basis
    {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L] [IsAlgClosure k L]
    (B : CommGrp (Over (Spec (CommRingCat.of k))))
    [IsProper B.X.hom] [Smooth B.X.hom] [GeometricallyConnected B.X.hom]
    (d : ℕ) (hdim : topologicalKrullDim B.X.left = d) (y : B.X.left)
    (p ℓ : ℕ) [CharP k p] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) :
    Nonempty (Module.Basis (Fin (2 * d)) ℤ_[ℓ]
      (TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ B.X)))) := by
  let G := finiteFieldPointGroups B
  let _ : IsReduced B.X.left :=
    MerelFD.Rigidity.reduced_of_smooth B.X.hom (fun R _ _ _ => FrobLocal.smooth_reduced k R)
  obtain ⟨F, hF, _⟩ := exists_finiteFieldFrobeniusOnPoints B.X
  let law : MerelFD.Intersection.PointLaw B.X := ⟨G, finiteFieldPointAdditionNatural B⟩
  have hstalk := MerelFD.Intersection.frobeniusOnStalks_of_affine F
    (fun j _ => FrobLocal.affine_frob F hF j)
  have hpull : MerelFD.HasPullbackData G d F y :=
    MerelFD.Intersection.normalized_degree (AlgebraicClosure k) law hdim F
      (fun I hI n => MerelFD.Intersection.comap_frobenius_pow_baseChange F hstalk I hI n _)
      y (MerelFD.Cube.has_polarization (AlgebraicClosure k) law)
  obtain ⟨r, hp, hq⟩ := FiniteField.card k p
  have hcard (n : ℕ) :
      Nat.card (Stacks.TorsionCount.tors
        (Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X)) (ℓ ^ n)) =
        (ℓ ^ n) ^ (2 * d) := by
    have hn : (ℓ ^ n).Coprime (Fintype.card k) := by
      rw [hq]
      exact Nat.coprime_pow_primes n r (Fact.out : ℓ.Prime) hp hpℓ.symm
    exact DotTwoFrobeniusKernel.geom_torsion_card G (finiteFieldIsAV B) F hF y hpull (ℓ ^ n) hn
  obtain ⟨b⟩ := TateModule.nonempty_basis_of_card_torsionBy ℓ (2 * d) hcard
  let I := finiteFieldTestIso (IsAlgClosure.equiv k (AlgebraicClosure k) L)
  let E := precompPointAddEquiv B.X G (finiteFieldPointAdditionNatural B) I
  exact ⟨b.map (TateModule.congr ℓ E)⟩

end
end DotTwoMerel.FiniteNativeTateRankDraft

end Src_DotTwoFiniteNativeTateRankDraft

section Src_DotTwoLevelNeronSpecialize

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
noncomputable section
variable {S : Scheme.{0}} (B : Over S) {X : Over S}
variable (J : ∀ T : Over S, AddCommGroup (T ⟶ X))
variable (hn : ∀ (T U : Over S) (a : T ⟶ U) (x y : U ⟶ X),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

def levelEndNativeEnd (a : ↥(naturalAdditiveEndSubring (B := B) J hn)) :
    End (levelNativeGroup B J hn) :=
  End.of (levelEndAct B J hn a)

theorem levelEndNativeEnd_one : levelEndNativeEnd B J hn 1 = 1 := by
  apply End.ext
  exact levelEndAct_one B J hn

theorem levelEndNativeEnd_mul (x y : ↥(naturalAdditiveEndSubring (B := B) J hn)) :
    levelEndNativeEnd B J hn (x*y) = levelEndNativeEnd B J hn x * levelEndNativeEnd B J hn y := by
  apply End.ext
  exact levelEndAct_mul B J hn x y

theorem levelEndNativeEnd_add (x y : ↥(naturalAdditiveEndSubring (B := B) J hn)) :
    levelEndNativeEnd B J hn (x+y) =
      nativeGroupEndProduct (levelEndNativeEnd B J hn x) (levelEndNativeEnd B J hn y) := by
  apply End.ext
  apply CommGrp.hom_ext
  rw [nativeGroupEndProduct_hom]
  exact levelEndAct_add B J hn x y

variable {V Q0 k : Scheme.{0}} (j : Q0 ⟶ V) (b : Q0 ⟶ B.left) (c : k ⟶ V)
variable (N : CommGrp (Over V)) [Smooth N.X.hom]
variable (i : (Over.pullback j).mapCommGrp.obj N ≅
  (Over.pullback b).mapCommGrp.obj (levelNativeGroup B J hn))
variable (mp : ∀ (T : Over V), Smooth T.hom →
  Function.Bijective (fun x : T ⟶ N.X => (Over.pullback j).map x ≫
    ((CommGrp.forget (Over Q0)).mapIso i).hom))

def levelModelSpecialEnd (x : ↥(naturalAdditiveEndSubring (B := B) J hn)) :
    End ((Over.pullback c).mapCommGrp.obj N) :=
  extendSpecializeGroupAction
    (neronModelNativeEndRestriction j N _ i mp) (Over.pullback c)
    (fun a => ((Over.pullback b).mapCommGrp.mapEnd (X := levelNativeGroup B J hn))
      (levelEndNativeEnd B J hn a)) x

theorem levelModelSpecialEnd_one : levelModelSpecialEnd B J hn j b c N i mp 1 = 1 := by
  apply extendSpecializeGroupAction_one
  rw [levelEndNativeEnd_one, map_one]

theorem levelModelSpecialEnd_mul (x y : ↥(naturalAdditiveEndSubring (B := B) J hn)) :
    levelModelSpecialEnd B J hn j b c N i mp (x*y) =
      levelModelSpecialEnd B J hn j b c N i mp x * levelModelSpecialEnd B J hn j b c N i mp y := by
  apply extendSpecializeGroupAction_mul
  intro a d
  rw [levelEndNativeEnd_mul, map_mul]

theorem levelModelSpecialEnd_add (x y : ↥(naturalAdditiveEndSubring (B := B) J hn)) :
    levelModelSpecialEnd B J hn j b c N i mp (x+y) =
      nativeGroupEndProduct (levelModelSpecialEnd B J hn j b c N i mp x)
        (levelModelSpecialEnd B J hn j b c N i mp y) := by
  apply extendSpecializeGroupAction_add
  · exact neronModelNativeEndRestriction_symm_product j N _ i mp
  · intro a d
    rw [levelEndNativeEnd_add, mapCommGrp_end_product]

end
end DotTwoMerel

end Src_DotTwoLevelNeronSpecialize

section Src_DotTwoNativeFiniteComponentDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
universe u


abbrev nativeAdditiveFieldPoints {K : Type u} [Field K] (G : (CommGrp (Over (Spec (CommRingCat.of (K)))))) :=
  Additive (((𝟙_ (Over (Spec (CommRingCat.of (K)))))) ⟶ G.X)

noncomputable def nativeAdditiveFieldPointMap {K : Type u} [Field K]
    {H G : (CommGrp (Over (Spec (CommRingCat.of (K)))))} (i : H ⟶ G) :
    nativeAdditiveFieldPoints H →+ nativeAdditiveFieldPoints G :=
  (IsMonHom.monoidHom i.hom.hom.hom (((𝟙_ (Over (Spec (CommRingCat.of (K)))))))).toAdditive

theorem finite_nativeFieldPointQuotient {K : Type u} [Field K]
    {H G : (CommGrp (Over (Spec (CommRingCat.of (K)))))} (i : H ⟶ G) [IsOpenImmersion i.hom.hom.hom.left]
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (hrange : Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint G)) :
    Finite (nativeAdditiveFieldPoints G ⧸ (nativeAdditiveFieldPointMap i).range) := by
  letI : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  letI : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  letI : IsNoetherian G.X.left := { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  let X := G.X.left
  let A := nativeAdditiveFieldPoints G
  let p : A → X := fun a => a.toMul.left (IsLocalRing.closedPoint K)
  let τ : A → X → X := fun a => (GrpObj.mulRight a.toMul).hom.left
  refine finite_quotient_of_continuous_point_translations (nativeAdditiveFieldPointMap i).range
    p τ (fun a => (GrpObj.mulRight a.toMul).hom.left.continuous) ?_ ?_
  · intro a b
    rw [add_comm a b]
    have he : b.toMul ≫ (GrpObj.mulRight a.toMul).hom = b.toMul * a.toMul := by
      change b.toMul ≫ ((𝟙 G.X) * (toUnit G.X ≫ a.toMul)) = _
      rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp]
    exact congrArg (fun h : ((𝟙_ (Over (Spec (CommRingCat.of (K)))))) ⟶ G.X => h.left (IsLocalRing.closedPoint K)) he
  · intro a ha
    let j := i.hom.hom.hom
    have hj : Set.range a.toMul.left ⊆ Set.range j.left := by
      rintro _ ⟨s, rfl⟩
      have hs : s = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
      rw [hs]
      change a.toMul.left (IsLocalRing.closedPoint K) ∈ Set.range i.hom.hom.hom.left
      rw [hrange]
      exact ha
    let l := IsOpenImmersion.lift j.left a.toMul.left hj
    have hl : l ≫ j.left = a.toMul.left := IsOpenImmersion.lift_fac _ _ _
    let lOver : ((𝟙_ (Over (Spec (CommRingCat.of (K)))))) ⟶ H.X := Over.homMk l (by
      rw [← Over.w j, ← Category.assoc, hl, Over.w a.toMul])
    refine ⟨Additive.ofMul lOver, ?_⟩
    apply Additive.ext
    apply Over.OverMorphism.ext
    exact hl

end DotTwoMerel

end Src_DotTwoNativeFiniteComponentDraft

section Src_DotTwoNativeIdentityBaseChangeDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.NativeIdentityBaseChangeDraft
noncomputable section
universe u


theorem identityPoint_map {k : Type u} [Field k] {A B : (CommGrp (Over (Spec (CommRingCat.of (k)))))} (f : A ⟶ B) :
    f.hom.hom.hom.left (groupIdentityPoint A) = groupIdentityPoint B := by
  let T := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let g : A.X ⟶ B.X := f.hom.hom.hom
  let _ : IsMonHom g := f.hom.hom.isMonHom_hom
  have h : (1 : T ⟶ A.X) ≫ g = (1 : T ⟶ B.X) := MonObj.one_comp g
  exact congrArg (fun x : T ⟶ B.X => x.left (IsLocalRing.closedPoint k)) h

theorem identity_range_baseChange
    {k K : Type u} [Field k] [Field K] [Algebra k K] {H G : (CommGrp (Over (Spec (CommRingCat.of (k)))))}
    (i : H ⟶ G) [IsOpenImmersion i.hom.hom.hom.left]
    [IsClosedImmersion i.hom.hom.hom.left] [GeometricallyConnected H.X.hom] :
    let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let J := (Over.pullback t).mapCommGrp
    let j := J.map i
    IsOpenImmersion j.hom.hom.hom.left ∧ IsClosedImmersion j.hom.hom.hom.left ∧
      Set.range j.hom.hom.hom.left = connectedComponent (groupIdentityPoint (J.obj G)) := by
  intro t J j
  let a := j.hom.hom.hom.left
  have sq : IsPullback a (pullback.fst H.X.hom t) (pullback.fst G.X.hom t)
      i.hom.hom.hom.left :=
    ProperImageFactorizationDraft.isPullback_baseChangeMap H.X.hom G.X.hom t
      i.hom.hom.hom.left (Over.w i.hom.hom.hom)
  let _ : IsOpenImmersion a := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) sq.flip inferInstance
  let _ : IsClosedImmersion a := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) sq.flip inferInstance
  let _ : ConnectedSpace ↥(J.obj H).X.left :=
    GeometricallyConnected.geometrically_connectedSpace (f := H.X.hom) t _ _
      (IsPullback.of_hasPullback H.X.hom t)
  have hz : groupIdentityPoint (J.obj G) ∈ Set.range a :=
    ⟨groupIdentityPoint (J.obj H), identityPoint_map j⟩
  have hc : IsClopen (Set.range a) :=
    ⟨a.isClosedEmbedding.isClosed_range, a.isOpenEmbedding.isOpen_range⟩
  exact ⟨inferInstance, inferInstance,
    ((isConnected_range a.continuous).subset_connectedComponent hz).antisymm
      (hc.connectedComponent_subset hz)⟩

end
end DotTwoMerel.NativeIdentityBaseChangeDraft

end Src_DotTwoNativeIdentityBaseChangeDraft

section Src_DotTwoNativeIdentityComponent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
noncomputable section
universe u

theorem exists_native_identity_component {K : Type u} [Field K]
    (G : CommGrp (Over (Spec (CommRingCat.of K))))
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] :
    ∃ (H : CommGrp (Over (Spec (CommRingCat.of K)))) (i : H ⟶ G),
      IsOpenImmersion i.hom.hom.hom.left ∧ IsClosedImmersion i.hom.hom.hom.left ∧
      GeometricallyConnected H.X.hom ∧
      Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint G) := by
  let L := relativeGroupLawOfBundledCommGrp G
  have hc : L.IsCommutative := relativeGroupLawOfBundledCommGrp_comm G
  obtain ⟨Z, j, L0, hjo, hjc, _, _, hgc, hrange, _, hmul, hcomm, _⟩ :=
    L.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent K
  let f0 := j ≫ G.X.hom
  let _ : GrpObj (Over.mk f0) := L0.grpObjOverMk
  let _ : IsCommMonObj (Over.mk f0) := L0.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr (hcomm hc)
  let H : CommGrp (Over (Spec (CommRingCat.of K))) := ⟨Over.mk f0⟩
  let v : H.X ⟶ G.X := Over.homMk j rfl
  have hop (T : Over (Spec (CommRingCat.of K))) (x y : T ⟶ H.X) :
      (x*y) ≫ v = (x ≫ v) * (y ≫ v) := by
    letI : GrpObj (Over.mk f0) := H.grp
    letI : GrpObj (Over.mk G.X.hom) := G.grp
    have h := hmul T.hom (overHomEquivSchemeHomOver T f0 x) (overHomEquivSchemeHomOver T f0 y)
    rw [← L0.overHomEquivSchemeHomOver_mul T x y] at h
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val h
  have hone (T : Over (Spec (CommRingCat.of K))) : (1 : T ⟶ H.X) ≫ v = 1 := by
    have h := hop T 1 1
    rw [one_mul] at h
    apply mul_left_cancel (a := (1 : T ⟶ H.X) ≫ v)
    rw [mul_one]
    exact h.symm
  let _ : IsMonHom v := by
    constructor
    · rw [MonObj.one_eq_one]
      exact hone _
    · calc
        μ[H.X] ≫ v = (fst H.X H.X * snd H.X H.X) ≫ v := by rw [MonObj.mul_eq_mul]
        _ = (fst H.X H.X ≫ v) * (snd H.X H.X ≫ v) := hop _ _ _
        _ = (v ⊗ₘ v) ≫ μ[G.X] := by
          rw [MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
  let i : H ⟶ G := InducedCategory.homMk (Grp.homMk v)
  exact ⟨H, i, hjo, hjc, hgc, hrange⟩

end
end DotTwoMerel

end Src_DotTwoNativeIdentityComponent

section Src_DotTwoNeronPort278

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isProper

universe u

open CategoryTheory
open AlgebraicGeometry

end OModulePresheaf_cechFinite_unit_of_isProper
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicCurves
open AlgebraicCurves.Cohomology
open AlgebraicCurves.Cohomology.Cech
open AlgebraicCurves.Cohomology.Cech.Proofs
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isProper
universe u

open CategoryTheory
open AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_unit_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    (K : V.OrderedAffineCover) : (OModulePresheaf.unit π).CechFinite K :=
  AlgebraicGeometry.OModulePresheaf.cechFinite_of_isProper _
    (AlgebraicGeometry.OModulePresheaf.isCoherent_unit π)
    (AlgebraicGeometry.OModulePresheaf.isQuasicoherent_unit π) K
end

end Src_DotTwoNeronPort278

section Src_DotTwoOriginalModelExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u
noncomputable section

def overPointIsoAddEquiv {S : Scheme.{u}} {X Y T : Over S}
    [AddCommGroup (T ⟶ X)] [AddCommGroup (T ⟶ Y)] (e : X ≅ Y)
    (hadd : ∀ a b : T ⟶ X, (a + b) ≫ e.hom = (a ≫ e.hom) + (b ≫ e.hom)) :
    (T ⟶ X) ≃+ (T ⟶ Y) := by
  apply AddEquiv.ofBijective (AddMonoidHom.mk' (fun a => a ≫ e.hom) hadd)
  constructor
  · intro a b h
    exact (cancel_mono e.hom).1 h
  · intro b
    exact ⟨b ≫ e.inv, by simp⟩

def original_modelFibrePointExtension
    {Q R F E : Type u} [CommRing Q] [CommRing R] [Field F] [Field E]
    (X : Over (Spec (CommRingCat.of Q)))
    (J : ∀ T : Over (Spec (CommRingCat.of Q)), AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : Over (Spec (CommRingCat.of Q))) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    {Y : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
    (c : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of Q))
    (b : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of Q))
    (j : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of R))
    (a : F →+* E) (ha : Spec.map (CommRingCat.ofHom a) ≫ c = b)
    (I : Over.mk (pullback.snd X.hom b) ≅ Over.mk (pullback.snd f j))
    (hI : let Gq := overRelativeGroupLaw X J hn
      let hq : Gq.IsCommutative := overRelativeGroupLaw_comm X J hn
      let _ := overFibreAddCommGroup Gq hq b (Over.mk (𝟙 _))
      let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
      ∀ x y : FibreTerminalPoint b X.hom,
        (x + y) ≫ I.hom = (x ≫ I.hom) + (y ≫ I.hom)) :
    let _ := J (Over.mk c)
    let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
    (Over.mk c ⟶ X) →+ FibreTerminalPoint j f := by
  intro JC FJ
  let Gq := overRelativeGroupLaw X J hn
  let hq : Gq.IsCommutative := overRelativeGroupLaw_comm X J hn
  let _ := J (Over.mk b)
  let _ := overFibreAddCommGroup Gq hq b (Over.mk (𝟙 _))
  let i : Over.mk b ⟶ Over.mk c := Over.homMk (Spec.map (CommRingCat.ofHom a)) ha
  exact (overPointIsoAddEquiv I hI).toAddMonoidHom.comp
    ((original_overPointFibreAddEquiv X J hn b).toAddMonoidHom.comp
      (over_precomp_add_hom X J hn i))

theorem original_modelFibrePointExtension_injective
    {Q R F E : Type u} [CommRing Q] [CommRing R] [Field F] [Field E]
    (X : Over (Spec (CommRingCat.of Q)))
    (J : ∀ T : Over (Spec (CommRingCat.of Q)), AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : Over (Spec (CommRingCat.of Q))) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    {Y : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
    (c : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of Q))
    (b : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of Q))
    (j : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of R))
    (a : F →+* E) (ha : Spec.map (CommRingCat.ofHom a) ≫ c = b)
    (I : Over.mk (pullback.snd X.hom b) ≅ Over.mk (pullback.snd f j))
    (hI : let Gq := overRelativeGroupLaw X J hn
      let hq : Gq.IsCommutative := overRelativeGroupLaw_comm X J hn
      let _ := overFibreAddCommGroup Gq hq b (Over.mk (𝟙 _))
      let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
      ∀ x y : FibreTerminalPoint b X.hom,
        (x + y) ≫ I.hom = (x ≫ I.hom) + (y ≫ I.hom)) :
    Function.Injective (original_modelFibrePointExtension X J hn G hc c b j a ha I hI) := by
  let _ := J (Over.mk b)
  let Gq := overRelativeGroupLaw X J hn
  let hq : Gq.IsCommutative := overRelativeGroupLaw_comm X J hn
  let _ := overFibreAddCommGroup Gq hq b (Over.mk (𝟙 _))
  let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
  let i : Over.mk b ⟶ Over.mk c := Over.homMk (Spec.map (CommRingCat.ofHom a)) ha
  let _ : Epi i.left := field_spec_map_epi a
  exact (overPointIsoAddEquiv I hI).injective.comp
    ((original_overPointFibreAddEquiv X J hn b).injective.comp
      (over_precomp_injective i))

end
end DotTwoMerel

end Src_DotTwoOriginalModelExtension

section Src_DotTwoProperNativeImageDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel.ProperNativeImageDraft
noncomputable section
universe u

open FlatImagePropertiesDraft


theorem exists_native_proper_image
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (H : (CommGrp (Over (Spec (CommRingCat.of (k)))))) [Smooth H.X.hom] [IsSeparated H.X.hom] [QuasiCompact H.X.hom]
    [GeometricallyConnected H.X.hom] (f : H ⟶ H)
    {B : Scheme.{u}}
    (b : pullback H.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ B)
    (j : B ⟶ pullback H.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [IsSchemeTheoreticallyDominant b]
    [IsProper (j ≫ pullback.snd H.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))]
    (e : fibreMap H.X.hom H.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      f.hom.hom.hom.left (Over.w f.hom.hom.hom) = b ≫ j) :
    ∃ (P : (CommGrp (Over (Spec (CommRingCat.of (k)))))) (a : H ⟶ P) (i : P ⟶ H),
      a ≫ i = f ∧ IsClosedImmersion i.hom.hom.hom.left ∧ IsProper P.X.hom ∧
        Smooth P.X.hom ∧ GeometricallyConnected P.X.hom ∧
        topologicalKrullDim P.X.left ≤ topologicalKrullDim B := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ : IsIntegralHom t := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    rw [IsIntegralHom.SpecMap_iff, CommRingCat.hom_ofHom, algebraMap_isIntegral_iff]
    exact Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
  let _ : QuasiCompact (f.hom.hom.hom.left ≫ H.X.hom) := by
    rw [Over.w f.hom.hom.hom]
    infer_instance
  let _ : QuasiCompact f.hom.hom.hom.left := QuasiCompact.of_comp _ H.X.hom
  obtain ⟨P, a, i, he, hi, haDom, haQc⟩ := NativeImageFormationDraft.exists_native_image H f
  let a₀ := a.hom.hom.hom.left
  let i₀ := i.hom.hom.hom.left
  let _ : IsClosedImmersion i₀ := hi
  let _ : IsSchemeTheoreticallyDominant a₀ := haDom
  let _ : QuasiCompact a₀ := haQc
  have ha : a₀ ≫ P.X.hom = H.X.hom := Over.w a.hom.hom.hom
  have hi' : i₀ ≫ H.X.hom = P.X.hom := Over.w i.hom.hom.hom
  have hf : a₀ ≫ i₀ = f.hom.hom.hom.left :=
    congrArg (fun m : H ⟶ H => m.hom.hom.hom.left) he
  have he' : fibreMap H.X.hom P.X.hom t a₀ ha ≫ fibreMap P.X.hom H.X.hom t i₀ hi' = b ≫ j := by
    have et : fibreMap H.X.hom H.X.hom t f.hom.hom.hom.left
        (Over.w f.hom.hom.hom) = b ≫ j := e
    rw [← et]
    apply pullback.hom_ext
    · simp only [Category.assoc, fibreMap_fst, fibreMap_fst_assoc, hf]
    · simp only [Category.assoc, fibreMap_snd]
  have hp := proper_of_geometric_dominant_factor H.X.hom P.X.hom H.X.hom t a₀ i₀ ha hi' b j he'
  let _ : GeometricallyReduced H.X.hom := by
    constructor
    intro E _ y Z z₁ z₂ sq
    let _ : Smooth z₂ := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
    exact isReduced_of_smooth_of_field z₂
  obtain ⟨hg, hr⟩ := geometric_properties_of_dominant H.X.hom P.X.hom a₀ ha
  let _ : GeometricallyReduced P.X.hom := hr
  let _ : IsProper P.X.hom := hp
  let _ : LocallyOfFiniteType P.X.hom := inferInstance
  let _ : GrpObj (Over.mk P.X.hom) := P.grp
  have hdim := ProperImageDimensionDraft.dim_le_of_geometric_dominant_factor
    H.X.hom P.X.hom H.X.hom t a₀ i₀ ha hi' b j he'
  exact ⟨P, a, i, he, hi, hp, smooth_of_grpObj P.X.hom, hg, hdim⟩

end
end DotTwoMerel.ProperNativeImageDraft

end Src_DotTwoProperNativeImageDraft

section Src_DotTwoTateMulFactorDraft

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel

noncomputable section

def finiteFieldTestAdditiveMap
    {k L : Type} [Field k] [CommRing L] [Algebra k L]
    {M N : CommGrp (Over (Spec (CommRingCat.of k)))} (f : M ⟶ N) :
    Additive (finiteFieldTestObj k L ⟶ M.X) →+
      Additive (finiteFieldTestObj k L ⟶ N.X) :=
  (IsMonHom.monoidHom f.hom.hom.hom (finiteFieldTestObj k L)).toAdditive

theorem finiteFieldCoeff_det_eq_of_mul_factor
    {k L : Type} [Field k] [CommRing L] [Algebra k L]
    {M N : CommGrp (Over (Spec (CommRingCat.of k)))}
    (i : M ⟶ N) [Mono i.hom.hom.hom] (f : N ⟶ M)
    (ℓ d : ℕ) [Fact ℓ.Prime] (hd : ¬ ℓ ∣ d)
    (h : ∀ x : Additive (finiteFieldTestObj k L ⟶ N.X),
      finiteFieldTestAdditiveMap i (finiteFieldTestAdditiveMap f x) = d • x)
    (σ : L →ₐ[k] L) :
    LinearMap.det ((TateModule.map ℓ (finiteFieldCoeffPointAction N σ)).baseChange ℚ_[ℓ]) =
      LinearMap.det ((TateModule.map ℓ (finiteFieldCoeffPointAction M σ)).baseChange ℚ_[ℓ]) := by
  let I := finiteFieldTestAdditiveMap i (L := L)
  let P := finiteFieldTestAdditiveMap f (L := L)
  let z : finiteFieldTestObj k L ⟶ finiteFieldTestObj k L :=
    Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (finiteFieldTest_over σ)
  have hi : Function.Injective I := by
    intro x y hxy
    apply Additive.ext
    exact (cancel_mono i.hom.hom.hom).mp hxy
  have hact (x : Additive (finiteFieldTestObj k L ⟶ M.X)) :
      I (finiteFieldCoeffPointAction M σ x) = finiteFieldCoeffPointAction N σ (I x) := by
    exact Category.assoc z x.toMul i.hom.hom.hom
  exact tateMap_det_eq_of_mul_factor I P hi d hd h _ _ hact

end

end DotTwoMerel

end Src_DotTwoTateMulFactorDraft

section Src_DotTwoTorusCoordinateOne

open AlgebraicGeometry AlgebraicGeometry.GroupSchemes
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj BigOperators
namespace DotTwoMerel
universe u
noncomputable section

theorem splitTorus_specCoordinateMap_left {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) {n : ℕ}
    (g : splitTorus k n ⟶ A) (i : Fin n) (L : Type u) [CommRing L]
    (t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) (c : Lˣ) :
    (splitTorus_specCoordinateMap A g i L t c).1 =
      (@splitTorus_coordinateMap k _ A n g L _ (torusSpecTestAlgebra t) i c).1 := by
  let _ := torusSpecTestAlgebra t
  exact castRelativePointMulEquiv_left (relativeGroupLawOfBundledCommGrp A)
    (algebraTest_torusSpecTestAlgebra t) (splitTorus_coordinateMap A g L i c)

theorem torusSpecTestAlgebra_algebraTest {k L : Type u} [CommRing k] [CommRing L]
    [Algebra k L] :
    torusSpecTestAlgebra (algebraTest (k := k) L) = ‹Algebra k L› := by
  change (Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap k L)))).hom.toAlgebra = _
  rw [Spec.preimage_map]
  change (algebraMap k L).toAlgebra = _
  exact toAlgebra_algebraMap

theorem splitTorus_tupleMap_mulSingle_eq_one {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) [IsProper A.X.hom] {n : ℕ}
    (g : splitTorus k n ⟶ A) (i : Fin n) (c : kˣ) :
    let _ := (relativeGroupLawOfBundledCommGrp A).pointGroup (algebraTest (k := k) k)
    splitTorus_tupleMap A g k (Pi.mulSingle (M := fun _ : Fin n => kˣ) i c) = 1 := by
  let G := relativeGroupLawOfBundledCommGrp A
  let t₀ := algebraTest (k := k) k
  let id₀ := 𝟙 (Spec (CommRingCat.of k))
  have hα : torusSpecTestAlgebra id₀ = (inferInstance : Algebra k k) :=
    (congrArg (fun t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) =>
      torusSpecTestAlgebra t) (algebraTest_id k).symm).trans
      (torusSpecTestAlgebra_algebraTest (k := k) (L := k))
  have h := proper_units_family_base_point_eq_one G
    (splitTorus_specCoordinateMap A g i) (splitTorus_specCoordinateMap_natural A g i) c
  have hrecover : (splitTorus_specCoordinateMap A g i k id₀ c).1 =
      (splitTorus_coordinateMap A g k i c).1 :=
    (splitTorus_specCoordinateMap_left A g i k id₀ c).trans
      (congrArg (fun α : Algebra k k => (@splitTorus_coordinateMap k _ A n g k _ α i c).1) hα)
  have hone : (G.one id₀).1 = (G.one t₀).1 :=
    congrArg (fun t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) =>
      (G.one t).1) (algebraTest_id k).symm
  apply Subtype.ext
  exact hrecover.symm.trans ((congrArg Subtype.val h).trans hone)

theorem splitTorus_tupleMap_eq_one {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) [IsProper A.X.hom] {n : ℕ}
    (g : splitTorus k n ⟶ A) (u : Fin n → kˣ) :
    let _ := (relativeGroupLawOfBundledCommGrp A).pointGroup (algebraTest (k := k) k)
    splitTorus_tupleMap A g k u = 1 := by
  let _ := relativePointCommGroup (relativeGroupLawOfBundledCommGrp A)
    (relativeGroupLawOfBundledCommGrp_comm A) (algebraTest (k := k) k)
  rw [← Finset.univ_prod_mulSingle u, map_prod]
  simp only [splitTorus_tupleMap_mulSingle_eq_one, Finset.prod_const_one]

end
end DotTwoMerel

end Src_DotTwoTorusCoordinateOne
