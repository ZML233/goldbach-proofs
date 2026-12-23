import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Conj
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.RingHom.Finite
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M060
import Conjectures.Erdos.MerelMaximalWeil.M061
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M072
import Conjectures.Erdos.MerelMaximalWeil.M077
import Conjectures.Erdos.MerelMaximalWeil.M078
import Conjectures.Erdos.MerelMaximalWeil.M079

section Src_DotTwoFieldPointInjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u
noncomputable section

theorem field_spec_map_epi {F E : Type u} [Field F] [Field E] (a : F →+* E) :
    Epi (Spec.map (CommRingCat.ofHom a)) := by
  let j := Spec.map (CommRingCat.ofHom a)
  let _ : Flat j := (Flat.SpecMap_iff (f := CommRingCat.ofHom a)).2
    (RingHom.Flat.of_isField (Field.toIsField F) a)
  let _ : Surjective j := ⟨fun y => ⟨IsLocalRing.closedPoint E, Subsingleton.elim _ y⟩⟩
  exact Flat.epi_of_flat_of_surjective j

theorem over_precomp_injective {B : Scheme.{u}} {X U T : Over B}
    (i : U ⟶ T) [Epi i.left] : Function.Injective (fun p : T ⟶ X => i ≫ p) := by
  intro x y h
  apply Over.OverMorphism.ext
  apply (cancel_epi i.left).1
  exact congrArg (fun p : U ⟶ X => p.left) h

def over_precomp_add_hom {B : Scheme.{u}} (X : Over B)
    (J : ∀ T : Over B, AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : Over B) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    {U T : Over B} (i : U ⟶ T) :
    let _ := J T
    let _ := J U
    (T ⟶ X) →+ (U ⟶ X) := by
  let _ := J T
  let _ := J U
  exact AddMonoidHom.mk' (fun p => i ≫ p) (hn U T i)

def original_overPointAddEquiv {Q : Type u} [CommRing Q]
    (X : Over (Spec (CommRingCat.of Q)))
    (J : ∀ T : Over (Spec (CommRingCat.of Q)), AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : Over (Spec (CommRingCat.of Q))) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of Q)) :
    let Gq := overRelativeGroupLaw X J hn
    let _ := J (Over.mk t)
    let _ := Gq.pointGroup t
    (Over.mk t ⟶ X) ≃+ Additive (SchemeHomOver t X.hom) := by
  intro Gq JT rt
  exact {
    toEquiv := (overPointEquiv X (Over.mk t)).symm.trans Additive.ofMul
    map_add' := fun _ _ => rfl }

def original_overPointFibreAddEquiv {Q : Type u} [CommRing Q]
    (X : Over (Spec (CommRingCat.of Q)))
    (J : ∀ T : Over (Spec (CommRingCat.of Q)), AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : Over (Spec (CommRingCat.of Q))) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of Q)) :
    let Gq := overRelativeGroupLaw X J hn
    let hc : Gq.IsCommutative := overRelativeGroupLaw_comm X J hn
    let _ := J (Over.mk t)
    let _ := overFibreAddCommGroup Gq hc t (Over.mk (𝟙 _))
    (Over.mk t ⟶ X) ≃+ FibreTerminalPoint t X.hom := by
  intro Gq hc JT FT
  let _ := Gq.pointGroup t
  exact (original_overPointAddEquiv X J hn t).trans (fibreTerminalAddEquiv Gq hc t).symm

end
end DotTwoMerel

end Src_DotTwoFieldPointInjection

section Src_DotTwoGenericFibreTestPointEquivDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel

universe u

noncomputable section

def relativeTestPoints_retagAddEquiv {R : Type u} [CommRing R] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    {a b : T ⟶ Spec (CommRingCat.of R)} (h : a = b) :
    RelativeTestPoints L hc a ≃+ RelativeTestPoints L hc b := by
  subst b
  exact AddEquiv.refl _

theorem relativeTestPoints_retagAddEquiv_coe {R : Type u} [CommRing R] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    {a b : T ⟶ Spec (CommRingCat.of R)} (h : a = b) (x : RelativeTestPoints L hc a) :
    (relativeTestToPoint (relativeTestPoints_retagAddEquiv L hc h x)).1 =
      (relativeTestToPoint x).1 := by
  subst b
  rfl

section Fibre

variable {R K Ω : Type u} [CommRing R] [CommRing K] [CommRing Ω] [Algebra K Ω]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
variable (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
variable (i : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))


def baseChangeAlgPoints_relativeTestAddEquiv : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange i L) (RelativeGroupLaw.IsCommutative.baseChange i hc) Ω) ≃+ RelativeTestPoints L hc ((Spec.algebraMap K Ω) ≫ i) := by
  let hi : (L.baseChange i).IsCommutative := RelativeGroupLaw.IsCommutative.baseChange i hc
  let p : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange i L) (RelativeGroupLaw.IsCommutative.baseChange i hc) Ω) ≃ SchemeHomOver (Spec.algebraMap K Ω) (RelativeGroupLaw.baseChangeStr i f) :=
    RelativeGroupLaw.AlgPoints.equivPoint (L := L.baseChange i) (hc := hi) (T := Ω)
  let q : SchemeHomOver (Spec.algebraMap K Ω) (RelativeGroupLaw.baseChangeStr i f) ≃ SchemeHomOver ((Spec.algebraMap K Ω) ≫ i) f :=
    RelativeGroupLaw.baseChangePointEquiv i (Spec.algebraMap K Ω)
  let retag : SchemeHomOver ((Spec.algebraMap K Ω) ≫ i) f ≃ RelativeTestPoints L hc ((Spec.algebraMap K Ω) ≫ i) :=
    Additive.ofMul
  refine { toEquiv := p.trans (q.trans retag), map_add' := ?_ }
  intro x y
  change RelativeGroupLaw.baseChangePointToBase i (RelativeGroupLaw.AlgPoints.toPoint (x + y)) =
    L.mul ((Spec.algebraMap K Ω) ≫ i) (RelativeGroupLaw.baseChangePointToBase i (RelativeGroupLaw.AlgPoints.toPoint x))
      (RelativeGroupLaw.baseChangePointToBase i (RelativeGroupLaw.AlgPoints.toPoint y))
  rw [RelativeGroupLaw.AlgPoints.toPoint_add]
  exact RelativeGroupLaw.baseChangePointToBase_mul i L (Spec.algebraMap K Ω) _ _

theorem baseChangeAlgPoints_relativeTestAddEquiv_coe (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange i L) (RelativeGroupLaw.IsCommutative.baseChange i hc) Ω)) :
    (relativeTestToPoint (baseChangeAlgPoints_relativeTestAddEquiv L hc i x)).1 =
      (RelativeGroupLaw.AlgPoints.toPoint x).1 ≫ pullback.fst f i := rfl

end Fibre
end
end DotTwoMerel

end Src_DotTwoGenericFibreTestPointEquivDraft

section Src_DotTwoModelReceiver

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u

theorem model_receiver_of_good_model
    {R Q K M : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field Q] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M]
    {X A : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    {q : A ⟶ Spec (CommRingCat.of Q)}
    [Smooth f] [IsProper f] [GeometricallyConnected f] [Smooth q]
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (Gq : RelativeGroupLaw Q q)
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Q))
    (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅ pullback q b)
    (g : ℕ) (hg : topologicalKrullDim A = g)
    (p : ℕ) (hp : p.Prime) [CharP (IsLocalRing.ResidueField R) p]
    (ι : let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
      let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
      M →+ FibreTerminalPoint j f)
    (hi : Function.Injective ι) :
    let k := IsLocalRing.ResidueField R
    let B := Spec (CommRingCat.of k)
    ∃ (Y : Over B) (J : ∀ T : Over B, AddCommGroup (T ⟶ Y)),
      IsProper Y.hom ∧ Smooth Y.hom ∧ GeometricallyConnected Y.hom ∧
      (∀ (T U : Over B) (m : T ⟶ U) (x y : U ⟶ Y),
        m ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (m ≫ x) (m ≫ y)) ∧
      topologicalKrullDim Y.left = g ∧
      let _ := J (Over.mk (𝟙 B))
      ∃ ρ : M →+ (Over.mk (𝟙 B) ⟶ Y),
        ∀ x : M, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ x = 0 → x = 0 := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
  let _ := overFibreAddCommGroup G hc r (Over.mk (𝟙 _))
  obtain ⟨hprop, hsm, hconn, hnat, hdim⟩ :=
    model_special_fibre_bundle G hc Gq j b r e g hg
  refine ⟨Over.mk (pullback.snd f r), overFibreAddCommGroup G hc r,
    hprop, hsm, hconn, hnat, hdim, (properFibreSpecializationHom (K := K) G hc).comp ι, ?_⟩
  intro x _hx hcx hρ
  have hnx : addOrderOf x • ι x = 0 := by
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have hzero := properFibreSpecializationHom_kernel (K := K) G hc (addOrderOf x)
    (natCast_isUnit_of_coprime_residue_char p (addOrderOf x) hp hcx) (ι x) hnx hρ
  exact hi (hzero.trans (map_zero ι).symm)
end DotTwoMerel

end Src_DotTwoModelReceiver

section Src_DotTwoNeronNativeExtension

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
universe u v
noncomputable section

theorem isMonHom_of_generic_and_smooth_test_inj
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    [CartesianMonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (A : CommGrp C) (f : A.X ⟶ A.X)
    (w : F.mapCommGrp.obj A ⟶ F.mapCommGrp.obj A)
    (hf : F.map f = w.hom.hom.hom)
    (hOne : Function.Injective (F.map : ((𝟙_ C) ⟶ A.X) → _))
    (hMul : Function.Injective (F.map : ((A.X ⊗ A.X) ⟶ A.X) → _)) :
    IsMonHom f := by
  let _ : GrpObj (F.obj A.X) := (F.mapCommGrp.obj A).grp
  let w' : F.obj A.X ⟶ F.obj A.X := w.hom.hom.hom
  let _ : IsMonHom w' := w.hom.hom.isMonHom_hom
  have hp (x y : (A.X ⊗ A.X) ⟶ A.X) :
      (x * y) ≫ f = (x ≫ f) * (y ≫ f) := by
    apply hMul
    simp only [Functor.map_comp, Functor.map_mul, hf]
    exact MonObj.mul_comp (F.map x) (F.map y) w'
  constructor
  · rw [MonObj.one_eq_one A.X]
    apply hOne
    simp only [Functor.map_comp, Functor.map_one, hf]
    exact MonObj.one_comp w'
  · calc
      μ[A.X] ≫ f = (fst A.X A.X * snd A.X A.X) ≫ f :=
        congrArg (fun p : (A.X ⊗ A.X) ⟶ A.X => p ≫ f) (MonObj.mul_eq_mul A.X)
      _ = (fst A.X A.X ≫ f) * (snd A.X A.X ≫ f) := hp _ _
      _ = (f ⊗ₘ f) ≫ μ[A.X] := by
        rw [MonObj.mul_eq_mul A.X, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]

theorem mapCommGrp_end_bijective_of_smooth_test
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    [CartesianMonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (A : CommGrp C)
    (hA : Function.Bijective (F.map : (A.X ⟶ A.X) → _))
    (hOne : Function.Injective (F.map : ((𝟙_ C) ⟶ A.X) → _))
    (hMul : Function.Injective (F.map : ((A.X ⊗ A.X) ⟶ A.X) → _)) :
    Function.Bijective (F.mapCommGrp.mapEnd (X := A)) := by
  constructor
  · intro x y h
    apply End.ext
    apply CommGrp.hom_ext
    apply hA.1
    exact congrArg (fun z : End (F.mapCommGrp.obj A) => z.asHom.hom.hom.hom) h
  · intro z
    obtain ⟨f, hf⟩ := hA.2 z.asHom.hom.hom.hom
    let _ : IsMonHom f := isMonHom_of_generic_and_smooth_test_inj F A f z.asHom hf hOne hMul
    refine ⟨End.of (InducedCategory.homMk (Grp.homMk f)), ?_⟩
    apply End.ext
    apply CommGrp.hom_ext
    exact hf

def neronEndRestrictionEquiv
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    [CartesianMonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (A : CommGrp C) (Aη : CommGrp D)
    (e : F.mapCommGrp.obj A ≅ Aη)
    (hA : Function.Bijective (F.map : (A.X ⟶ A.X) → _))
    (hOne : Function.Injective (F.map : ((𝟙_ C) ⟶ A.X) → _))
    (hMul : Function.Injective (F.map : ((A.X ⊗ A.X) ⟶ A.X) → _)) :
    End A ≃* End Aη :=
  (MulEquiv.ofBijective (F.mapCommGrp.mapEnd (X := A))
    (mapCommGrp_end_bijective_of_smooth_test F A hA hOne hMul)).trans e.conj

def nativeGroupEndProduct {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    {A : CommGrp C} (x y : End A) : End A :=
  End.of (InducedCategory.homMk (x.asHom.hom * y.asHom.hom))

theorem nativeGroupEndProduct_hom {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    {A : CommGrp C} (x y : End A) :
    (nativeGroupEndProduct x y).asHom.hom.hom.hom =
      x.asHom.hom.hom.hom * y.asHom.hom.hom.hom := by
  change (x.asHom.hom * y.asHom.hom).hom.hom = _
  rw [Grp.Hom.hom_mul, Mon.Hom.hom_mul]

theorem mapCommGrp_end_product
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    [CartesianMonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {A : CommGrp C} (x y : End A) :
    (F.mapCommGrp.mapEnd (X := A)) (nativeGroupEndProduct x y) =
      nativeGroupEndProduct ((F.mapCommGrp.mapEnd (X := A)) x) ((F.mapCommGrp.mapEnd (X := A)) y) := by
  apply End.ext
  apply CommGrp.hom_ext
  rw [nativeGroupEndProduct_hom]
  let _ : GrpObj (F.obj A.X) := (F.mapCommGrp.obj A).grp
  change F.map (nativeGroupEndProduct x y).asHom.hom.hom.hom =
    F.map x.asHom.hom.hom.hom * F.map y.asHom.hom.hom.hom
  rw [nativeGroupEndProduct_hom, Functor.map_mul]
  rfl

theorem nativeGroup_conj_product {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    {A B : CommGrp C} (e : A ≅ B) (x y : End A) :
    e.conj (nativeGroupEndProduct x y) =
      nativeGroupEndProduct (e.conj x) (e.conj y) := by
  apply End.ext
  apply CommGrp.hom_ext
  rw [nativeGroupEndProduct_hom]
  change e.inv.hom.hom.hom ≫ (nativeGroupEndProduct x y).asHom.hom.hom.hom ≫ e.hom.hom.hom.hom =
    (e.inv.hom.hom.hom ≫ x.asHom.hom.hom.hom ≫ e.hom.hom.hom.hom) *
    (e.inv.hom.hom.hom ≫ y.asHom.hom.hom.hom ≫ e.hom.hom.hom.hom)
  rw [nativeGroupEndProduct_hom, MonObj.mul_comp, MonObj.comp_mul]

theorem neronEndRestrictionEquiv_product
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    [CartesianMonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (A : CommGrp C) (Aη : CommGrp D)
    (e : F.mapCommGrp.obj A ≅ Aη)
    (hA : Function.Bijective (F.map : (A.X ⟶ A.X) → _))
    (hOne : Function.Injective (F.map : ((𝟙_ C) ⟶ A.X) → _))
    (hMul : Function.Injective (F.map : ((A.X ⊗ A.X) ⟶ A.X) → _))
    (x y : End A) :
    neronEndRestrictionEquiv F A Aη e hA hOne hMul (nativeGroupEndProduct x y) =
      nativeGroupEndProduct (neronEndRestrictionEquiv F A Aη e hA hOne hMul x)
        (neronEndRestrictionEquiv F A Aη e hA hOne hMul y) := by
  change e.conj ((F.mapCommGrp.mapEnd (X := A)) (nativeGroupEndProduct x y)) =
    nativeGroupEndProduct (e.conj ((F.mapCommGrp.mapEnd (X := A)) x))
      (e.conj ((F.mapCommGrp.mapEnd (X := A)) y))
  rw [mapCommGrp_end_product, nativeGroup_conj_product]

theorem neronEndRestrictionEquiv_symm_product
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    [CartesianMonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (A : CommGrp C) (Aη : CommGrp D)
    (e : F.mapCommGrp.obj A ≅ Aη)
    (hA : Function.Bijective (F.map : (A.X ⟶ A.X) → _))
    (hOne : Function.Injective (F.map : ((𝟙_ C) ⟶ A.X) → _))
    (hMul : Function.Injective (F.map : ((A.X ⊗ A.X) ⟶ A.X) → _))
    (x y : End Aη) :
    let E := neronEndRestrictionEquiv F A Aη e hA hOne hMul
    E.symm (nativeGroupEndProduct x y) = nativeGroupEndProduct (E.symm x) (E.symm y) := by
  let E := neronEndRestrictionEquiv F A Aη e hA hOne hMul
  apply E.injective
  rw [MulEquiv.apply_symm_apply, neronEndRestrictionEquiv_product,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end
end DotTwoMerel

end Src_DotTwoNeronNativeExtension

section Src_DotTwoNeronPort232

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_forall_integral

universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace Driver

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

theorem cechFinite_of_supportedIn_empty (π : V ⟶ Spec (.of R)) [IsSeparated π] (K :
    V.OrderedAffineCover)
    (F : OModulePresheaf π) {Y : Closeds V} (hY : (Y : Set V) = ∅) (hFs : F.SupportedIn Y) :
      F.CechFinite K := by
  have hCF : ∀ q, Subsingleton (F.cochain K q) := fun q =>
    ⟨fun a b => funext fun s => @Subsingleton.elim _
      (hFs ⟨_, Scheme.OrderedAffineCover.isAffineOpen_inter π K s⟩ (
        by rw [hY]; exact Set.inter_empty _)) _ _⟩
  rw [OModulePresheaf.cechFinite_iff]
  refine ⟨?_, fun i => ?_⟩
  · have := hCF 0; infer_instance
  · have := hCF (i + 1); infer_instance

end AlgebraicGeometry.OModulePresheaf.Driver

end OModulePresheaf_cechFinite_of_forall_integral
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_forall_integral
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open AlgebraicGeometry.OModulePresheaf.Driver in
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_of_forall_integral
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    (K : V.OrderedAffineCover)
    (hInt : ∀ Z₀ : TopologicalSpace.Closeds V, (Z₀ : Set V).Nonempty →
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme →
      (∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
        G.CechFinite K) →
      (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
        Z₀).subschemeι).CechFinite K) :
    ∀ (Y : TopologicalSpace.Closeds V) (F : OModulePresheaf π),
      F.IsCoherent → F.IsQuasicoherent → F.SupportedIn Y → F.CechFinite K := by
  have : IsSeparated π := inferInstance
  have : IsNoetherian V := LocallyOfFiniteType.isNoetherian π
  have : IsLocallyNoetherian V := inferInstance
  intro Y
  induction Y using WellFoundedLT.induction with
  | _ Y ihY =>
  intro F hFc hFq hFs
  by_cases hYne : (Y : Set V).Nonempty
  · have hStep : ∀ F' : OModulePresheaf π, F'.IsCoherent → F'.IsQuasicoherent → F'.SupportedIn Y →
        OModulePresheaf.IdealAnnihilates π (Scheme.IdealSheafData.vanishingIdeal Y) F' →
          F'.CechFinite K := by
      intro F' hFc' hFq' hFs' hAnn'
      obtain ⟨S⟩ := AlgebraicGeometry.OModulePresheaf.hasDevissageStep π F' hFc' hFq' Y hYne hFs'
        hAnn'
      have hG₃ : S.G₃.CechFinite K := ihY S.Z₁ S.Z₁_lt S.G₃ S.isCoherent_G₃ S.isQuasicoherent_G₃
        S.supportedIn_G₃
      have hCP : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal
        S.Z₀).subschemeι S.H).CechFinite K := by
        rcases lt_or_eq_of_le S.Z₀_le with hlt | heq
        · exact ihY S.Z₀ hlt _ S.isCoherent_pushforward S.isQuasicoherent_pushforward
            S.supportedIn_pushforward
        · have ih0 : ∀ Y' < S.Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent →
              G.SupportedIn Y' →
              G.CechFinite K := fun Y' hY' => ihY Y' (heq ▸ hY')
          exact AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_of_isIntegral_of_ih π K
            S.Z₀_nonempty
            S.isIntegral (hInt S.Z₀ S.Z₀_nonempty S.isIntegral ih0) ih0 S.H S.isCoherent_pushforward
            S.isQuasicoherent_pushforward
      exact AlgebraicGeometry.OModulePresheaf.cechFinite_of_affSES_mid S.ses K hCP hG₃
    exact AlgebraicGeometry.OModulePresheaf.cechFinite_of_forall_cechFinite_idealPowQuot π K Y F
      hFc hFq hFs fun k =>
      hStep _ (AlgebraicGeometry.OModulePresheaf.isCoherent_idealPowQuot π _ F k hFc)
        (AlgebraicGeometry.OModulePresheaf.isQuasicoherent_idealPowQuot π _ F k hFq)
        (AlgebraicGeometry.OModulePresheaf.supportedIn_idealPowQuot π _ F k hFs)
        (AlgebraicGeometry.OModulePresheaf.idealAnnihilates_idealPowQuot π _ F k)
  · exact cechFinite_of_supportedIn_empty π K F (Set.not_nonempty_iff_eq_empty.mp hYne) hFs
end
end ProofImplementation

end Src_DotTwoNeronPort232

section Src_DotTwoNeronPort267

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf.Leray
namespace AlgebraicCurves.Cohomology.Sheaves.Proofs
namespace OModulePresheaf_Leray_supportedIn_relHPresheaf_chow

noncomputable section

universe u

open CategoryTheory
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace Leray

private noncomputable local instance s5GradedAlgebra1 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

section Local

variable {R : Type u} [CommRing R]

theorem res_res' {V : Scheme.{u}} {O₁ O₂ O₃ : V.Opens} (h12 : O₁ ≤ O₂) (h23 : O₂ ≤ O₃) (x : Γ(V,
    O₃)) :
    (V.presheaf.map (homOfLE h12).op).hom ((V.presheaf.map (homOfLE h23).op).hom x)
      = (V.presheaf.map (homOfLE (h12.trans h23)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]; rfl

theorem res_refl' {V : Scheme.{u}} {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) :
    (V.presheaf.map (homOfLE h).op).hom x = x := by
  have : (homOfLE h : O ⟶ O) = 𝟙 O := rfl
  rw [this, op_id, V.presheaf.map_id]; rfl

theorem algebraOfHom_compat {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R)) (W : V.Opens) :
    ∀ c, letI := Scheme.TwoAffineOpenCover.algebraOfHom π W
      algebraMap R Γ(V, W) c = (V.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
        (π.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) :=
  fun _ => rfl

theorem specMap_algebraMap_eq_fromSpec_comp {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ f := by
  let := Scheme.TwoAffineOpenCover.algebraOfHom f U
  have halg : CommRingCat.ofHom (algebraMap R Γ(X, U))
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U (le_top : U ≤ f ⁻¹ᵁ ⊤) := rfl
  rw [halg, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (CommRingCat.of R))) hU
      (le_top : U ≤ f ⁻¹ᵁ ⊤)]

theorem isNoeth_of_proper [IsNoetherianRing R] {V : Scheme.{u}}
    (π : V ⟶ Spec (CommRingCat.of R)) [IsProper π] : IsNoetherian V := by
  have : LocallyOfFiniteType π := inferInstance
  have : IsLocallyNoetherian (Spec (CommRingCat.of R)) := inferInstance
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

end Local

section RelHPresheafChow

variable {R : Type u} [CommRing R] {Z : Scheme.{u}}
variable (πZ : Z ⟶ Spec (CommRingCat.of R)) (D : ChowDatumProj πZ)

theorem preimage_isAffineOpen {W : Z.Opens} (hW : IsAffineOpen W)
    (hWU : W ≤ D.U) : IsAffineOpen ((Opens.map D.p.base).obj W) := by
  have : IsAffine (W : Scheme.{u}) := hW
  have : IsAffine (Limits.pullback D.p W.ι) :=
    IsAffine.of_isIso ((Limits.pullback.congrHom rfl (Z.homOfLE_ι hWU).symm).hom ≫
      (Limits.pullbackLeftPullbackSndIso D.p D.U.ι (Z.homOfLE hWU)).inv ≫
      Limits.pullback.snd _ _)
  exact .of_isIso (isPullback_morphismRestrict D.p W).flip.isoPullback.hom

theorem supportedIn_relHPresheaf_chow' [IsSeparated πZ] (b : ℕ) (hb : 1 ≤ b) :
    (relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) b).SupportedIn
      ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ := by
  have : IsSeparated (D.p ≫ πZ) := inferInstance
  let : ∀ O : D.V'.Opens, Module R Γ(D.V', O) := Scheme.OrderedAffineCoverOf.moduleSections (D.p ≫
    πZ)
  set K' := ProjSpace.stdCoverPullback D.ιN
  intro W hW
  have hWU : (W : Z.Opens) ≤ D.U := fun x hx =>
    not_not.mp fun hc => (Set.ext_iff.mp hW x).mp ⟨hx, hc⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  have haffpW : IsAffineOpen ((Opens.map D.p.base).obj (W : Z.Opens)) :=
    preimage_isAffineOpen πZ D W.2 hWU
  have hacy := Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen (D.p ≫ πZ)
    (restrictToPreimage D.p πZ K' W.2) haffpW b'
  have hsub : Subsingleton ((restrictToPreimage D.p πZ K' W.2).HSucc (D.p ≫ πZ) b') :=
    Submodule.Quotient.subsingleton_iff.mpr
      (Submodule.eq_top_iff'.mpr fun z => hacy z.2)
  obtain ⟨e⟩ := (nonempty_relHPresheaf_obj_equiv_of_isAffineOpen D.p πZ K' W.2).2 b'
  exact e.toEquiv.subsingleton_congr.mpr hsub

end RelHPresheafChow

end AlgebraicGeometry.OModulePresheaf.Leray

private noncomputable local instance s5GradedAlgebra2 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)
end
end OModulePresheaf_Leray_supportedIn_relHPresheaf_chow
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
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_supportedIn_relHPresheaf_chow
universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

private noncomputable local instance s5GradedAlgebra2_r5 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)
theorem AlgebraicGeometry.OModulePresheaf.Leray.supportedIn_relHPresheaf_chow {R : Type u}
    [CommRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsSeparated πZ] (D : ChowDatumProj πZ) (b : ℕ) (hb :
      1 ≤ b) :
    (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) b).SupportedIn
      ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ :=
  AlgebraicGeometry.OModulePresheaf.Leray.supportedIn_relHPresheaf_chow' πZ D b hb
end

end Src_DotTwoNeronPort267

section Src_DotTwoRelativeNativeMarkDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
namespace RelativeNativeMarkDraft

noncomputable section

universe u v

theorem isMonHom_of_pointwise_mul
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    {A B : C} [GrpObj A] [GrpObj B] (f : A ⟶ B)
    (hf : ∀ (T : C) (x y : T ⟶ A), (x * y) ≫ f = (x ≫ f) * (y ≫ f)) :
    IsMonHom f := by
  constructor
  · let m : ((𝟙_ C) ⟶ A) →* ((𝟙_ C) ⟶ B) :=
      MonoidHom.mk' (fun x => x ≫ f) (hf (𝟙_ C))
    change η[A] ≫ f = η[B]
    rw [MonObj.one_eq_one A, MonObj.one_eq_one B]
    exact m.map_one
  · calc
      μ[A] ≫ f = (fst A A * snd A A) ≫ f := by rw [MonObj.mul_eq_mul]
      _ = (fst A A ≫ f) * (snd A A ≫ f) := hf _ _ _
      _ = (f ⊗ₘ f) ≫ μ[B] := by
        rw [MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]

def nativeOfLaw {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hL : L.IsCommutative) : CommGrp (Over (Spec (CommRingCat.of R))) := by
  letI : GrpObj (Over.mk f) := L.grpObjOverMk
  letI : IsCommMonObj (Over.mk f) := L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr hL
  exact ⟨Over.mk f⟩

theorem bundledPoint_mul {R : Type u} [CommRing R]
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (T : Over (Spec (CommRingCat.of R))) (x y : T ⟶ A.X) :
    overHomEquivSchemeHomOver T A.X.hom (x * y) =
      (relativeGroupLawOfBundledCommGrp A).mul T.hom
        (overHomEquivSchemeHomOver T A.X.hom x)
        (overHomEquivSchemeHomOver T A.X.hom y) := by
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  change overHomToSchemeHomOver (x * y) =
    overHomToSchemeHomOver
      (schemeHomOverToOverHom (overHomToSchemeHomOver x) *
       schemeHomOverToOverHom (overHomToSchemeHomOver y))
  simp only [schemeHomOverToOverHom_overHomToSchemeHomOver]

theorem bundledPoint_one {R : Type u} [CommRing R]
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (T : Over (Spec (CommRingCat.of R))) :
    overHomEquivSchemeHomOver T A.X.hom (1 : T ⟶ A.X) =
      (relativeGroupLawOfBundledCommGrp A).one T.hom := rfl

theorem pulledPoint_mul
    {R R' : Type u} [CommRing R] [CommRing R'] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hL : L.IsCommutative) (q : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    (T : Over (Spec (CommRingCat.of R')))
    (x y : T ⟶ ((Over.pullback q).mapCommGrp.obj (nativeOfLaw L hL)).X) :
    overHomEquivSchemeHomOver T (pullback.snd f q) (x * y) =
      (L.baseChange q).mul T.hom
        (overHomEquivSchemeHomOver T (pullback.snd f q) x)
        (overHomEquivSchemeHomOver T (pullback.snd f q) y) := by
  let N := nativeOfLaw L hL
  let Nq := (Over.pullback q).mapCommGrp.obj N
  let T0 := (Over.map q).obj T
  let E : (T0 ⟶ N.X) ≃* (T ⟶ Nq.X) :=
    adjunctionPointMulEquiv (Over.mapPullbackAdj q) N T
  let D := overHomEquivSchemeHomOver T (pullback.snd f q)
  let D0 := overHomEquivSchemeHomOver T0 f
  have hE (z : T ⟶ Nq.X) :
      RelativeGroupLaw.baseChangePointToBase q (D z) = D0 (E.symm z) := by
    obtain ⟨w, rfl⟩ := E.surjective z
    rw [MulEquiv.symm_apply_apply]
    apply Subtype.ext
    change (((Over.mapPullbackAdj q).homEquiv T N.X) w).left ≫ pullback.fst f q = w.left
    simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
    exact pullback.lift_fst _ _ _
  apply (RelativeGroupLaw.baseChangePointEquiv (f := f) q T.hom).injective
  change RelativeGroupLaw.baseChangePointToBase q (D (x * y)) =
    RelativeGroupLaw.baseChangePointToBase q ((L.baseChange q).mul T.hom (D x) (D y))
  rw [RelativeGroupLaw.baseChangePointToBase_mul, hE, hE, hE, map_mul]
  exact L.overHomEquivSchemeHomOver_mul T0 (E.symm x) (E.symm y)

def nativeMark
    {R R' : Type u} [CommRing R] [CommRing R'] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hL : L.IsCommutative) (q : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    (A : CommGrp (Over (Spec (CommRingCat.of R'))))
    (e : SchemeHomOver (pullback.snd f q) A.X.hom) [heIso : IsIso e.1]
    (he : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
      (x y : SchemeHomOver t (pullback.snd f q)),
      NeronModelInfra.schemeHomOverComp ((L.baseChange q).mul t x y) e =
        (relativeGroupLawOfBundledCommGrp A).mul t
          (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y e)) :
    (Over.pullback q).mapCommGrp.obj (nativeOfLaw L hL) ≅ A := by
  let Nq := (Over.pullback q).mapCommGrp.obj (nativeOfLaw L hL)
  letI : GrpObj Nq.X := Nq.grp
  letI : GrpObj A.X := A.grp
  let es : pullback f q ≅ A.X.left := @asIso Scheme.{u} _ _ _ e.1 heIso
  let E : Nq.X ≅ A.X := Over.isoMk es e.2
  have hE : E.hom.left = e.1 := rfl
  have hop (T : Over (Spec (CommRingCat.of R'))) (x y : T ⟶ Nq.X) :
      (x * y) ≫ E.hom = (x ≫ E.hom) * (y ≫ E.hom) := by
    let D := overHomEquivSchemeHomOver T (pullback.snd f q)
    let D' := overHomEquivSchemeHomOver T A.X.hom
    have hpost (z : T ⟶ Nq.X) :
        D' (z ≫ E.hom) = NeronModelInfra.schemeHomOverComp (D z) e := by
      apply Subtype.ext
      change z.left ≫ E.hom.left = z.left ≫ e.1
      rw [hE]
    have hx : D (x * y) = (L.baseChange q).mul T.hom (D x) (D y) :=
      pulledPoint_mul L hL q T x y
    apply D'.injective
    change D' ((x * y) ≫ E.hom) = D' ((x ≫ E.hom) * (y ≫ E.hom))
    rw [hpost, hx, show D' ((x ≫ E.hom) * (y ≫ E.hom)) =
      (relativeGroupLawOfBundledCommGrp A).mul T.hom
        (D' (x ≫ E.hom)) (D' (y ≫ E.hom)) from bundledPoint_mul A T _ _, hpost, hpost]
    exact he T.hom (D x) (D y)
  letI : IsMonHom E.hom := isMonHom_of_pointwise_mul E.hom hop
  exact CommGrp.mkIso' E

theorem nativeMark_hom_left
    {R R' : Type u} [CommRing R] [CommRing R'] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hL : L.IsCommutative) (q : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    (A : CommGrp (Over (Spec (CommRingCat.of R'))))
    (e : SchemeHomOver (pullback.snd f q) A.X.hom) [IsIso e.1]
    (he : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
      (x y : SchemeHomOver t (pullback.snd f q)),
      NeronModelInfra.schemeHomOverComp ((L.baseChange q).mul t x y) e =
        (relativeGroupLawOfBundledCommGrp A).mul t
          (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y e)) :
    (nativeMark L hL q A e he).hom.hom.hom.hom.left = e.1 := by
  unfold nativeMark
  rfl

theorem nativeGenericRestriction_bijective
    {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (N : CommGrp (Over (Spec (CommRingCat.of R))))
    (hN : ∀ (Y : Scheme.{u}) (t : Y ⟶ Spec (CommRingCat.of R)), Smooth t →
      Function.Bijective (genericFibreRestrict R K N.X.hom t))
    (T : Over (Spec (CommRingCat.of R))) (hT : Smooth T.hom) :
    Function.Bijective ((Over.pullback (specGenericFibreInclusion R K)).map :
      (T ⟶ N.X) → _) := by
  let j := specGenericFibreInclusion R K
  let D0 := overHomEquivSchemeHomOver T N.X.hom
  let D1 := overHomEquivSchemeHomOver ((Over.pullback j).obj T) (pullback.snd N.X.hom j)
  have hf (x : T ⟶ N.X) :
      D1 ((Over.pullback j).map x) = genericFibreRestrict R K N.X.hom T.hom (D0 x) :=
    Subtype.ext rfl
  have hc := D1.symm.bijective.comp ((hN T.left T.hom hT).comp D0.bijective)
  have heq : ((Over.pullback j).map : (T ⟶ N.X) → _) =
      (fun x => D1.symm (genericFibreRestrict R K N.X.hom T.hom (D0 x))) := by
    funext x
    rw [← hf, Equiv.symm_apply_apply]
  rw [heq]
  exact hc

theorem nativeMarkedGenericRestriction_bijective
    {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (N : CommGrp (Over (Spec (CommRingCat.of R))))
    (A : CommGrp (Over (Spec (CommRingCat.of K))))
    (e : (Over.pullback (specGenericFibreInclusion R K)).mapCommGrp.obj N ≅ A)
    (hN : ∀ (Y : Scheme.{u}) (t : Y ⟶ Spec (CommRingCat.of R)), Smooth t →
      Function.Bijective (genericFibreRestrict R K N.X.hom t))
    (T : Over (Spec (CommRingCat.of R))) (hT : Smooth T.hom) :
    Function.Bijective (fun x : T ⟶ N.X =>
      (Over.pullback (specGenericFibreInclusion R K)).map x ≫
        ((CommGrp.forget (Over (Spec (CommRingCat.of K)))).mapIso e).hom) := by
  let j := specGenericFibreInclusion R K
  let E : ((Over.pullback j).mapCommGrp.obj N).X ≅ A.X :=
    (CommGrp.forget (Over (Spec (CommRingCat.of K)))).mapIso e
  let post : (((Over.pullback j).obj T) ⟶ ((Over.pullback j).mapCommGrp.obj N).X) ≃
      (((Over.pullback j).obj T) ⟶ A.X) :=
    { toFun := fun x => x ≫ E.hom
      invFun := fun x => x ≫ E.inv
      left_inv := fun x => by
        change (x ≫ E.hom) ≫ E.inv = x
        rw [Category.assoc, E.hom_inv_id, Category.comp_id]
      right_inv := fun x => by
        change (x ≫ E.inv) ≫ E.hom = x
        rw [Category.assoc, E.inv_hom_id, Category.comp_id] }
  exact post.bijective.comp (nativeGenericRestriction_bijective N hN T hT)

end
end RelativeNativeMarkDraft
end DotTwoMerel

end Src_DotTwoRelativeNativeMarkDraft

section Src_DotTwoTamePort037

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (H : Type u) [CommRing H]

theorem sectionsScalarMap_eq (X : FiniteEtale (Spec (.of H))) :
    CommRingCat.ofHom (algebraMap H Γ(X.left, ⊤)) =
      (Scheme.ΓSpecIso (.of H)).inv ≫ X.hom.appTop := by
  change (Scheme.ΓSpecIso (.of H)).inv ≫ X.hom.appLE ⊤ ⊤ le_rfl =
    (Scheme.ΓSpecIso (.of H)).inv ≫ X.hom.appTop
  exact congrArg (fun k : Γ(Spec (.of H), ⊤) ⟶ Γ(X.left, ⊤) =>
    (Scheme.ΓSpecIso (.of H)).inv ≫ k) (Scheme.Hom.app_eq_appLE X.hom).symm

theorem sections_moduleFinite (X : FiniteEtale (Spec (.of H))) :
    Module.Finite H Γ(X.left, ⊤) := by
  have he : (Scheme.ΓSpecIso (.of H)).inv.hom.Finite :=
    RingHom.Finite.of_surjective _
      (((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of H)).inv).mp
        inferInstance).surjective)
  let f : X.left ⟶ Spec (.of H) := X.hom
  have hf : (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of H)).inv.hom).Finite :=
    f.finite_appTop.comp he
  have hmap : algebraMap H Γ(X.left, ⊤) =
      X.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of H)).inv.hom :=
    congrArg CommRingCat.Hom.hom (sectionsScalarMap_eq H X)
  exact RingHom.finite_algebraMap.mp (hmap.symm ▸ hf)

theorem isoSpec_over (X : FiniteEtale (Spec (.of H))) :
    X.left.isoSpec.hom ≫ Spec.algebraMap H Γ(X.left, ⊤) = X.hom := by
  let f : X.left ⟶ Spec (.of H) := X.hom
  change X.left.isoSpec.hom ≫ Spec.map
    (CommRingCat.ofHom (algebraMap H Γ(X.left, ⊤))) = f
  rw [sectionsScalarMap_eq, Spec.map_comp, ← Category.assoc]
  change (X.left.isoSpec.hom ≫ Spec.map f.appTop) ≫
    Spec.map (Scheme.ΓSpecIso (.of H)).inv = f
  rw [Scheme.isoSpec_hom_naturality f, Category.assoc, ← Scheme.isoSpec_Spec_inv,
    Iso.hom_inv_id, Category.comp_id]

def sectionsAlgHom {X Y : FiniteEtale (Spec (.of H))} (f : X ⟶ Y) :
    Γ(Y.left, ⊤) →ₐ[H] Γ(X.left, ⊤) where
  __ := f.left.appTop.hom
  commutes' h := by
    have : f.left.IsOver (Spec (.of H)) := ⟨MorphismProperty.Over.w f⟩
    have hLE := appLE_comp_algebraMap f.left H ⊤ ⊤ le_rfl
    have hTop : f.left.appTop.hom.comp (algebraMap H Γ(Y.left, ⊤)) =
        algebraMap H Γ(X.left, ⊤) :=
      (congrArg (fun k : Γ(Y.left, ⊤) ⟶ Γ(X.left, ⊤) =>
        k.hom.comp (algebraMap H Γ(Y.left, ⊤)))
          (Scheme.Hom.app_eq_appLE f.left)).trans hLE
    exact RingHom.congr_fun hTop h

variable (Ω : Type u) [CommRing Ω] [Algebra H Ω]

def pointHomSpecEquiv (X : FiniteEtale (Spec (.of H))) :
    (Over.mk (Spec.algebraMap H Ω) ⟶ X.toComma) ≃
      {f : Spec (.of Ω) ⟶ Spec Γ(X.left, ⊤) //
        f ≫ Spec.algebraMap H Γ(X.left, ⊤) = Spec.algebraMap H Ω} where
  toFun x := ⟨x.left ≫ X.left.isoSpec.hom,
    (Category.assoc _ _ _).trans
      ((congrArg (fun k : X.left ⟶ Spec (.of H) => x.left ≫ k)
        (isoSpec_over H X)).trans x.w)⟩
  invFun x := Over.homMk (x.val ≫ X.left.isoSpec.inv) (by
    have hInv : X.left.isoSpec.inv ≫ X.hom = Spec.algebraMap H Γ(X.left, ⊤) :=
      (congrArg (fun k : X.left ⟶ Spec (.of H) => X.left.isoSpec.inv ≫ k)
        (isoSpec_over H X).symm).trans (Iso.inv_hom_id_assoc _ _)
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k : Spec Γ(X.left, ⊤) ⟶ Spec (.of H) => x.val ≫ k) hInv).trans
        x.property))
  left_inv x := by
    apply Over.OverMorphism.ext
    change (x.left ≫ X.left.isoSpec.hom) ≫ X.left.isoSpec.inv = x.left
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv x := by
    apply Subtype.ext
    change (x.val ≫ X.left.isoSpec.inv) ≫ X.left.isoSpec.hom = x.val
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

def pointHomAlgEquiv (X : FiniteEtale (Spec (.of H))) :
    (Over.mk (Spec.algebraMap H Ω) ⟶ X.toComma) ≃ (Γ(X.left, ⊤) →ₐ[H] Ω) :=
  (pointHomSpecEquiv H Ω X).trans (Spec.homEquivAlgHom (R := H))

theorem pointHomAlgEquiv_specMap (X : FiniteEtale (Spec (.of H)))
    (x : Over.mk (Spec.algebraMap H Ω) ⟶ X.toComma) :
    Spec.map (CommRingCat.ofHom (pointHomAlgEquiv H Ω X x).toRingHom) =
      x.left ≫ X.left.isoSpec.hom :=
  congrArg Subtype.val
    ((Spec.homEquivAlgHom (R := H) (A := Γ(X.left, ⊤)) (B := Ω)).symm_apply_apply
      (pointHomSpecEquiv H Ω X x))

theorem pointHomAlgEquiv_naturality {X Y : FiniteEtale (Spec (.of H))}
    (f : X ⟶ Y) (x : Over.mk (Spec.algebraMap H Ω) ⟶ X.toComma) :
    pointHomAlgEquiv H Ω Y (x ≫ f.hom) =
      (pointHomAlgEquiv H Ω X x).comp (sectionsAlgHom H f) := by
  apply AlgHom.toRingHom_injective
  have hRight :
      Spec.map (CommRingCat.ofHom
        ((pointHomAlgEquiv H Ω X x).comp (sectionsAlgHom H f)).toRingHom) =
        Spec.map (CommRingCat.ofHom (pointHomAlgEquiv H Ω X x).toRingHom) ≫
          Spec.map f.left.appTop :=
    Spec.map_comp f.left.appTop (CommRingCat.ofHom (pointHomAlgEquiv H Ω X x).toRingHom)
  refine congrArg (fun k : Γ(Y.left, ⊤) ⟶ CommRingCat.of Ω => k.hom) ?_
  apply Spec.map_injective
  calc
    Spec.map (CommRingCat.ofHom (pointHomAlgEquiv H Ω Y (x ≫ f.hom)).toRingHom) =
        (x.left ≫ f.left) ≫ Y.left.isoSpec.hom :=
      pointHomAlgEquiv_specMap H Ω Y (x ≫ f.hom)
    _ = x.left ≫ (f.left ≫ Y.left.isoSpec.hom) := Category.assoc _ _ _
    _ = x.left ≫ (X.left.isoSpec.hom ≫ Spec.map f.left.appTop) :=
      congrArg (fun k : X.left ⟶ Spec Γ(Y.left, ⊤) => x.left ≫ k)
        (Scheme.isoSpec_hom_naturality f.left).symm
    _ = (x.left ≫ X.left.isoSpec.hom) ≫ Spec.map f.left.appTop :=
      (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.ofHom (pointHomAlgEquiv H Ω X x).toRingHom) ≫
        Spec.map f.left.appTop :=
      congrArg (fun k : Spec (.of Ω) ⟶ Spec Γ(X.left, ⊤) => k ≫ Spec.map f.left.appTop)
        (pointHomAlgEquiv_specMap H Ω X x).symm
    _ = Spec.map (CommRingCat.ofHom
        ((pointHomAlgEquiv H Ω X x).comp (sectionsAlgHom H f)).toRingHom) := hRight.symm

def mapPointHom (σ : Ω ≃ₐ[H] Ω) (X : FiniteEtale (Spec (.of H)))
    (x : Over.mk (Spec.algebraMap H Ω) ⟶ X.toComma) :
    Over.mk (Spec.algebraMap H Ω) ⟶ X.toComma :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left) (by
    have hb : CommRingCat.ofHom (algebraMap H Ω) ≫ CommRingCat.ofHom σ.toRingHom =
        CommRingCat.ofHom (algebraMap H Ω) :=
      CommRingCat.hom_ext σ.toAlgHom.comp_algebraMap
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k : Spec (.of Ω) ⟶ Spec (.of H) =>
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) x.w).trans
          ((Spec.map_comp (CommRingCat.ofHom (algebraMap H Ω))
            (CommRingCat.ofHom σ.toRingHom)).symm.trans
              (congrArg (fun k : CommRingCat.of H ⟶ CommRingCat.of Ω => Spec.map k) hb))))

theorem pointHomAlgEquiv_mapPointHom (σ : Ω ≃ₐ[H] Ω)
    (X : FiniteEtale (Spec (.of H))) (x : Over.mk (Spec.algebraMap H Ω) ⟶ X.toComma) :
    pointHomAlgEquiv H Ω X (mapPointHom H Ω σ X x) =
      σ.toAlgHom.comp (pointHomAlgEquiv H Ω X x) := by
  apply AlgHom.toRingHom_injective
  refine congrArg (fun k : Γ(X.left, ⊤) ⟶ CommRingCat.of Ω => k.hom) ?_
  apply Spec.map_injective
  calc
    Spec.map (CommRingCat.ofHom
        (pointHomAlgEquiv H Ω X (mapPointHom H Ω σ X x)).toRingHom) =
        (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left) ≫ X.left.isoSpec.hom :=
      pointHomAlgEquiv_specMap H Ω X (mapPointHom H Ω σ X x)
    _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (x.left ≫ X.left.isoSpec.hom) :=
      Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (pointHomAlgEquiv H Ω X x).toRingHom) :=
      congrArg (fun k : Spec (.of Ω) ⟶ Spec Γ(X.left, ⊤) =>
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k)
        (pointHomAlgEquiv_specMap H Ω X x).symm
    _ = Spec.map (CommRingCat.ofHom
        (σ.toAlgHom.comp (pointHomAlgEquiv H Ω X x)).toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom (pointHomAlgEquiv H Ω X x).toRingHom)
        (CommRingCat.ofHom σ.toRingHom)).symm

end AlgebraicGeometry.FiniteEtale

end

end Src_DotTwoTamePort037

section Src_DotTwoTamePort078

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_complete_exists_factorization
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {f : (absoluteValueValuationSubring v hnonarch)[X]}
    {gbar hbar : (IsLocalRing.ResidueField
      (absoluteValueValuationSubring v hnonarch))[X]}
    (hprim : f.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch)) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch)) =
        gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ G H :
        (absoluteValueValuationSubring v hnonarch)[X],
      f = G * H ∧
        G.natDegree = gbar.natDegree ∧
          G.map (IsLocalRing.residue
            (absoluteValueValuationSubring v hnonarch)) =
              gbar ∧
            H.map (IsLocalRing.residue
              (absoluteValueValuationSubring v hnonarch)) =
                hbar := by
  let V := absoluteValueValuationSubring v hnonarch
  let hpre :
      ∀ π : V, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal V →
        IsPrecomplete (Ideal.span ({π} : Set V)) V := by
    intro π hπne hπmem
    exact principalPrecomplete_of_complete
      v hcomplete hnonarch hπne hπmem
  let hhaus :
      ∀ π : V, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal V →
        IsHausdorff (Ideal.span ({π} : Set V)) V := by
    intro π hπne hπmem
    exact principalHausdorff_of_nonzero_mem_maximalIdeal
      v hnonarch hπne hπmem
  rcases
      henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing_principal
        (R := V) hpre hhaus
        (f := f) (gbar := gbar) (hbar := hbar)
        hprim hfbar hcop with
    ⟨G, H, hGdegree, _hHle, hfactor, hGmap, hHmap⟩
  exact ⟨G, H, hfactor, hGdegree, hGmap, hHmap⟩

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort078

section Src_DotTwoTorusPoints

open AlgebraicGeometry AlgebraicGeometry.GroupSchemes CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
universe u
noncomputable section

abbrev algebraTest {k : Type u} [CommRing k] (L : Type u) [CommRing L] [Algebra k L] :
    Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k L))

theorem algebraTest_natural {k L M : Type u} [CommRing k] [CommRing L]
    [CommRing M] [Algebra k L] [Algebra k M] (g : L →ₐ[k] M) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ algebraTest (k := k) L =
      algebraTest (k := k) M := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact g.commutes

def splitTorus_tupleMap {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) {n : ℕ}
    (g : splitTorus k n ⟶ A) (L : Type u) [CommRing L] [Algebra k L] :
    let _ := (relativeGroupLawOfBundledCommGrp A).pointGroup (algebraTest (k := k) L)
    (Fin n → Lˣ) →* SchemeHomOver (algebraTest (k := k) L) A.X.hom := by
  let G := relativeGroupLawOfBundledCommGrp A
  let _ := G.pointGroup (algebraTest (k := k) L)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  let t := algebraTest (k := k) L
  exact (nativeRelativePointMulEquiv A.X.hom t).symm.toMonoidHom.comp
    ((IsMonHom.monoidHom g.hom.hom.hom (Over.mk t)).comp
      (splitTorusAffinePointEquiv k L n).symm.toMonoidHom)

theorem splitTorus_tupleMap_natural {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) {n : ℕ}
    (g : splitTorus k n ⟶ A) {L M : Type u}
    [CommRing L] [CommRing M] [Algebra k L] [Algebra k M]
    (a : L →ₐ[k] M) (u : Fin n → Lˣ) :
    splitTorus_tupleMap A g M (fun i => Units.map a.toRingHom.toMonoidHom (u i)) =
      GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom a.toRingHom))
        (algebraTest_natural a) (splitTorus_tupleMap A g L u) := by
  let eL := splitTorusAffinePointEquiv k L n
  let eM := splitTorusAffinePointEquiv k M n
  let ψ := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom a).op
  have he : eM.symm (fun i => Units.map a.toRingHom.toMonoidHom (u i)) =
      ψ ≫ eL.symm u := by
    apply eM.injective
    rw [eM.apply_symm_apply]
    funext i
    change _ = splitTorusAffinePointEquiv k M n
      ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom a).op ≫ eL.symm u) i
    rw [splitTorusAffinePointEquiv_naturality]
    exact congrArg (fun w : Fin n → Lˣ => Units.map a.toRingHom.toMonoidHom (w i))
      (eL.apply_symm_apply u).symm
  apply Subtype.ext
  change (eM.symm _ ≫ g.hom.hom.hom).left =
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (eL.symm u ≫ g.hom.hom.hom).left
  rw [he, Category.assoc, Over.comp_left]
  rfl

end
end DotTwoMerel

end Src_DotTwoTorusPoints
