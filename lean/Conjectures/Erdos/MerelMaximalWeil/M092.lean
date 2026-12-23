import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.Tactic.Choose
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M037
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M083
import Conjectures.Erdos.MerelMaximalWeil.M086
import Conjectures.Erdos.MerelMaximalWeil.M088
import Conjectures.Erdos.MerelMaximalWeil.M089

section Src_DotTwoFurtherBaseChangeAlgPointsDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u
private theorem changeBaseMap_mul_val
    {K : Type u} [Field K] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) {t t' : T ⟶ Spec (CommRingCat.of K)}
    (e : t = t') (x y : SchemeHomOver t f) :
    (L.mul t x y).val =
      (L.mul t' ⟨x.val, x.property.trans e⟩ ⟨y.val, y.property.trans e⟩).val := by
  subst t'
  rfl

section
variable {K F Ω : Type u} [Field K] [Field F] [Field Ω]
  [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
  (L : RelativeGroupLaw K f) (hc : L.IsCommutative)

noncomputable def furtherBaseChangeAlgPointsEquiv : RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange (Spec.algebraMap K F) L) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K F) hc) Ω ≃+ L.AlgPoints hc Ω := by
  let t := Spec.algebraMap F Ω
  let p := Spec.algebraMap K Ω
  have htp : t ≫ (Spec.algebraMap K F) = p := by
    change Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K F)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq K F Ω]
  let norm : SchemeHomOver (t ≫ (Spec.algebraMap K F)) f ≃ SchemeHomOver p f :=
    Equiv.subtypeEquivRight (fun z => by rw [htp])
  let e := (RelativeGroupLaw.AlgPoints.equivPoint (L := (RelativeGroupLaw.baseChange (Spec.algebraMap K F) L)) (hc := (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K F) hc)) (T := Ω)).trans
    ((RelativeGroupLaw.baseChangePointEquiv (Spec.algebraMap K F) t).trans
      (norm.trans (RelativeGroupLaw.AlgPoints.equivPoint (L := L) (hc := hc) (T := Ω)).symm))
  refine { e with map_add' := ?_ }
  intro x y
  apply RelativeGroupLaw.AlgPoints.toPoint_injective
  apply Subtype.ext
  let px := RelativeGroupLaw.AlgPoints.toPoint x
  let py := RelativeGroupLaw.AlgPoints.toPoint y
  change (RelativeGroupLaw.baseChangePointToBase (Spec.algebraMap K F) (RelativeGroupLaw.mul (RelativeGroupLaw.baseChange (Spec.algebraMap K F) L) t px py)).val =
    (L.mul p (norm (RelativeGroupLaw.baseChangePointToBase (Spec.algebraMap K F) px)) (norm (RelativeGroupLaw.baseChangePointToBase (Spec.algebraMap K F) py))).val
  rw [RelativeGroupLaw.baseChangePointToBase_mul]
  exact changeBaseMap_mul_val L htp _ _

theorem furtherBaseChangeAlgPointsEquiv_toPoint (x : RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange (Spec.algebraMap K F) L) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K F) hc) Ω) :
    (RelativeGroupLaw.AlgPoints.toPoint (furtherBaseChangeAlgPointsEquiv L hc x)).val =
      (RelativeGroupLaw.AlgPoints.toPoint x).val ≫ pullback.fst f (Spec.algebraMap K F) := rfl

theorem furtherBaseChangeAlgPointsEquiv_smul
    (g : Ω ≃ₐ[F] Ω) (x : RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange (Spec.algebraMap K F) L) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K F) hc) Ω) :
    furtherBaseChangeAlgPointsEquiv L hc (g • x) =
      (g.restrictScalars K) • furtherBaseChangeAlgPointsEquiv L hc x := by
  apply RelativeGroupLaw.AlgPoints.toPoint_injective
  apply Subtype.ext
  rw [furtherBaseChangeAlgPointsEquiv_toPoint, RelativeGroupLaw.AlgPoints.toPoint_smul_coe,
    RelativeGroupLaw.AlgPoints.toPoint_smul_coe, furtherBaseChangeAlgPointsEquiv_toPoint]
  exact Category.assoc _ _ _
end

theorem furtherBaseChange_torsion_fixed_of_geometric_level
    {K F C Ω : Type u} [Field K] [Field F] [Field C] [Field Ω]
    [Algebra K F] [Algebra K C] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    [IsGalois K C] [IsAlgClosed C] [IsAlgClosed Ω]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (m : ℕ+) (hm : IsUnit ((m : ℕ) : K))
    (hC : ∀ (g : C ≃ₐ[K] C) (x : L.AlgPoints hc C), (m : ℕ) • x = 0 → g • x = x)
    (g : Ω ≃ₐ[F] Ω)
    (x : (L.baseChange (Spec.algebraMap K F)).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K F) hc) Ω)
    (hx : (m : ℕ) • x = 0) : g • x = x := by
  let e := furtherBaseChangeAlgPointsEquiv (F := F) (Ω := Ω) L hc
  have he : (m : ℕ) • e x = 0 := by rw [← map_nsmul, hx, map_zero]
  apply e.injective
  change furtherBaseChangeAlgPointsEquiv (F := F) (Ω := Ω) L hc (g • x) = e x
  rw [furtherBaseChangeAlgPointsEquiv_smul]
  exact geometric_torsion_fixed_after_algClosed_extension L hc m hm hC (g.restrictScalars K) (e x) he

end DotTwoMerel

end Src_DotTwoFurtherBaseChangeAlgPointsDraft

section Src_DotTwoGeometricTorsionCoeffEquivDraft

open AlgebraicGeometry CategoryTheory GoodReductionJacobian
namespace DotTwoMerel
noncomputable section

def geomTorsionCoeffMap
    {K C Ω : Type} [Field K] [Field C] [Field Ω] [Algebra K C] [Algebra K Ω]
    {A : Scheme} {f : A ⟶ Spec (.of K)} (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (m : ℕ+) (ι : C →ₐ[K] Ω) :
    ProCGroups.torsionLevel (L.AlgPoints hc C) m →+
      ProCGroups.torsionLevel (L.AlgPoints hc Ω) m :=
  { toFun := fun x => ⟨RelativeGroupLaw.AlgPoints.map ι x.1, by
      change (m : ℕ) • RelativeGroupLaw.AlgPoints.map ι x.1 = 0
      rw [← map_nsmul, x.2, map_zero]⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }

theorem geomTorsionCoeffMap_sections
    {K C Ω : Type} [Field K] [Field C] [Field Ω] [Algebra K C] [Algebra K Ω]
    {A : Scheme} {f : A ⟶ Spec (.of K)} [IsProper f] [Smooth f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (m : ℕ+) (hm : IsUnit ((m : ℕ) : K)) (ι : C →ₐ[K] Ω)
    (x : ProCGroups.torsionLevel (L.AlgPoints hc C) m) :
    L.torsionLevelEquivKernelSections hc Ω m hm (geomTorsionCoeffMap L hc m ι x) =
      ι.comp (L.torsionLevelEquivKernelSections hc C m hm x) := by
  let X := L.unitTorsionCover hc m hm
  let p := L.torsionLevelEquivUnitKernelPoints hc C m hm x
  let q := L.torsionLevelEquivUnitKernelPoints hc Ω m hm (geomTorsionCoeffMap L hc m ι x)
  have hpq : q.left = Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ p.left :=
    L.torsionLevelEquivAlgSchemeKerPoints_map hc ι m x (geomTorsionCoeffMap L hc m ι x) rfl
  change FiniteEtale.pointHomAlgEquiv K Ω X q = ι.comp (FiniteEtale.pointHomAlgEquiv K C X p)
  apply AlgHom.toRingHom_injective
  refine congrArg (fun k : Γ(X.left, ⊤) ⟶ CommRingCat.of Ω => k.hom) ?_
  apply Spec.map_injective
  calc
    Spec.map (CommRingCat.ofHom (FiniteEtale.pointHomAlgEquiv K Ω X q).toRingHom) =
        q.left ≫ X.left.isoSpec.hom := FiniteEtale.pointHomAlgEquiv_specMap K Ω X q
    _ = (Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ p.left) ≫ X.left.isoSpec.hom :=
      congrArg (fun z => z ≫ X.left.isoSpec.hom) hpq
    _ = Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ (p.left ≫ X.left.isoSpec.hom) :=
      Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom ι.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (FiniteEtale.pointHomAlgEquiv K C X p).toRingHom) :=
      congrArg (fun z : Spec (.of C) ⟶ Spec Γ(X.left, ⊤) =>
        Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ z)
        (FiniteEtale.pointHomAlgEquiv_specMap K C X p).symm
    _ = Spec.map (CommRingCat.ofHom (ι.comp (FiniteEtale.pointHomAlgEquiv K C X p)).toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom (FiniteEtale.pointHomAlgEquiv K C X p).toRingHom)
        (CommRingCat.ofHom ι.toRingHom)).symm

def geomTorsionCoeffEquiv
    {K C Ω : Type} [Field K] [Field C] [IsAlgClosed C] [Field Ω] [Algebra K C] [Algebra K Ω]
    {A : Scheme} {f : A ⟶ Spec (.of K)} [IsProper f] [Smooth f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (m : ℕ+) (hm : IsUnit ((m : ℕ) : K)) (ι : C →ₐ[K] Ω) :
    ProCGroups.torsionLevel (L.AlgPoints hc C) m ≃+
      ProCGroups.torsionLevel (L.AlgPoints hc Ω) m := by
  let B := Γ((L.unitTorsionCover hc m hm).left, ⊤)
  letI : Module.Finite K B := FiniteEtale.sections_moduleFinite K (L.unitTorsionCover hc m hm)
  let eC := L.torsionLevelEquivKernelSections hc C m hm
  let eΩ := L.torsionLevelEquivKernelSections hc Ω m hm
  refine AddEquiv.ofBijective (geomTorsionCoeffMap L hc m ι) ⟨?_, ?_⟩
  · intro x y h
    apply eC.injective
    ext b
    apply ι.injective
    change (ι.comp (eC x)) b = (ι.comp (eC y)) b
    rw [← geomTorsionCoeffMap_sections L hc m hm ι x,
      ← geomTorsionCoeffMap_sections L hc m hm ι y, h]
  · intro y
    obtain ⟨ψ, hψ⟩ := finite_algHom_factors_through_algClosed_embedding ι (eΩ y)
    refine ⟨eC.symm ψ, eΩ.injective ?_⟩
    rw [geomTorsionCoeffMap_sections, show eC (eC.symm ψ) = ψ from eC.apply_symm_apply ψ]
    exact hψ

theorem geomTorsionCoeffMap_intertwines
    {K C Ω : Type} [Field K] [Field C] [Field Ω] [Algebra K C] [Algebra K Ω]
    {A : Scheme} {f : A ⟶ Spec (.of K)} (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (m : ℕ+) (ι : C →ₐ[K] Ω) (σ : C ≃ₐ[K] C) (g : Ω ≃ₐ[K] Ω)
    (h : ι.comp σ.toAlgHom = g.toAlgHom.comp ι)
    (x : ProCGroups.torsionLevel (L.AlgPoints hc C) m) :
    geomTorsionCoeffMap L hc m ι (actOnGeometricLevel L hc m σ x) =
      actOnGeometricLevel L hc m g (geomTorsionCoeffMap L hc m ι x) := by
  apply Subtype.ext
  change RelativeGroupLaw.AlgPoints.map ι (RelativeGroupLaw.AlgPoints.map σ.toAlgHom x.1) =
    RelativeGroupLaw.AlgPoints.map g.toAlgHom (RelativeGroupLaw.AlgPoints.map ι x.1)
  change ((RelativeGroupLaw.AlgPoints.map ι).comp (RelativeGroupLaw.AlgPoints.map σ.toAlgHom)) x.1 =
    ((RelativeGroupLaw.AlgPoints.map g.toAlgHom).comp (RelativeGroupLaw.AlgPoints.map ι)) x.1
  rw [← RelativeGroupLaw.AlgPoints.map_comp, ← RelativeGroupLaw.AlgPoints.map_comp, h]

end
end DotTwoMerel

end Src_DotTwoGeometricTorsionCoeffEquivDraft

section Src_DotTwoNeronPort179

private noncomputable local instance s5KaehlerPresheafModule {A : Type*} [CommRing A]
    {X : AlgebraicGeometry.Scheme} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) :
    Module (X.presheaf.obj (Opposite.op U)) (f.kaehlerPresheaf.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U

section

namespace SchemeTheory.DifferentialPullback

open AbelianVarieties.NOSProofs.AffineGluing

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace Construction

open AbelianVarieties.NOSProofs.AffineExteriorSections
open AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp (topFormMap_ιMulti)

section EA

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (d : ℕ)

lemma Λext {P : Type*} [AddCommGroup P] {g₁ g₂ : ⋀[R]^d M →+ P}
    (hsmul : ∀ (r : R) (x : ⋀[R]^d M), g₁ x = g₂ x → g₁ (r • x) = g₂ (r • x))
    (h : ∀ m : Fin d → M, g₁ (exteriorPower.ιMulti R d m) = g₂ (exteriorPower.ιMulti R d m)) :
    g₁ = g₂ := by
  ext x
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R d (M := M))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact h m
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => exact hsmul r x hx

lemma Λext_apply {P : Type*} [AddCommGroup P] {g₁ g₂ : ⋀[R]^d M →+ P}
    (hsmul : ∀ (r : R) (x : ⋀[R]^d M), g₁ x = g₂ x → g₁ (r • x) = g₂ (r • x))
    (h : ∀ m : Fin d → M, g₁ (exteriorPower.ιMulti R d m) = g₂ (exteriorPower.ιMulti R d m))
    (x : ⋀[R]^d M) : g₁ x = g₂ x :=
  congrArg (fun g : ⋀[R]^d M →+ P => g x) (Λext d hsmul h)

abbrev modAlong (N : Type u) [AddCommGroup N] [Module S N] : Module R N := Module.compHom
    N f

variable {f} in

def linAlong (ℓ : M →+ N) (hℓ : ∀ (r : R) (m : M), ℓ (r • m) = f r • ℓ m) :
    let _ : Module R N := modAlong f N; M →ₗ[R] N := by
  intro targetModule
  exact { toFun := ℓ, map_add' := ℓ.map_add, map_smul' := hℓ }

variable {f} in

def ιAlong (ℓ : M →+ N) (hℓ : ∀ (r : R) (m : M), ℓ (r • m) = f r • ℓ m) :
    let _ : Module R (⋀[S]^d N) := modAlong f (⋀[S]^d N)
    M [⋀^Fin d]→ₗ[R] (⋀[S]^d N) := by
  intro mE
  let mN : Module R N := modAlong f N
  let alg : Algebra R S := f.toAlgebra
  have towerN : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have towerE : IsScalarTower R S (⋀[S]^d N) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact { (@MultilinearMap.restrictScalars R _ (Fin d) (fun _ => N) (⋀[S]^d N)
      _ (fun _ => mN) _ S _ _ _ _ mE (fun _ => towerN) towerE
      (exteriorPower.ιMulti S d (M := N)).toMultilinearMap).compLinearMap
      (fun _ => linAlong ℓ hℓ) with
    map_eq_zero_of_eq' := fun v i j h hij =>
      (exteriorPower.ιMulti S d (M := N)).map_eq_zero_of_eq _ (congrArg ℓ h) hij }

variable {f} in

def EA (ℓ : M →+ N) (hℓ : ∀ (r : R) (m : M), ℓ (r • m) = f r • ℓ m) : ⋀[R]^d M →+ ⋀[S]^d N :=
  let _ : Module R (⋀[S]^d N) := modAlong f (⋀[S]^d N)
  (exteriorPower.alternatingMapLinearEquiv (ιAlong d ℓ hℓ)).toAddMonoidHom

variable {f d} in
lemma EA_ιMulti (ℓ : M →+ N) (hℓ : ∀ (r : R) (m : M), ℓ (r • m) = f r • ℓ m) (m : Fin d → M) :
    EA d ℓ hℓ (exteriorPower.ιMulti R d m) = exteriorPower.ιMulti S d (fun i => ℓ (m i)) := by
  let _ : Module R (⋀[S]^d N) := modAlong f (⋀[S]^d N)
  change (exteriorPower.alternatingMapLinearEquiv (ιAlong d ℓ hℓ)) (exteriorPower.ιMulti R d m) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

variable {f d} in
lemma EA_smul (ℓ : M →+ N) (hℓ : ∀ (r : R) (m : M), ℓ (r • m) = f r • ℓ m) (r : R) (x : ⋀[R]^d M) :
    EA d ℓ hℓ (r • x) = f r • EA d ℓ hℓ x := by
  let _ : Module R (⋀[S]^d N) := modAlong f (⋀[S]^d N)
  exact (exteriorPower.alternatingMapLinearEquiv (ιAlong d ℓ hℓ)).map_smul r x

end EA

section TFM

variable (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
  [CommRing O] [Algebra R' O] [CommRing F] [Algebra O F] [Algebra K' F] [Algebra R' F]
  [IsScalarTower R' O F] [IsScalarTower R' K' F] (d : ℕ)

lemma topFormMap_smul (r : O) (x : ⋀[O]^d (Ω[O⁄R'])) :
    NeronModelInfra.TopFormOrder.topFormMap R' K' O F d (r • x) =
      algebraMap O F r • NeronModelInfra.TopFormOrder.topFormMap R' K' O F d x := by
  let _ : Module O (⋀[F]^d (Ω[F⁄K'])) :=
    NeronModelInfra.TopFormOrder.moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
  exact (NeronModelInfra.TopFormOrder.topFormMap R' K' O F d).map_smul r x

end TFM

end Construction

namespace Construction

open AbelianVarieties.NOSProofs.AffineExteriorSections
open AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp (topFormMap_ιMulti)

section Main

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (d : ℕ)

include hφ

lemma fac (U : Y.Opens) :
    CommRingCat.ofHom (algebraMap A B) ≫ gX.constToPresheaf.app (op (φ ⁻¹ᵁ U)) =
      gY.constToPresheaf.app (op U) ≫ φ.app U := by
  have h1 : gY.constToPresheaf.app (op U) ≫ φ.app U =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (φ ≫ gY).appLE ⊤ (φ ⁻¹ᵁ U) le_top := by
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ gY.appLE ⊤ U le_top) ≫ φ.app U = _
    exact (Category.assoc _ _ _).trans
      (congrArg ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ ·)
        ((congrArg (gY.appLE ⊤ U le_top ≫ ·) (φ.app_eq_appLE (U := U))).trans
          (Scheme.Hom.appLE_comp_appLE φ gY ⊤ U (φ ⁻¹ᵁ U) le_top le_rfl)))
  have h2 : CommRingCat.ofHom (algebraMap A B) ≫ gX.constToPresheaf.app (op (φ ⁻¹ᵁ U)) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))).appLE ⊤ (φ ⁻¹ᵁ U) le_top := by
    change CommRingCat.ofHom (algebraMap A B) ≫
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ gX.appLE ⊤ (φ ⁻¹ᵁ U) le_top) = _
    let f : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
    let r := gX.appLE ⊤ (φ ⁻¹ᵁ U) le_top
    exact (Category.assoc f (Scheme.ΓSpecIso (CommRingCat.of B)).inv r).symm.trans
      ((congrArg (· ≫ r) (Scheme.ΓSpecIso_inv_naturality f)).trans
        ((Category.assoc _ _ r).trans
          (congrArg ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ ·)
            (Scheme.Hom.comp_appLE gX (Spec.map f) ⊤ (φ ⁻¹ᵁ U) le_top).symm)))
  rw [h1, h2, hφ]

lemma fac_apply (U : Y.Opens) (a : A) :
    φ.app U (gY.constToPresheaf.app (op U) a) =
      gX.constToPresheaf.app (op (φ ⁻¹ᵁ U)) (algebraMap A B a) := by
  have := CategoryTheory.ConcreteCategory.congr_hom (fac gY gX φ hφ U) a
  exact this.symm

def kdMap (U : Y.Opens) :
    gY.kaehlerPresheaf.obj (op U) ⟶
      (ModuleCat.restrictScalars (φ.app U).hom).obj (gX.kaehlerPresheaf.obj (op (φ ⁻¹ᵁ U))) :=
  CommRingCat.KaehlerDifferential.map (fac gY gX φ hφ U)

abbrev unit1 (V : X.Opens) : gX.kaehlerPresheaf.obj (op V) ⟶ gX.kaehler.val.obj (op V) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      gX.kaehlerPresheaf).app (op V)

omit hφ in
lemma unit1_apply (V : X.Opens) (x : gX.kaehlerPresheaf.obj (op V)) :
    unit1 gX V x = gX.kaehlerToSections V x := rfl

omit hφ in

def dK {C : Type u} [CommRing C] {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of C)) (V : Z.Opens) (b
    : Γ(Z, V)) :
    (g.kaehlerPresheaf.obj (op V) : Type u) :=
  CommRingCat.KaehlerDifferential.d (f := g.constToPresheaf.app (op V)) b

omit hφ in
lemma kp_map_dK {C : Type u} [CommRing C] {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of C))
    {V V' : Z.Opens} (i : op V ⟶ op V') (b : Γ(Z, V)) :
    g.kaehlerPresheaf.map i (dK g V b) = dK g V' (Z.presheaf.map i b) :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
    g.constToPresheaf i b

omit hφ in
lemma kp_hom_ext {C : Type u} [CommRing C] {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of C)) (V :
    Z.Opens)
    {M : ModuleCat Γ(Z, V)} {α β : g.kaehlerPresheaf.obj (op V) ⟶ M}
    (h : ∀ b : Γ(Z, V), α.hom (dK g V b) = β.hom (dK g V b)) : α = β :=
  CommRingCat.KaehlerDifferential.ext h

omit hφ in
lemma map_unit1 {V V' : X.Opens} (j : op V ⟶ op V') (x : gX.kaehlerPresheaf.obj (op V)) :
    gX.kaehler.val.map j (unit1 gX V x) = unit1 gX V' (gX.kaehlerPresheaf.map j x) :=
  (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        gX.kaehlerPresheaf) j x).symm

omit hφ in
lemma φ_naturality_apply {U U' : Y.Opens} (i : op U ⟶ op U') (b : Γ(Y, U)) :
    X.presheaf.map ((TopologicalSpace.Opens.map φ.base).map i.unop).op (φ.app U b) =
      φ.app U' (Y.presheaf.map i b) :=
  (CategoryTheory.ConcreteCategory.congr_hom (φ.naturality i) b).symm

def k1app (U : Y.Opens) :
    gY.kaehlerPresheaf.obj (op U) ⟶ ((Scheme.Modules.pushforward φ).obj gX.kaehler).val.obj (op U)
        :=
  kdMap gY gX φ hφ U ≫ (ModuleCat.restrictScalars (φ.app U).hom).map (unit1 gX (φ ⁻¹ᵁ U))

lemma k1app_dK (U : Y.Opens) (b : Γ(Y, U)) :
    k1app gY gX φ hφ U (dK gY U b) = unit1 gX (φ ⁻¹ᵁ U) (dK gX (φ ⁻¹ᵁ U) (φ.app U b)) := by
  change unit1 gX (φ ⁻¹ᵁ U) (CommRingCat.KaehlerDifferential.map (fac gY gX φ hφ U)
    (CommRingCat.KaehlerDifferential.d b)) = _
  rw [CommRingCat.KaehlerDifferential.map_d]
  rfl

def k1pre : gY.kaehlerPresheaf ⟶ ((Scheme.Modules.pushforward φ).obj gX.kaehler).val where
  app U := k1app gY gX φ hφ U.unop
  naturality {U U'} i := by
    obtain ⟨U⟩ := U; obtain ⟨U'⟩ := U'
    apply kp_hom_ext gY U
    intro b
    change k1app gY gX φ hφ U' (gY.kaehlerPresheaf.map i (dK gY U b)) =
      gX.kaehler.val.map ((TopologicalSpace.Opens.map φ.base).map i.unop).op
        (k1app gY gX φ hφ U (dK gY U b))
    rw [kp_map_dK, k1app_dK, k1app_dK, map_unit1, kp_map_dK, φ_naturality_apply]

def k1 : gY.kaehler ⟶ (Scheme.Modules.pushforward φ).obj gX.kaehler :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv gY.kaehlerPresheaf
      ((Scheme.Modules.pushforward φ).obj gX.kaehler)).symm
    (k1pre gY gX φ hφ)

lemma k1_kaehlerToSections (U : Y.Opens) (x : gY.kaehlerPresheaf.obj (op U)) :
    (k1 gY gX φ hφ).app U (gY.kaehlerToSections U x) = (k1app gY gX φ hφ U x : Γ(gX.kaehler, φ ⁻¹ᵁ
        U)) := by
  have h := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv_unit
      gY.kaehlerPresheaf ((Scheme.Modules.pushforward φ).obj gX.kaehler)
    (k1 gY gX φ hφ)
  let e := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv
    gY.kaehlerPresheaf ((Scheme.Modules.pushforward φ).obj gX.kaehler)
  have he := (e.apply_symm_apply (k1pre gY gX φ hφ)).symm.trans h
  exact (congrArg (fun (q : gY.kaehlerPresheaf ⟶ _) => (q.app (op U)).hom x) he).symm

abbrev k1h (U : Y.Opens) : Γ(gY.kaehler, U) →+ Γ(gX.kaehler, φ ⁻¹ᵁ U) :=
  ((k1 gY gX φ hφ).app U).hom

lemma k1h_smul (U : Y.Opens) (r : Γ(Y, U)) (m : Γ(gY.kaehler, U)) :
    k1h gY gX φ hφ U (r • m) = (φ.app U).hom r • k1h gY gX φ hφ U m :=
  Scheme.Modules.Hom.app_smul (k1 gY gX φ hφ) r m

lemma map_k1h {U U' : Y.Opens} (i : op U ⟶ op U') (m : Γ(gY.kaehler, U)) :
    gX.kaehler.presheaf.map ((Opens.map φ.base).map i.unop).op (k1h gY gX φ hφ U m) =
      k1h gY gX φ hφ U' (gY.kaehler.presheaf.map i m) :=
  (PresheafOfModules.naturality_apply (k1 gY gX φ hφ).val i m).symm

abbrev unitDh (V : X.Opens) : (⋀[Γ(X, V)]^d Γ(gX.kaehler, V)) →+ Γ(gX.topDifferentials d, V) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (ExteriorSections.pre gX d)).app
      (op V)).hom.toAddMonoidHom

omit hφ in
lemma unitDh_apply (V : X.Opens) (w : ⋀[Γ(X, V)]^d Γ(gX.kaehler, V)) :
    unitDh gX d V w = ExteriorSections.unitD gX d V w := rfl

def kdfun (U : Y.Opens) : (⋀[Γ(Y, U)]^d Γ(gY.kaehler, U)) →+ Γ(gX.topDifferentials d, φ ⁻¹ᵁ U) :=
  (unitDh gX d (φ ⁻¹ᵁ U)).comp (EA (f := (φ.app U).hom) d (k1h gY gX φ hφ U) (k1h_smul gY gX φ hφ
      U))

lemma kdfun_apply (U : Y.Opens) (w : ⋀[Γ(Y, U)]^d Γ(gY.kaehler, U)) :
    kdfun gY gX φ hφ d U w =
      ExteriorSections.unitD gX d (φ ⁻¹ᵁ U) (EA (f := (φ.app U).hom) d (k1h gY gX φ hφ U) (k1h_smul
          gY gX φ hφ U) w) := rfl

lemma kdfun_smul (U : Y.Opens) (r : Γ(Y, U)) (w : ⋀[Γ(Y, U)]^d Γ(gY.kaehler, U)) :
    kdfun gY gX φ hφ d U (r • w) = (φ.app U).hom r • kdfun gY gX φ hφ d U w := by
  rw [kdfun_apply, kdfun_apply, EA_smul, ExteriorSections.unitD_smul]

lemma kdfun_ιMulti (U : Y.Opens) (m : Fin d → Γ(gY.kaehler, U)) :
    kdfun gY gX φ hφ d U (exteriorPower.ιMulti _ d m) =
      ExteriorSections.unitD gX d (φ ⁻¹ᵁ U) (exteriorPower.ιMulti _ d (fun k => k1h gY gX φ hφ U (m
          k))) := by
  rw [kdfun_apply, EA_ιMulti]

omit hφ in
lemma map_unitD {V V' : X.Opens} (j : op V ⟶ op V') (w : ⋀[Γ(X, V)]^d Γ(gX.kaehler, V)) :
    (gX.topDifferentials d).presheaf.map j (ExteriorSections.unitD gX d V w) =
      ExteriorSections.unitD gX d V' (show ⋀[Γ(X, V')]^d Γ(gX.kaehler, V') from
        (ExteriorSections.pre gX d).map j (show (ExteriorSections.pre gX d).obj (op V) from w))
            := by
  have hnat := (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (ExteriorSections.pre gX d))).naturality j
  exact (congrArg (fun ψ => ψ.hom (show (ExteriorSections.pre gX d).obj (op V) from w)) hnat).symm

abbrev L₁ {U U' : Y.Opens} (i : op U ⟶ op U') :
    (⋀[Γ(Y, U)]^d Γ(gY.kaehler, U)) →+ Γ(gX.topDifferentials d, φ ⁻¹ᵁ U') :=
  (kdfun gY gX φ hφ d U').comp ((ExteriorSections.pre gY d).map i).hom.toAddMonoidHom

abbrev L₂ {U U' : Y.Opens} (i : op U ⟶ op U') :
    (⋀[Γ(Y, U)]^d Γ(gY.kaehler, U)) →+ Γ(gX.topDifferentials d, φ ⁻¹ᵁ U') :=
  ((gX.topDifferentials d).presheaf.map ((Opens.map φ.base).map i.unop).op).hom.comp (kdfun gY gX φ
      hφ d U)

lemma L₁_smul {U U' : Y.Opens} (i : op U ⟶ op U') (r : Γ(Y, U)) (x : ⋀[Γ(Y, U)]^d Γ(gY.kaehler, U))
    :
    L₁ gY gX φ hφ d i (r • x) = (φ.app U').hom (Y.presheaf.map i r) • L₁ gY gX φ hφ d i x := by
  have h1 := congrArg (kdfun gY gX φ hφ d U')
    ((ExteriorSections.pre gY d).map_smul i r (show (ExteriorSections.pre gY d).obj (op U) from x))
  exact h1.trans (kdfun_smul gY gX φ hφ d U' _ _)

lemma L₂_smul {U U' : Y.Opens} (i : op U ⟶ op U') (r : Γ(Y, U)) (x : ⋀[Γ(Y, U)]^d Γ(gY.kaehler, U))
    :
    L₂ gY gX φ hφ d i (r • x) = (φ.app U').hom (Y.presheaf.map i r) • L₂ gY gX φ hφ d i x := by
  change (gX.topDifferentials d).presheaf.map ((Opens.map φ.base).map i.unop).op (kdfun gY gX φ hφ d
      U (r • x)) = _
  rw [kdfun_smul, ← φ_naturality_apply]
  exact Scheme.Modules.map_smul _ _ _ _

lemma L₁_ιMulti {U U' : Y.Opens} (i : op U ⟶ op U') (m : Fin d → Γ(gY.kaehler, U)) :
    L₁ gY gX φ hφ d i (exteriorPower.ιMulti _ d m) =
      ExteriorSections.unitD gX d (φ ⁻¹ᵁ U')
        (exteriorPower.ιMulti _ d (fun k => k1h gY gX φ hφ U' (gY.kaehler.presheaf.map i (m k))))
            := by
  have h1 := congrArg (kdfun gY gX φ hφ d U') (PresheafOfModules.exteriorPower_map_ιMulti d
      gY.kaehler.val i m)
  exact h1.trans (kdfun_ιMulti gY gX φ hφ d U' _)

lemma L₂_ιMulti {U U' : Y.Opens} (i : op U ⟶ op U') (m : Fin d → Γ(gY.kaehler, U)) :
    L₂ gY gX φ hφ d i (exteriorPower.ιMulti _ d m) =
      ExteriorSections.unitD gX d (φ ⁻¹ᵁ U')
        (exteriorPower.ιMulti _ d (fun k => k1h gY gX φ hφ U' (gY.kaehler.presheaf.map i (m k))))
            := by
  change (gX.topDifferentials d).presheaf.map ((Opens.map φ.base).map i.unop).op
    (kdfun gY gX φ hφ d U (exteriorPower.ιMulti _ d m)) = _
  rw [kdfun_ιMulti, map_unitD]
  have h2 := PresheafOfModules.exteriorPower_map_ιMulti d gX.kaehler.val ((Opens.map φ.base).map
      i.unop).op
    (fun k => k1h gY gX φ hφ U (m k))
  refine (congrArg (ExteriorSections.unitD gX d (φ ⁻¹ᵁ U')) h2).trans ?_
  congr 1; congr 1
  funext k
  exact map_k1h gY gX φ hφ i (m k)

lemma kdfun_naturality {U U' : Y.Opens} (i : op U ⟶ op U') :
    L₁ gY gX φ hφ d i = L₂ gY gX φ hφ d i := by
  refine Λext d (fun r x hx => ?_) (fun m => ?_)
  · exact (L₁_smul gY gX φ hφ d i r x).trans
      ((congrArg (_ • ·) hx).trans (L₂_smul gY gX φ hφ d i r x).symm)
  · exact (L₁_ιMulti gY gX φ hφ d i m).trans (L₂_ιMulti gY gX φ hφ d i m).symm

def kdAb : (ExteriorSections.pre gY d).presheaf ⟶ ((Scheme.Modules.pushforward φ).obj
    (gX.topDifferentials d)).val.presheaf where
  app U := AddCommGrpCat.ofHom (kdfun gY gX φ hφ d U.unop)
  naturality {U U'} i := by
    apply ConcreteCategory.hom_ext
    intro w
    exact DFunLike.congr_fun (kdfun_naturality gY gX φ hφ d i) w

def kdpre : ExteriorSections.pre gY d ⟶ ((Scheme.Modules.pushforward φ).obj (gX.topDifferentials
    d)).val :=
  PresheafOfModules.homMk (kdAb gY gX φ hφ d) (fun U r w => by
    obtain ⟨U⟩ := U
    exact kdfun_smul gY gX φ hφ d U r w)

def kd : gY.topDifferentials d ⟶ (Scheme.Modules.pushforward φ).obj (gX.topDifferentials d) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv
      (ExteriorSections.pre gY d) ((Scheme.Modules.pushforward φ).obj (gX.topDifferentials d))).symm
    (kdpre gY gX φ hφ d)

lemma kd_unitD (U : Y.Opens) (w : ⋀[Γ(Y, U)]^d Γ(gY.kaehler, U)) :
    (kd gY gX φ hφ d).app U (ExteriorSections.unitD gY d U w) =
      (kdfun gY gX φ hφ d U w : Γ(gX.topDifferentials d, φ ⁻¹ᵁ U)) := by
  have h := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv_unit
      (ExteriorSections.pre gY d)
    ((Scheme.Modules.pushforward φ).obj (gX.topDifferentials d)) (kd gY gX φ hφ d)
  let e := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv
    (ExteriorSections.pre gY d) ((Scheme.Modules.pushforward φ).obj (gX.topDifferentials d))
  have he := (e.apply_symm_apply (kdpre gY gX φ hφ d)).symm.trans h
  exact (congrArg (fun (q : ExteriorSections.pre gY d ⟶ _) => (q.app (op U)).hom
    (show (ExteriorSections.pre gY d).obj (op U) from w)) he).symm

def θ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d :=
  ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv _ _).symm (kd gY gX φ hφ d)

lemma θ_pullbackLocalSection (U : Y.Opens) (s : Γ(gY.topDifferentials d, U)) :
    (θ gY gX φ hφ d).app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ s) =
      ((kd gY gX φ hφ d).app U s : Γ(gX.topDifferentials d, φ ⁻¹ᵁ U)) :=
  Scheme.Modules.homEquiv_symm_app_pullbackLocalSection φ (kd gY gX φ hφ d) s

lemma key (U : Y.Opens) (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))) :
    let _ : Algebra A Γ(Y, U) := gY.sectionsAlgebra U
    let _ : Algebra B Γ(X, φ ⁻¹ᵁ U) := gX.sectionsAlgebra (φ ⁻¹ᵁ U)
    let : Algebra Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := (φ.app U).hom.toAlgebra
    let : Algebra A Γ(X, φ ⁻¹ᵁ U) :=
      (CommRingCat.ofHom (algebraMap A B) ≫ gX.constToPresheaf.app (op (φ ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [IsScalarTower A B Γ(X, φ ⁻¹ᵁ U)] [IsScalarTower A Γ(Y, U) Γ(X, φ ⁻¹ᵁ U)],
    EA (f := (φ.app U).hom) d (k1h gY gX φ hφ U) (k1h_smul gY gX φ hφ U)
        (exteriorPower.map d (gY.kaehlerToSectionsₗ U) η) =
      exteriorPower.map d (gX.kaehlerToSectionsₗ (φ ⁻¹ᵁ U))
        (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d η) := by
  intro algYU algXV algYXV algAXV towerAB towerAY
  refine Λext_apply d
    (g₁ := (EA (f := (φ.app U).hom) d (k1h gY gX φ hφ U) (k1h_smul gY gX φ hφ U)).comp
      (exteriorPower.map d (gY.kaehlerToSectionsₗ U)).toAddMonoidHom)
    (g₂ := (exteriorPower.map d (gX.kaehlerToSectionsₗ (φ ⁻¹ᵁ U))).toAddMonoidHom.comp
      (let _ : Module Γ(Y, U) (⋀[Γ(X, φ ⁻¹ᵁ U)]^d (Ω[Γ(X, φ ⁻¹ᵁ U)⁄B])) :=
        NeronModelInfra.TopFormOrder.moduleAlong Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) _
       (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d).toAddMonoidHom))
    (fun r x hx => ?_) (fun ω => ?_) η
  · change EA d (k1h gY gX φ hφ U) (k1h_smul gY gX φ hφ U) (exteriorPower.map d
      (gY.kaehlerToSectionsₗ U) (r • x)) =
      exteriorPower.map d (gX.kaehlerToSectionsₗ (φ ⁻¹ᵁ U))
        (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d (r • x))
    rw [map_smul, EA_smul]
    have hx' : EA d (k1h gY gX φ hφ U) (k1h_smul gY gX φ hφ U) (exteriorPower.map d
        (gY.kaehlerToSectionsₗ U) x) =
        exteriorPower.map d (gX.kaehlerToSectionsₗ (φ ⁻¹ᵁ U))
          (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d x) := hx
    rw [hx']
    have hts : NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d (r • x) =
        algebraMap Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) r • NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U)
            Γ(X, φ ⁻¹ᵁ U) d x :=
      topFormMap_smul ..
    have hms := (exteriorPower.map d (gX.kaehlerToSectionsₗ (φ ⁻¹ᵁ U))).map_smul ((φ.app U).hom r)
      (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d x)
    exact hms.symm.trans (congrArg (exteriorPower.map d (gX.kaehlerToSectionsₗ (φ ⁻¹ᵁ U))) hts.symm)
  · change EA d (k1h gY gX φ hφ U) (k1h_smul gY gX φ hφ U)
        (exteriorPower.map d (gY.kaehlerToSectionsₗ U) (exteriorPower.ιMulti _ d ω)) =
      exteriorPower.map d (gX.kaehlerToSectionsₗ (φ ⁻¹ᵁ U))
        (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d (exteriorPower.ιMulti _
            d ω))
    have hleft := congrArg
      (EA d (k1h gY gX φ hφ U) (k1h_smul gY gX φ hφ U))
      (exteriorPower.map_apply_ιMulti (gY.kaehlerToSectionsₗ U) ω)
    have hright := congrArg (exteriorPower.map d (gX.kaehlerToSectionsₗ (φ ⁻¹ᵁ U)))
      (@topFormMap_ιMulti A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U)
        _ _ _ _ algYU _ algYXV algXV algAXV towerAY towerAB d ω)
    refine hleft.trans ((EA_ιMulti (k1h gY gX φ hφ U)
      (k1h_smul gY gX φ hφ U) _).trans ?_)
    refine Eq.trans ?_ (hright.trans
      (exteriorPower.map_apply_ιMulti (gX.kaehlerToSectionsₗ (φ ⁻¹ᵁ U)) _)).symm
    apply congrArg (exteriorPower.ιMulti Γ(X, φ ⁻¹ᵁ U) d)
    funext i
    change k1h gY gX φ hφ U (gY.kaehlerToSections U (ω i)) =
      gX.kaehlerToSections (φ ⁻¹ᵁ U) (KaehlerDifferential.map A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) (ω i))
    refine (k1_kaehlerToSections gY gX φ hφ U (ω i)).trans ?_
    rfl

omit hφ in
lemma emap_eq_topFormMap {V W : X.Opens} (h : W ≤ V) (z : ⋀[Γ(X, V)]^d (gX.kaehlerPresheaf.obj (op
    V))) :
    let _ : Algebra B Γ(X, V) := gX.sectionsAlgebra V
    let _ : Algebra B Γ(X, W) := gX.sectionsAlgebra W
    let : Algebra Γ(X, V) Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    ∀ [IsScalarTower B Γ(X, V) Γ(X, W)],
    ExteriorSections.emap gX d h z = NeronModelInfra.TopFormOrder.topFormMap B B Γ(X, V) Γ(X, W) d z
        := by
  intro algXV algXW algVW towerBVW
  refine Λext_apply d
    (g₁ := ((ExteriorSections.preK gX d).map (homOfLE h).op).hom.toAddMonoidHom)
    (g₂ := (let _ : Module Γ(X, V) (⋀[Γ(X, W)]^d (Ω[Γ(X, W)⁄B])) :=
        NeronModelInfra.TopFormOrder.moduleAlong Γ(X, V) Γ(X, W) _
       (NeronModelInfra.TopFormOrder.topFormMap B B Γ(X, V) Γ(X, W) d).toAddMonoidHom))
    (fun r x hx => ?_) (fun ω => ?_) z
  · have hx' : ExteriorSections.emap gX d h x = NeronModelInfra.TopFormOrder.topFormMap B B Γ(X, V)
      Γ(X, W) d x := hx
    change ExteriorSections.emap gX d h (r • x) = NeronModelInfra.TopFormOrder.topFormMap B B Γ(X,
        V) Γ(X, W) d (r • x)
    refine (ExteriorSections.emap_smul gX d h r x).trans ?_
    rw [hx']
    have hts : NeronModelInfra.TopFormOrder.topFormMap B B Γ(X, V) Γ(X, W) d (r • x) =
        algebraMap Γ(X, V) Γ(X, W) r • NeronModelInfra.TopFormOrder.topFormMap B B Γ(X, V) Γ(X, W) d
            x :=
      topFormMap_smul ..
    exact hts.symm
  · change ExteriorSections.emap gX d h (exteriorPower.ιMulti _ d ω) =
      NeronModelInfra.TopFormOrder.topFormMap B B Γ(X, V) Γ(X, W) d (exteriorPower.ιMulti _ d ω)
    exact (ExteriorSections.emap_ιMulti gX d h ω).trans
      (@topFormMap_ιMulti B B Γ(X, V) Γ(X, W)
        _ _ _ _ algXV _ algVW algXW algXW towerBVW inferInstance d ω).symm

omit hφ in
lemma tower_sections {V W : X.Opens} (h : W ≤ V) :
    let _ : Algebra B Γ(X, V) := gX.sectionsAlgebra V
    let _ : Algebra B Γ(X, W) := gX.sectionsAlgebra W
    let : Algebra Γ(X, V) Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    IsScalarTower B Γ(X, V) Γ(X, W) := by
  intro algXV algXW algVW
  refine IsScalarTower.of_algebraMap_eq fun b => ?_
  have := gX.constToPresheaf.naturality (homOfLE h).op
  have h' := congrArg (fun ψ => ψ.hom b) this
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, CommRingCat.hom_comp]
      at h'
  exact h'

theorem main :
    ∃ θ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d,
      ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ U),
        let _ : Algebra A Γ(Y, U) := gY.sectionsAlgebra U
        let _ : Algebra B Γ(X, W) := gX.sectionsAlgebra W
        let _ : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η)
                := by
  refine ⟨θ gY gX φ hφ d, ?_⟩
  intro U _ W _ hWU algYU algXW algYXW instAW instABW instAYW η
  let _ : Algebra B Γ(X, φ ⁻¹ᵁ U) := gX.sectionsAlgebra (φ ⁻¹ᵁ U)
  let : Algebra Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := (φ.app U).hom.toAlgebra
  let : Algebra A Γ(X, φ ⁻¹ᵁ U) :=
    (CommRingCat.ofHom (algebraMap A B) ≫ gX.constToPresheaf.app (op (φ ⁻¹ᵁ U))).hom.toAlgebra
  have : IsScalarTower A B Γ(X, φ ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (fac gY gX φ hφ U))
  let : Algebra Γ(X, φ ⁻¹ᵁ U) Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) Γ(X, W) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B Γ(X, φ ⁻¹ᵁ U) Γ(X, W) := tower_sections gX hWU
  rw [θ_pullbackLocalSection, ExteriorSections.topToSections_eq, kd_unitD, kdfun_apply, key gY gX φ
      hφ d U η]
  change ExteriorSections.resD gX d hWU (gX.topToSections d (φ ⁻¹ᵁ U)
    (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d η)) = _
  refine (ExteriorSections.resD_top gX d hWU
    (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d η)).trans ?_
  refine (congrArg (gX.topToSections d W) (emap_eq_topFormMap gX d hWU
    (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d η))).trans ?_
  have hA : NeronModelInfra.TopFormOrder.topFormMap B B Γ(X, φ ⁻¹ᵁ U) Γ(X, W) d
      (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d η) =
      NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η :=
    NeronModelInfra.TopFormOrder.topFormMap_topFormMap ..
  exact congrArg (gX.topToSections d W) hA

end Main

end Construction

end

end SchemeTheory.DifferentialPullback

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AbelianVarieties.NOSProofs.AffineGluing
open scoped TensorProduct

universe u

open SchemeTheory.DifferentialPullback

theorem exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (d : ℕ) :
    ∃ θ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d,
      ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ U),
        letI := gY.sectionsAlgebra U; letI := gX.sectionsAlgebra W
        letI : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η)
                :=
  Construction.main gY gX φ hφ d

end AlgebraicGeometry.Scheme.Hom
end

section

namespace SchemeTheory.DifferentialPullback

open AbelianVarieties.NOSProofs.AffineGluing

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

universe u

namespace BaseChange

theorem tensorKaehlerEquiv_one_tmul (R S A B : Type u) [CommRing R] [CommRing S] [CommRing A]
    [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra A B] [Algebra S B] [Algebra R B] [IsScalarTower R A B]
        [IsScalarTower R S B]
    [Algebra.IsPushout R S A B] (x : Ω[A⁄R]) :
    KaehlerDifferential.tensorKaehlerEquiv R S A B (1 ⊗ₜ x) = KaehlerDifferential.map R S A B x
        := by
  have h1 : ∀ y, y ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) →
      KaehlerDifferential.tensorKaehlerEquiv R S A B (1 ⊗ₜ y) = KaehlerDifferential.map R S A B y
          := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul, KaehlerDifferential.map_D]
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add, map_add, hy, hz, map_add]
    | smul a y _ hy =>
      rw [TensorProduct.tmul_smul, LinearMap.map_smul, ← IsScalarTower.algebraMap_smul B a (1 ⊗ₜ[A]
          y : B ⊗[A] Ω[A⁄R]),
        LinearEquiv.map_smul, hy, IsScalarTower.algebraMap_smul]
  exact h1 x (by rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top)

theorem appLE_congr' {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') (U : Y.Opens) (V : X.Opens) (e :
    V ≤ f ⁻¹ᵁ U) :
    f.appLE U V e = f'.appLE U V (h ▸ e) := by
  subst h; rfl

end BaseChange

end SchemeTheory.DifferentialPullback

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AbelianVarieties.NOSProofs.AffineGluing
open scoped TensorProduct

universe u

open SchemeTheory.DifferentialPullback

open SchemeTheory.DifferentialPullback.BaseChange in
theorem
    isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap A B)))) (d : ℕ)
    [SmoothOfRelativeDimension d gY]
    (θ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθ : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ
        U),
        letI := gY.sectionsAlgebra U; letI := gX.sectionsAlgebra W
        letI : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η))
                :
    IsIso θ := by
  classical
  have key : ∀ x : X, ∃ (V : X.Opens) (p : Γ((Scheme.Modules.pullback φ).obj (gY.topDifferentials
      d), V)),
      x ∈ V ∧ Scheme.Modules.IsFrameOn p V ∧ Scheme.Modules.IsFrameOn (θ.app V p) V := by
    intro x
    obtain ⟨U₀, hyU₀, _, he⟩ :=
      AlgebraicGeometry.Scheme.Hom.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension
          gY d (φ.base x)
    obtain ⟨U, hU, hyU, hUU₀⟩ := exists_isAffineOpen_mem_and_subset hyU₀
    let algAU : Algebra A Γ(Y, U) := gY.sectionsAlgebra U
    obtain ⟨bU, _⟩ := he U hUU₀ hU
    have hbij : Function.Bijective (gY.kaehlerToSectionsₗ U) :=
      AlgebraicGeometry.Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen gY hU
    let κU : (Ω[Γ(Y, U)⁄A]) ≃ₗ[Γ(Y, U)] Γ(gY.kaehler, U) := LinearEquiv.ofBijective
        (gY.kaehlerToSectionsₗ U) hbij
    let η : Module.Basis (Fin d) Γ(Y, U) (Ω[Γ(Y, U)⁄A]) := bU.map κU.symm
    have hs : Scheme.Modules.IsFrameOn (gY.topToSections d U (exteriorPower.ιMulti Γ(Y, U) d η)) U
        := by
      refine AlgebraicGeometry.Scheme.Hom.isFrameOn_topToSections_iotaMulti_of_forall_exists_basis
          gY d hU η fun W hW hWaff => ?_
      intro algW algUW tower
      exact AlgebraicGeometry.Scheme.Hom.exists_basis_kaehlerDifferential_map_of_isAffineOpen_le gY
          hU hWaff hW (ι := Fin d) η
    have hp := AlgebraicGeometry.Scheme.Modules.IsFrameOn.pullbackLocalSection φ hs
    obtain ⟨hW₀, hPO⟩ :=
        AlgebraicGeometry.Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback gY gX φ hφ U
        hU
    let algBW : Algebra B Γ(X, φ ⁻¹ᵁ U) := gX.sectionsAlgebra (φ ⁻¹ᵁ U)
    let algUW : Algebra Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := (φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom.toAlgebra
    let algAW : Algebra A Γ(X, φ ⁻¹ᵁ U) := ((algebraMap B Γ(X, φ ⁻¹ᵁ U)).comp (algebraMap A
        B)).toAlgebra
    have : IsScalarTower A B Γ(X, φ ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower A Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := by
      refine IsScalarTower.of_algebraMap_eq fun a => ?_
      have happ := congrArg
        (fun q : Γ(Y, U) ⟶ Γ(X, φ ⁻¹ᵁ U) =>
          q.hom ((gY.constToPresheaf.app (op U)).hom a))
        (φ.appLE_eq_app (U := U))
      exact (Construction.fac_apply gY gX φ hφ.w U a).symm.trans happ.symm
    have : Algebra.IsPushout A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := hPO
    let η₀' : Fin d → Ω[Γ(X, φ ⁻¹ᵁ U)⁄B] := fun i => KaehlerDifferential.map A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ
        U) (η i)
    let η₀ : Module.Basis (Fin d) Γ(X, φ ⁻¹ᵁ U) (Ω[Γ(X, φ ⁻¹ᵁ U)⁄B]) :=
      (Algebra.TensorProduct.basis Γ(X, φ ⁻¹ᵁ U) η).map
        (KaehlerDifferential.tensorKaehlerEquiv A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U))
    have hη₀ : ∀ i, η₀ i = η₀' i := by
      intro i
      simp only [η₀, η₀', Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
      exact tensorKaehlerEquiv_one_tmul A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) (η i)
    have hq := hθ U hU (φ ⁻¹ᵁ U) hW₀ le_rfl (exteriorPower.ιMulti Γ(Y, U) d η)
    have hid : (homOfLE (le_refl (φ ⁻¹ᵁ U))).op = 𝟙 (op (φ ⁻¹ᵁ U)) := rfl
    rw [hid, CategoryTheory.Functor.map_id] at hq
    have hRHS : NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d
        (exteriorPower.ιMulti Γ(Y, U) d η) = exteriorPower.ιMulti Γ(X, φ ⁻¹ᵁ U) d η₀' :=
      AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp.topFormMap_ιMulti
        A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) d η
    have hθp : θ.app (φ ⁻¹ᵁ U)
          (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U (exteriorPower.ιMulti Γ(Y, U)
              d η))) =
        gX.topToSections d (φ ⁻¹ᵁ U) (exteriorPower.ιMulti Γ(X, φ ⁻¹ᵁ U) d η₀') := by
      exact hq.trans (congrArg (gX.topToSections d (φ ⁻¹ᵁ U)) hRHS)
    refine ⟨φ ⁻¹ᵁ U, _, hyU, hp, ?_⟩
    rw [hθp]
    refine AlgebraicGeometry.Scheme.Hom.isFrameOn_topToSections_iotaMulti_of_forall_exists_basis gX
        d hW₀ η₀' fun W' hW' hW'aff => ?_
    intro algW' algWW' tower
    obtain ⟨b', hb'⟩ :=
        AlgebraicGeometry.Scheme.Hom.exists_basis_kaehlerDifferential_map_of_isAffineOpen_le gX hW₀
        hW'aff hW' (ι := Fin d) η₀
    exact ⟨b', fun i => by rw [hb' i, hη₀ i]⟩
  choose V p hV using key
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top θ V ?_ p (fun x => θ.app
      (V x) (p x))
    (fun x => (hV x).2.1) (fun x => (hV x).2.2) (fun x => rfl)
  exact top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (hV x).1⟩

end AlgebraicGeometry.Scheme.Hom
end

section

namespace SchemeTheory.DifferentialPullback

open AbelianVarieties.NOSProofs.AffineGluing

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

open TopologicalSpace

namespace Locality

theorem app_naturality {X : Scheme.{u}} {M N : X.Modules} (θ : M ⟶ N) {V W : X.Opens} (i : W ⟶ V)
    (x : Γ(M, V)) :
    N.presheaf.map i.op (θ.app V x) = θ.app W (M.presheaf.map i.op x) := by
  have h := θ.mapPresheaf.naturality i.op
  have h' := congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M, V) → Γ(N, W))) h) x
  exact h'.symm

theorem algebraMap_comm {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (U : Y.Opens) (W : X.Opens) (hWU : W ≤ φ ⁻¹ᵁ U) (a : A) :
    (φ.appLE U W hWU) ((gY.constToPresheaf.app (op U)) a) =
      (gX.constToPresheaf.app (op W)) (algebraMap A B a) := by
  have hfac := Construction.fac_apply gY gX φ hφ U a
  have hnat := gX.constToPresheaf.naturality (homOfLE hWU).op
  have hnat' := congrArg (fun q => q.hom (algebraMap A B a)) hnat
  change (X.presheaf.map (homOfLE hWU).op).hom
    ((φ.app U).hom ((gY.constToPresheaf.app (op U)).hom a)) = _
  rw [hfac]
  exact hnat'.symm

end Locality

end DifferentialPullback
end SchemeTheory
end
section
open SchemeTheory
open SchemeTheory.DifferentialPullback
open AbelianVarieties.NOSProofs.AffineGluing

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

open TopologicalSpace

theorem AlgebraicGeometry.Scheme.Hom.eq_of_map_pullbackLocalSection_topToSections_eq
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (d : ℕ)
    (θ θ' : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθ : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ
        U),
        letI := gY.sectionsAlgebra U; letI := gX.sectionsAlgebra W
        letI : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η))
    (hθ' : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ
        ⁻¹ᵁ U),
        letI := gY.sectionsAlgebra U; letI := gX.sectionsAlgebra W
        letI : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ'.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η))
                :
    θ = θ' := by
  have key : ∀ (U : Y.Opens) (hU : IsAffineOpen U) (s : Γ(gY.topDifferentials d, U)),
      θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ s) =
        θ'.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ s) := by
    intro U hU s
    obtain ⟨η, rfl⟩ := (gY.topToSections_bijective_of_isAffineOpen d hU).2 s
    refine AffineSections.sec_ext (gX.topDifferentials d)
      (fun i : {W : X.affineOpens // (W : X.Opens) ≤ φ ⁻¹ᵁ U} => (i.1 : X.Opens)) (φ ⁻¹ᵁ U)
      (fun i => i.2) ?_ _ _ ?_
    · intro x hx
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hx (φ ⁻¹ᵁ U).2
      exact ⟨⟨⟨W, hW⟩, hWU⟩, hxW⟩
    · rintro ⟨⟨W, hW⟩, hWU⟩
      let _ : Algebra A Γ(Y, U) := gY.sectionsAlgebra U
      let _ : Algebra B Γ(X, W) := gX.sectionsAlgebra W
      let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
      let : Algebra A Γ(X, W) :=
        ((algebraMap Γ(Y, U) Γ(X, W)).comp (algebraMap A Γ(Y, U))).toAlgebra
      have : IsScalarTower A Γ(Y, U) Γ(X, W) := IsScalarTower.of_algebraMap_eq' rfl
      have : IsScalarTower A B Γ(X, W) :=
        IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => Locality.algebraMap_comm gY gX φ hφ U
            W hWU a)
      exact (hθ U hU W hW hWU η).trans (hθ' U hU W hW hWU η).symm
  apply Scheme.Modules.pullback_hom_ext
  intro U s
  refine AffineSections.sec_ext (gX.topDifferentials d)
    (fun i : {U' : Y.affineOpens // (U' : Y.Opens) ≤ U} => φ ⁻¹ᵁ (i.1 : Y.Opens)) (φ ⁻¹ᵁ U)
    (fun i => fun x hx => i.2 hx) ?_ _ _ ?_
  · intro x hx
    obtain ⟨_, ⟨U', hU', rfl⟩, hxU', hU'U⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
    exact ⟨⟨⟨U', hU'⟩, hU'U⟩, hxU'⟩
  · rintro ⟨⟨U', hU'⟩, hU'U⟩
    rw [Locality.app_naturality, Locality.app_naturality,
      Scheme.Modules.map_homOfLE_pullbackLocalSection φ hU'U]
    exact key U' hU' _
end

section

namespace SchemeTheory.DifferentialPullback

open AbelianVarieties.NOSProofs.AffineGluing

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

open TopologicalSpace

end SchemeTheory.DifferentialPullback

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AbelianVarieties.NOSProofs.AffineGluing
open scoped TensorProduct

universe u

open SchemeTheory.DifferentialPullback

theorem eq_pullbackComp_inv_app_comp_map_comp_of_map_pullbackLocalSection_topToSections_eq
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A
        C]
    [IsScalarTower A B C]
    {X Y Z : Scheme.{u}} (gZ : Z ⟶ Spec (CommRingCat.of A)) (gY : Y ⟶ Spec (CommRingCat.of B))
    (gX : X ⟶ Spec (CommRingCat.of C))
    (ψ : Y ⟶ Z) (hψ : ψ ≫ gZ = gY ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap B C))) (d : ℕ)
    (θψ : (Scheme.Modules.pullback ψ).obj (gZ.topDifferentials d) ⟶ gY.topDifferentials d)
    (hθψ : ∀ (U : Z.Opens) (_hU : IsAffineOpen U) (W : Y.Opens) (_hW : IsAffineOpen W) (hWU : W ≤ ψ
        ⁻¹ᵁ U),
        letI := gZ.sectionsAlgebra U; letI := gY.sectionsAlgebra W
        letI : Algebra Γ(Z, U) Γ(Y, W) := (ψ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(Y, W)] [IsScalarTower A B Γ(Y, W)] [IsScalarTower A Γ(Z, U) Γ(Y, W)]
          (η : ⋀[Γ(Z, U)]^d (gZ.kaehlerPresheaf.obj (op U))),
          (gY.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θψ.app (ψ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection ψ (gZ.topToSections d U η))) =
            gY.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Z, U) Γ(Y, W) d η))
    (θφ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθφ : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ
        ⁻¹ᵁ U),
        letI := gY.sectionsAlgebra U; letI := gX.sectionsAlgebra W
        letI : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra B Γ(X, W)] [IsScalarTower B C Γ(X, W)] [IsScalarTower B Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θφ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap B C Γ(Y, U) Γ(X, W) d η))
    (θ : (Scheme.Modules.pullback (φ ≫ ψ)).obj (gZ.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθ : ∀ (U : Z.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ (φ ≫
        ψ) ⁻¹ᵁ U),
        letI := gZ.sectionsAlgebra U; letI := gX.sectionsAlgebra W
        letI : Algebra Γ(Z, U) Γ(X, W) := ((φ ≫ ψ).appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A C Γ(X, W)] [IsScalarTower A Γ(Z, U) Γ(X, W)]
          (η : ⋀[Γ(Z, U)]^d (gZ.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app ((φ ≫ ψ) ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection (φ ≫ ψ) (gZ.topToSections
                  d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A C Γ(Z, U) Γ(X, W) d η))
                :
    θ = ((Scheme.Modules.pullbackComp φ ψ).app (gZ.topDifferentials d)).inv ≫
      (Scheme.Modules.pullback φ).map θψ ≫ θφ := by
  have hφψ : (φ ≫ ψ) ≫ gZ = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
    rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq A B C]
  have e2 : ∀ (U : Z.Opens) (s : Γ(gZ.topDifferentials d, U)),
      ((((Scheme.Modules.pullbackComp φ ψ).app (gZ.topDifferentials d)).inv ≫
        (Scheme.Modules.pullback φ).map θψ ≫ θφ).app ((φ ≫ ψ) ⁻¹ᵁ U))
          (Scheme.Modules.pullbackLocalSection (φ ≫ ψ) s) =
        θφ.app (φ ⁻¹ᵁ (ψ ⁻¹ᵁ U)) (Scheme.Modules.pullbackLocalSection φ
          (θψ.app (ψ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection ψ s))) := by
    intro U s
    have key : (((Scheme.Modules.pullbackComp φ ψ).app (gZ.topDifferentials d)).inv).app ((φ ≫ ψ)
        ⁻¹ᵁ U)
        (Scheme.Modules.pullbackLocalSection (φ ≫ ψ) s) =
        Scheme.Modules.pullbackLocalSection φ (Scheme.Modules.pullbackLocalSection ψ s) :=
      congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(gZ.topDifferentials d, U) →
          Γ((Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback ψ).obj (gZ.topDifferentials
              d)),
            (φ ≫ ψ) ⁻¹ᵁ U)))
        (Scheme.Modules.unit_app_comp_pullbackComp_inv φ ψ (gZ.topDifferentials d) U)) s
    rw [Scheme.Modules.pullbackLocalSection_app, Scheme.Modules.Hom.comp_app,
        Scheme.Modules.Hom.comp_app,
      CategoryTheory.comp_apply, CategoryTheory.comp_apply, key]
    rfl
  refine AlgebraicGeometry.Scheme.Hom.eq_of_map_pullbackLocalSection_topToSections_eq gZ gX (φ ≫ ψ)
      hφψ d
    θ _ hθ ?_
  intro U hU W hW hWU iA iT₁ iT₂ η
  rw [e2 U (gZ.topToSections d U η), ← hθ U hU W hW hWU η]
  let ι : Type u := {p : Y.affineOpens × X.affineOpens //
    (p.1 : Y.Opens) ≤ ψ ⁻¹ᵁ U ∧ (p.2 : X.Opens) ≤ W ∧ (p.2 : X.Opens) ≤ φ ⁻¹ᵁ (p.1 : Y.Opens)}
  refine AffineSections.sec_ext (gX.topDifferentials d) (fun i : ι => (i.1.2 : X.Opens)) W (fun i =>
      i.2.2.1)
    ?_ _ _ ?_
  · intro x hx
    have hx' : φ.base x ∈ (ψ ⁻¹ᵁ U : Y.Opens) := hWU hx
    obtain ⟨_, ⟨W', hW', rfl⟩, hxW', hW'U⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx' (ψ ⁻¹ᵁ U).2
    have hx'' : x ∈ (W ⊓ φ ⁻¹ᵁ W' : X.Opens) := ⟨hx, hxW'⟩
    obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxW₀, hW₀le⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx'' (W ⊓ φ ⁻¹ᵁ W').2
    exact ⟨⟨⟨⟨W', hW'⟩, ⟨W₀, hW₀⟩⟩, hW'U, fun y hy => (hW₀le hy).1, fun y hy => (hW₀le hy).2⟩, hxW₀⟩
  · rintro ⟨⟨⟨W', hW'⟩, ⟨W₀, hW₀⟩⟩, hW'U, hW₀W, hW₀W'⟩
    have h₀ : W₀ ≤ (φ ≫ ψ) ⁻¹ᵁ U := hW₀W.trans hWU
    have hφW' : φ ⁻¹ᵁ W' ≤ φ ⁻¹ᵁ (ψ ⁻¹ᵁ U) := fun y hy => hW'U hy
    let algAU : Algebra A Γ(Z, U) := gZ.sectionsAlgebra U
    let algBW : Algebra B Γ(Y, W') := gY.sectionsAlgebra W'
    let algCW : Algebra C Γ(X, W₀) := gX.sectionsAlgebra W₀
    let algUW : Algebra Γ(Z, U) Γ(Y, W') := (ψ.appLE U W' hW'U).hom.toAlgebra
    let algWW : Algebra Γ(Y, W') Γ(X, W₀) := (φ.appLE W' W₀ hW₀W').hom.toAlgebra
    let algUW₀ : Algebra Γ(Z, U) Γ(X, W₀) := ((φ ≫ ψ).appLE U W₀ h₀).hom.toAlgebra
    have towerUWW : IsScalarTower Γ(Z, U) Γ(Y, W') Γ(X, W₀) := IsScalarTower.of_algebraMap_eq' (by
      change ((φ ≫ ψ).appLE U W₀ h₀).hom = (φ.appLE W' W₀ hW₀W').hom.comp (ψ.appLE U W' hW'U).hom
      rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE])
    let algAW : Algebra A Γ(Y, W') := ((algebraMap Γ(Z, U) Γ(Y, W')).comp (algebraMap A Γ(Z,
        U))).toAlgebra
    have towerAUW : IsScalarTower A Γ(Z, U) Γ(Y, W') := IsScalarTower.of_algebraMap_eq' rfl
    have towerABW : IsScalarTower A B Γ(Y, W') :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => Locality.algebraMap_comm gZ gY ψ hψ U W'
          hW'U a)
    let algBW₀ : Algebra B Γ(X, W₀) := ((algebraMap Γ(Y, W') Γ(X, W₀)).comp (algebraMap B Γ(Y,
        W'))).toAlgebra
    have towerBWW : IsScalarTower B Γ(Y, W') Γ(X, W₀) := IsScalarTower.of_algebraMap_eq' rfl
    have towerBCW : IsScalarTower B C Γ(X, W₀) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun b => Locality.algebraMap_comm gY gX φ hφ W'
          W₀ hW₀W' b)
    let algAW₀ : Algebra A Γ(X, W₀) := ((algebraMap Γ(Z, U) Γ(X, W₀)).comp (algebraMap A Γ(Z,
        U))).toAlgebra
    have towerAUW₀ : IsScalarTower A Γ(Z, U) Γ(X, W₀) := IsScalarTower.of_algebraMap_eq' rfl
    have towerACW : IsScalarTower A C Γ(X, W₀) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a =>
        Locality.algebraMap_comm gZ gX (φ ≫ ψ) hφψ U W₀ h₀ a)
    conv_rhs =>
      rw [AffineSections.map_map (gX.topDifferentials d) (homOfLE hWU) (homOfLE hW₀W) (homOfLE h₀),
        hθ U hU W₀ hW₀ h₀ η]
    have h₀' : W₀ ≤ φ ⁻¹ᵁ (ψ ⁻¹ᵁ U) := hW₀W'.trans hφW'
    refine (AffineSections.map_map (gX.topDifferentials d)
      (homOfLE hWU) (homOfLE hW₀W) (homOfLE h₀) _).trans ?_
    refine (AffineSections.map_map (gX.topDifferentials d)
      (homOfLE hφW') (homOfLE hW₀W') (homOfLE h₀') _).symm.trans ?_
    rw [Locality.app_naturality θφ (homOfLE hφW'),
      Scheme.Modules.map_homOfLE_pullbackLocalSection φ hW'U,
      hθψ U hU W' hW' hW'U η]
    have hcomp := @NeronModelInfra.TopFormOrder.topFormMap_topFormMap
      A B C Γ(Z, U) Γ(Y, W') Γ(X, W₀) _ _ _ _ _ _ _ _ _ _
      algAU algBW algCW algUW algWW algUW₀ towerUWW
      algAW towerAUW towerABW algBW₀ towerBWW towerBCW
      algAW₀ towerAUW₀ towerACW d η
    refine (hθφ W' hW' W₀ hW₀ hW₀W'
      (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Z, U) Γ(Y, W') d η)).trans ?_
    exact congrArg (gX.topToSections d W₀) hcomp

end AlgebraicGeometry.Scheme.Hom
end

end Src_DotTwoNeronPort179

section Src_DotTwoNeronPort275

section ProofImplementation

open AlgebraicGeometry.Scheme.Hom (le_preimage_top)

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.ReesCechApproximation

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open TopologicalSpace
open AlgebraicGeometry
open Polynomial

universe u

noncomputable section

namespace SolKS

lemma preimage_iInf {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} [Finite ι] (U : ι → Y.Opens) :
    f ⁻¹ᵁ (⨅ j, U j) = ⨅ j, f ⁻¹ᵁ (U j) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, Scheme.Hom.preimage_inf, ih]

lemma appLE_congr_hom {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens) (V : Y.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' :=
  AlgebraicGeometry.Scheme.Hom.appLE_congr_hom h U V e e'

section Setup

variable {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A))

def Rr : Type u := ↥(reesAlgebra I)

scoped instance : CommRing (Rr I) := inferInstanceAs (CommRing ↥(reesAlgebra I))
scoped instance : Algebra A (Rr I) := inferInstanceAs (Algebra A ↥(reesAlgebra I))
scoped instance [IsNoetherianRing A] : IsNoetherianRing (Rr I) :=
  inferInstanceAs (IsNoetherianRing ↥(reesAlgebra I))

abbrev Rr.val (r : Rr I) : A[X] := (show ↥(reesAlgebra I) from r).1

lemma Rr.coeff_mem (r : Rr I) (i : ℕ) : (Rr.val I r).coeff i ∈ I ^ i :=
  (mem_reesAlgebra_iff _ _).mp (show ↥(reesAlgebra I) from r).2 i

abbrev Rr.mk (p : A[X]) (hp : p ∈ reesAlgebra I) : Rr I := (show ↥(reesAlgebra I) from ⟨p, hp⟩)

abbrev Rr.incl : Rr I →+* A[X] := (reesAlgebra I).val.toRingHom

abbrev sA : Spec (CommRingCat.of (Rr I)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Rr I)))

abbrev sX : Spec (CommRingCat.of A[X]) ⟶ Spec (CommRingCat.of (Rr I)) :=
  Spec.map (CommRingCat.ofHom (Rr.incl I))

abbrev P' : Scheme.{u} := pullback q (sA I)

abbrev fst' : P' I q ⟶ P := pullback.fst q (sA I)

abbrev π' : P' I q ⟶ Spec (CommRingCat.of (Rr I)) := pullback.snd q (sA I)

abbrev P₁ : Scheme.{u} := pullback (π' I q) (sX I)

abbrev g : P₁ I q ⟶ P' I q := pullback.fst (π' I q) (sX I)

abbrev snd₁ : P₁ I q ⟶ Spec (CommRingCat.of A[X]) := pullback.snd (π' I q) (sX I)

abbrev p₁ : P₁ I q ⟶ P := g I q ≫ fst' I q

lemma sX_sA : sX I ≫ sA I = Spec.map (CommRingCat.ofHom (algebraMap A A[X])) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma isPullback_P' : IsPullback (fst' I q) (π' I q) q (sA I) := IsPullback.of_hasPullback _ _

lemma isPullback_P₁ :
    IsPullback (p₁ I q) (snd₁ I q) q (Spec.map (CommRingCat.ofHom (algebraMap A A[X]))) := by
  rw [← sX_sA]
  exact IsPullback.paste_horiz (IsPullback.of_hasPullback (π' I q) (sX I)) (isPullback_P' I q)

scoped instance : IsAffineHom (g I q) := by
  have hBase : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom.{u}) :=
    isAffineHom_isStableUnderBaseChange
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom.{u})
    (self := hBase) (IsPullback.of_hasPullback (π' I q) (sX I)).flip
    (isAffineHom_of_isAffine (sX I))
scoped instance : IsAffineHom (fst' I q) := by
  have hBase : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom.{u}) :=
    isAffineHom_isStableUnderBaseChange
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom.{u})
    (self := hBase) (isPullback_P' I q).flip (isAffineHom_of_isAffine (sA I))

def alg (U : P.Opens) : A →+* Γ(P, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ q.appLE ⊤ U (le_preimage_top q U)).hom

lemma alg_res {U V : P.Opens} (h : V ≤ U) (a : A) :
    P.presheaf.map (homOfLE h).op (alg q U a) = alg q V a := by
  simp only [alg, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

def T (W : (P₁ I q).Opens) : Γ(P₁ I q, W) :=
  ((snd₁ I q).appLE ⊤ W (le_preimage_top (snd₁ I q) W)).hom
    ((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom X)

def θ (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) : Γ(P, U)[X] →+* Γ(P₁ I q, W) :=
  eval₂RingHom ((p₁ I q).appLE U W e).hom (T I q W)

lemma θ_C (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) (c : Γ(P, U)) :
    θ I q U W e (C c) = ((p₁ I q).appLE U W e).hom c := by
  exact Polynomial.eval₂_C _ _

lemma θ_X (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) :
    θ I q U W e X = T I q W := by
  exact Polynomial.eval₂_X _ _

lemma ΓSpecIso_inv_C (a : A) :
    (Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom (C a) =
      ((Spec.map (CommRingCat.ofHom (algebraMap A A[X]))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) := by
  have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A A[X]))
  have := congrArg (fun ψ : CommRingCat.of A ⟶ _ => ψ.hom a) hn
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this

lemma θ_map (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) (r : A[X]) :
    θ I q U W e (Polynomial.map (alg q U) r) =
      ((snd₁ I q).appLE ⊤ W (le_preimage_top (snd₁ I q) W)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom r) := by
  have key : ((θ I q U W e).comp (mapRingHom (alg q U))) =
      ((snd₁ I q).appLE ⊤ W (le_preimage_top (snd₁ I q) W)).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_C, θ_C]
      have lhs : ((p₁ I q).appLE U W e).hom (alg q U a) =
          ((p₁ I q ≫ q).appLE ⊤ W (le_preimage_top (p₁ I q ≫ q) W)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) := by
        simp only [alg, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      have rhs : ((snd₁ I q).appLE ⊤ W (le_preimage_top (snd₁ I q) W)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom (C a)) =
          ((snd₁ I q ≫ Spec.map (CommRingCat.ofHom (algebraMap A A[X]))).appLE ⊤ W
            (le_preimage_top (snd₁ I q ≫ Spec.map (CommRingCat.ofHom (algebraMap A A[X]))) W)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) := by
        rw [ΓSpecIso_inv_C, ← Scheme.Hom.appLE_top_eq_appTop,
          ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      rw [lhs, rhs]
      exact congrArg (fun φ => (CommRingCat.Hom.hom φ)
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a))
        (appLE_congr_hom (isPullback_P₁ I q).w ⊤ W _ _)
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_X, θ_X, T]
  exact congrArg (fun φ : A[X] →+* Γ(P₁ I q, W) => φ r) key

lemma θ_res {U U' : P.Opens} {W W' : (P₁ I q).Opens} (e : W ≤ p₁ I q ⁻¹ᵁ U)
    (e' : W' ≤ p₁ I q ⁻¹ᵁ U') (hU : U' ≤ U) (hW : W' ≤ W) (p : Γ(P, U)[X]) :
    (P₁ I q).presheaf.map (homOfLE hW).op (θ I q U W e p) =
      θ I q U' W' e' (Polynomial.map (P.presheaf.map (homOfLE hU).op).hom p) := by
  have key : ((P₁ I q).presheaf.map (homOfLE hW).op).hom.comp (θ I q U W e) =
      (θ I q U' W' e').comp (mapRingHom (P.presheaf.map (homOfLE hU).op).hom) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_C, θ_C]
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
        Scheme.Hom.map_appLE]
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_X, θ_X, T]
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  exact congrArg (fun φ : Γ(P, U)[X] →+* Γ(P₁ I q, W') => φ p) key

lemma θ_bijective {U : P.Opens} (hU : IsAffineOpen U) {W : (P₁ I q).Opens}
    (hW : W = p₁ I q ⁻¹ᵁ U ⊓ snd₁ I q ⁻¹ᵁ ⊤) :
    Function.Bijective (θ I q U W (hW.le.trans inf_le_left)) := by
  have H := isPullback_P₁ I q
  have h1 := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (UX := U)
    (le_preimage_top (Spec.map (CommRingCat.ofHom (algebraMap A A[X]))) ⊤)
    (le_preimage_top q U) hW (isAffineOpen_top _) (isAffineOpen_top _) hU
  have hP := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U)
    (le_preimage_top (Spec.map (CommRingCat.ofHom (algebraMap A A[X]))) ⊤)
    (le_preimage_top q U) hW).mp h1
  let ΦC : Γ(P, U) ⟶ CommRingCat.of Γ(P, U)[X] := CommRingCat.ofHom C
  let ΦX : Γ(Spec (CommRingCat.of A[X]), ⊤) ⟶ CommRingCat.of Γ(P, U)[X] :=
    (Scheme.ΓSpecIso (CommRingCat.of A[X])).hom ≫ CommRingCat.ofHom (mapRingHom (alg q U))
  have w : q.appLE ⊤ U (le_preimage_top q U) ≫ ΦC =
      (Spec.map (CommRingCat.ofHom (algebraMap A A[X]))).appLE ⊤ ⊤
        (le_preimage_top (Spec.map (CommRingCat.ofHom (algebraMap A A[X]))) ⊤) ≫ ΦX := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, ΦC, ΦX,
      CommRingCat.hom_ofHom, coe_mapRingHom]
    rw [Scheme.Hom.appLE_top_eq_appTop]
    change C ((q.appLE ⊤ U (le_preimage_top q U)).hom x) = Polynomial.map (alg q U)
      (((Spec.map (CommRingCat.ofHom (algebraMap A A[X]))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of A[X])).hom).hom x)
    rw [Scheme.ΓSpecIso_naturality]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_C]
    congr 1
    simp only [alg, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id_assoc]
  let Φ : Γ(P₁ I q, W) ⟶ CommRingCat.of Γ(P, U)[X] := hP.desc ΦC ΦX w
  have hΦl : (p₁ I q).appLE U W _ ≫ Φ = ΦC := hP.inl_desc _ _ _
  have hΦr : (snd₁ I q).appLE ⊤ W _ ≫ Φ = ΦX := hP.inr_desc _ _ _
  set θ' := θ I q U W (hW.le.trans inf_le_left)
  have h1 : Φ.hom.comp θ' = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, θ', θ_C, RingHom.id_apply]
      change (((p₁ I q).appLE U W _) ≫ Φ).hom c = C c
      rw [hΦl]; rfl
    · simp only [RingHom.coe_comp, Function.comp_apply, θ', θ_X, T, RingHom.id_apply]
      change ((snd₁ I q).appLE ⊤ W _ ≫ Φ).hom _ = X
      rw [hΦr]
      change Polynomial.map (alg q U) (((Scheme.ΓSpecIso (CommRingCat.of A[X])).inv ≫
        (Scheme.ΓSpecIso (CommRingCat.of A[X])).hom).hom X) = X
      rw [Iso.inv_hom_id]
      change Polynomial.map (alg q U) X = X
      exact Polynomial.map_X (alg q U)
  have h2 : Φ ≫ CommRingCat.ofHom θ' = 𝟙 _ := by
    refine hP.hom_ext ?_ ?_
    · rw [← Category.assoc, hΦl, Category.comp_id]
      ext c
      exact θ_C I q U W _ c
    · rw [← Category.assoc, hΦr, Category.comp_id]
      ext r
      change θ' (Polynomial.map (alg q U) ((Scheme.ΓSpecIso (CommRingCat.of A[X])).hom.hom r)) = _
      rw [θ_map]
      congr 1
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
  constructor
  · intro x y hxy
    have := congrArg Φ.hom hxy
    rwa [← RingHom.comp_apply, ← RingHom.comp_apply, h1] at this
  · intro z
    refine ⟨Φ.hom z, ?_⟩
    change (Φ ≫ CommRingCat.ofHom θ').hom z = z
    rw [h2]; rfl

lemma closure_eq_top {U : P.Opens} (hU : IsAffineOpen U) {W' : (P' I q).Opens}
    (hW' : W' = fst' I q ⁻¹ᵁ U ⊓ π' I q ⁻¹ᵁ ⊤) :
    Subring.closure (Set.range ((fst' I q).appLE U W' (hW'.le.trans inf_le_left)).hom ∪
      Set.range ((π' I q).appLE ⊤ W' (le_preimage_top (π' I q) W')).hom) = ⊤ := by
  have H := isPullback_P' I q
  have h1 := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (UX := U)
      (le_preimage_top (sA I) ⊤) (le_preimage_top q U) hW'
        (isAffineOpen_top _) (isAffineOpen_top _) hU
  have hP := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U)
    (le_preimage_top (sA I) ⊤) (le_preimage_top q U) hW').mp h1
  exact CommRingCat.closure_range_union_range_eq_top_of_isPushout hP

def algR (W' : (P' I q).Opens) : Rr I →+* Γ(P' I q, W') :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Rr I))).inv ≫ (π' I q).appLE ⊤ W'
    (le_preimage_top (π' I q) W')).hom

def algR₁ (W : (P₁ I q).Opens) : Rr I →+* Γ(P₁ I q, W) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Rr I))).inv ≫ (g I q ≫ π' I q).appLE ⊤ W
    (le_preimage_top (g I q ≫ π' I q) W)).hom

lemma algR₁_eq_θ (U : P.Opens) (W : (P₁ I q).Opens) (e : W ≤ p₁ I q ⁻¹ᵁ U) (r : Rr I) :
    algR₁ I q W r = θ I q U W e (Polynomial.map (alg q U) (Rr.val I r)) := by
  rw [θ_map]
  simp only [algR₁, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [appLE_congr_hom (pullback.condition (f := π' I q) (g := sX I)) ⊤ W _
    (le_preimage_top (snd₁ I q ≫ sX I) W),
    ← Scheme.Hom.appLE_comp_appLE (snd₁ I q) (sX I) ⊤ ⊤ W
        (le_preimage_top (sX I) ⊤) (le_preimage_top (snd₁ I q) W),
          CommRingCat.comp_apply, Scheme.Hom.appLE_top_eq_appTop]
  congr 1
  have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Rr.incl I))
  have := congrArg (fun ψ : CommRingCat.of (Rr I) ⟶ _ => ψ.hom r) hn
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at this
  exact this.symm

lemma g_appLE_algR (W' : (P' I q).Opens) (r : Rr I) :
    ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom (algR I q W' r) = algR₁ I q (g I q ⁻¹ᵁ W') r := by
  simp only [algR, algR₁, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

lemma algR_res {W W' : (P' I q).Opens} (h : W ≤ W') (r : Rr I) :
    (P' I q).presheaf.map (homOfLE h).op (algR I q W' r) = algR I q W r := by
  simp only [algR, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

lemma g_appLE_res {W W' : (P' I q).Opens} (h : W ≤ W') (x : Γ(P' I q, W')) :
    (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono h)).op
        (((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x) =
      ((g I q).appLE W (g I q ⁻¹ᵁ W) le_rfl).hom ((P' I q).presheaf.map (homOfLE h).op x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.map_appLE]

def φg : OModulePresheaf.Hom (OModulePresheaf.unit (π' I q))
    (OModulePresheaf.pushforwardUnit (π' I q) (g I q)) where
  app W' :=
    { toFun := fun x => ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        change ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom
            (algR I q W' r * (show Γ(P' I q, W') from x)) =
          algR₁ I q (g I q ⁻¹ᵁ W') r * ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x
        rw [map_mul, g_appLE_algR] }
  app_smul W' a x := by
    change ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom (a * (show Γ(P' I q, W') from x)) =
      ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom a *
        ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x
    exact map_mul _ a x
  naturality {W W'} h := by
    refine LinearMap.ext fun x => ?_
    exact (g_appLE_res I q h x).symm

lemma φg_app (W' : (P' I q).Opens) (x : Γ(P' I q, W')) :
    (φg I q).app W' x = ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x := rfl

abbrev F' : OModulePresheaf (π' I q) := OModulePresheaf.im (φg I q)

abbrev F'val {W' : (P' I q).Opens} (y : (F' I q).obj W') : Γ(P₁ I q, g I q ⁻¹ᵁ W') := y.1

lemma F'_exists {W' : (P' I q).Opens} (y : (F' I q).obj W') :
    ∃ x, ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x = F'val I q y :=
  LinearMap.mem_range.mp y.2

lemma mem_F'_iff (W' : (P' I q).Opens)
    (y : (OModulePresheaf.pushforwardUnit (π' I q) (g I q)).obj W') :
    y ∈ LinearMap.range ((φg I q).app W') ↔
      ∃ x, ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom x = (show Γ(P₁ I q, g I q ⁻¹ᵁ W') from y) :=
  LinearMap.mem_range

lemma F'_res_val {W W' : (P' I q).Opens} (h : W ≤ W') (y : (F' I q).obj W') :
    F'val I q ((F' I q).res h y) =
      (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono h)).op (F'val I q y) := rfl

lemma F'_smul_val (W' : (P' I q).Opens) (a : Γ(P' I q, W')) (y : (F' I q).obj W') :
    F'val I q (a • y) = ((g I q).appLE W' (g I q ⁻¹ᵁ W') le_rfl).hom a * F'val I q y := rfl

lemma F'_rsmul_val (W' : (P' I q).Opens) (r : Rr I) (y : (F' I q).obj W') :
    F'val I q (r • y) = algR₁ I q (g I q ⁻¹ᵁ W') r * F'val I q y := rfl

lemma F'_add_val (W' : (P' I q).Opens) (y y' : (F' I q).obj W') :
    F'val I q (y + y') = F'val I q y + F'val I q y' := rfl

lemma F'_zero_val (W' : (P' I q).Opens) : F'val I q (0 : (F' I q).obj W') = 0 := rfl

lemma F'_ext {W' : (P' I q).Opens} {y y' : (F' I q).obj W'} (h : F'val I q y = F'val I q y') :
    y = y' := Subtype.ext h

lemma isCoherent_F' : (F' I q).IsCoherent := fun U => by
  have : Module.Finite Γ(P' I q, U.1) ((OModulePresheaf.unit (π' I q)).obj U.1) :=
    inferInstanceAs (Module.Finite Γ(P' I q, U.1) Γ(P' I q, U.1))
  exact Module.Finite.of_surjective ((OModulePresheaf.kerImSES (φg I q)).proj.appSections U.1)
    ((OModulePresheaf.kerImSES (φg I q)).surjective U.1)

lemma res_eq_zero_iff_of_eq {X : Scheme.{u}} {W V₁ V₂ : X.Opens} (h : V₁ = V₂) (e₁ : V₁ ≤ W)
    (e₂ : V₂ ≤ W) (s : Γ(X, W)) :
    X.presheaf.map (homOfLE e₁).op s = 0 ↔ X.presheaf.map (homOfLE e₂).op s = 0 := by
  subst h; rfl

lemma isQuasicoherent_F' : (F' I q).IsQuasicoherent := by
  intro U f
  have hle : (P' I q).basicOpen f ≤ U.1 := (P' I q).basicOpen_le f
  constructor
  · intro x
    obtain ⟨a', ha'⟩ := F'_exists I q x
    have := U.2.isLocalization_basicOpen f
    obtain ⟨⟨a₀, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) a'
    let a₀' : (OModulePresheaf.unit (π' I q)).obj U.1 := a₀
    let y : (F' I q).obj U.1 := ⟨(φg I q).app U.1 a₀', ⟨a₀', rfl⟩⟩
    refine ⟨n, y, F'_ext I q ?_⟩
    rw [F'_res_val, F'_smul_val, ← ha']
    change (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono hle)).op
        (((g I q).appLE U.1 (g I q ⁻¹ᵁ U.1) le_rfl).hom a₀) = _
    dsimp only at h
    rw [mul_comm] at h
    change ((P' I q).presheaf.map (homOfLE hle).op).hom (f ^ n) * a' =
      ((P' I q).presheaf.map (homOfLE hle).op).hom a₀ at h
    rw [← map_mul, h, g_appLE_res]
  · intro y hy
    obtain ⟨x, hx⟩ := F'_exists I q y
    have h0 : (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono hle)).op (F'val I q y) = 0 :=
      congrArg Subtype.val hy
    set f₁ : Γ(P₁ I q, g I q ⁻¹ᵁ U.1) := ((g I q).appLE U.1 (g I q ⁻¹ᵁ U.1) le_rfl).hom f with hf₁
    have hopen : g I q ⁻¹ᵁ (P' I q).basicOpen f = (P₁ I q).basicOpen f₁ := by
      rw [Scheme.preimage_basicOpen, hf₁, Scheme.Hom.appLE_eq_app]
    rw [res_eq_zero_iff_of_eq hopen _ ((P₁ I q).basicOpen_le f₁)] at h0
    have := (U.2.preimage (g I q)).isLocalization_basicOpen f₁
    have h0' : algebraMap Γ(P₁ I q, g I q ⁻¹ᵁ U.1) Γ(P₁ I q, (P₁ I q).basicOpen f₁)
        (F'val I q y) = 0 := by
      rw [RingHom.algebraMap_toAlgebra]; exact h0
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f₁) _ _).mp h0'
    refine ⟨n, F'_ext I q ?_⟩
    rw [F'_smul_val, map_pow]
    exact hn

variable (K : P.OrderedAffineCover)

def K' : (P' I q).OrderedAffineCover where
  ι := K.ι
  U i := fst' I q ⁻¹ᵁ K.U i
  isAffineOpen i := (K.isAffineOpen i).preimage _
  iSup_eq_top := Scheme.Hom.iSup_preimage_eq_top _ K.iSup_eq_top

def indexEquiv {i : ℕ} : K.Idx i ≃ (K' I q K).Idx i where
  toFun s := ⟨s.1, s.2⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

lemma indexEquiv_face {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) :
    (K' I q K).face (indexEquiv I q K s) j = indexEquiv I q K (K.face s j) := rfl

lemma K'_inter_le_inter_face {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) :
    (K' I q K).inter (indexEquiv I q K s) ≤
      (K' I q K).inter (indexEquiv I q K (K.face s j)) := by
  rw [← indexEquiv_face]
  exact (K' I q K).inter_le_inter_face (indexEquiv I q K s) j

lemma K'_inter {i : ℕ} (s : K.Idx i) :
    (K' I q K).inter (indexEquiv I q K s) = fst' I q ⁻¹ᵁ K.inter s :=
  (preimage_iInf (fst' I q) fun j => K.U (s.1 j)).symm

lemma hW' {i : ℕ} (s : K.Idx i) :
    (K' I q K).inter (indexEquiv I q K s) = fst' I q ⁻¹ᵁ K.inter s ⊓ π' I q ⁻¹ᵁ ⊤ := by
  rw [K'_inter, Scheme.Hom.preimage_top, inf_top_eq]

lemma hW {i : ℕ} (s : K.Idx i) :
    g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s) = p₁ I q ⁻¹ᵁ K.inter s ⊓ snd₁ I q ⁻¹ᵁ ⊤ := by
  rw [K'_inter, Scheme.Hom.preimage_top, inf_top_eq, Scheme.Hom.comp_preimage]

lemma e_s {i : ℕ} (s : K.Idx i) :
    g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s) ≤ p₁ I q ⁻¹ᵁ K.inter s :=
  (hW I q K s).le.trans inf_le_left

lemma e'_s {i : ℕ} (s : K.Idx i) : (K' I q K).inter (indexEquiv I q K s) ≤ fst' I q ⁻¹ᵁ K.inter s :=
  (hW' I q K s).le.trans inf_le_left

lemma d_reindex_apply (i : ℕ) (z : (F' I q).cochain (K' I q K) i)
    (s : K.Idx (i + 1)) :
    (F' I q).d (K' I q K) i z (indexEquiv I q K s) =
      ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        (F' I q).res (K'_inter_le_inter_face I q K s j)
          (z (indexEquiv I q K (K.face s j))) :=
  (F' I q).d_apply (K' I q K) i z (indexEquiv I q K s)

end Setup

section Cochains

variable {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A))
  [IsSeparated q] (K : P.OrderedAffineCover)

include q in
lemma haff {i : ℕ} (s : K.Idx i) : IsAffineOpen (K.inter s) := K.isAffineOpen_inter q s

def ΦC {i : ℕ} (s : K.Idx i) :
    Γ(P₁ I q, g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s)) ≃+* Γ(P, K.inter s)[X] :=
  (RingEquiv.ofBijective (θ I q (K.inter s)
      (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s)) (e_s I q K s))
    (θ_bijective I q (haff q K s) (hW I q K s))).symm

lemma ΦC_θ {i : ℕ} (s : K.Idx i) (p : Γ(P, K.inter s)[X]) :
    ΦC I q K s (θ I q (K.inter s)
      (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s)) (e_s I q K s) p) = p :=
  (RingEquiv.ofBijective _ (θ_bijective I q (haff q K s) (hW I q K s))).symm_apply_apply p

lemma θ_ΦC {i : ℕ} (s : K.Idx i) (v : Γ(P₁ I q, g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s))) :
    θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s))
      (e_s I q K s) (ΦC I q K s v) = v :=
  (RingEquiv.ofBijective _ (θ_bijective I q (haff q K s) (hW I q K s))).apply_symm_apply v

lemma ΦC_res {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2))
    (v : Γ(P₁ I q, g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K (K.face s j)))) :
    ΦC I q K s ((P₁ I q).presheaf.map
        (homOfLE ((g I q).preimage_mono (K'_inter_le_inter_face I q K s j))).op v) =
      Polynomial.map (P.presheaf.map (homOfLE (K.inter_le_inter_face s j)).op).hom
        (ΦC I q K (K.face s j) v) := by
  have h := θ_res I q (e_s I q K (K.face s j)) (e_s I q K s) (K.inter_le_inter_face s j)
    ((g I q).preimage_mono (K'_inter_le_inter_face I q K s j)) (ΦC I q K (K.face s j) v)
  rw [θ_ΦC] at h
  exact (congrArg (ΦC I q K s) h).trans (ΦC_θ I q K s _)

lemma ΦC_algR₁ {i : ℕ} (s : K.Idx i) (r : Rr I) :
    ΦC I q K s (algR₁ I q _ r) = Polynomial.map (alg q (K.inter s)) (Rr.val I r) := by
  rw [algR₁_eq_θ I q (K.inter s) _ (e_s I q K s), ΦC_θ]

def coeffC (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) : (OModulePresheaf.unit q).cochain K i :=
  fun s => (ΦC I q K s (F'val I q (z (indexEquiv I q K s)))).coeff j

lemma coeffC_apply (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) (s : K.Idx i) :
    coeffC I q K i j z s = (ΦC I q K s (F'val I q (z (indexEquiv I q K s)))).coeff j := rfl

lemma coeffC_add (i j : ℕ) (z z' : (F' I q).cochain (K' I q K) i) :
    coeffC I q K i j (z + z') = coeffC I q K i j z + coeffC I q K i j z' := by
  funext s
  change (ΦC I q K s (F'val I q
      (z (indexEquiv I q K s) + z' (indexEquiv I q K s)))).coeff j =
    (ΦC I q K s (F'val I q (z (indexEquiv I q K s)))).coeff j +
      (ΦC I q K s (F'val I q (z' (indexEquiv I q K s)))).coeff j
  rw [F'_add_val, map_add, coeff_add]

lemma coeffC_zero (i j : ℕ) : coeffC I q K i j 0 = 0 := by
  funext s
  change (ΦC I q K s (F'val I q (0 : (F' I q).obj _))).coeff j = 0
  rw [F'_zero_val, map_zero, coeff_zero]

lemma coeffC_sub (i j : ℕ) (z z' : (F' I q).cochain (K' I q K) i) :
    coeffC I q K i j (z - z') = coeffC I q K i j z - coeffC I q K i j z' := by
  rw [eq_sub_iff_add_eq, ← coeffC_add, sub_add_cancel]

def F'valHom (W' : (P' I q).Opens) : (F' I q).obj W' →+ Γ(P₁ I q, g I q ⁻¹ᵁ W') :=
  { toFun := F'val I q, map_zero' := rfl, map_add' := fun _ _ => rfl }

omit [IsSeparated q] in
lemma F'valHom_apply (W' : (P' I q).Opens) (y : (F' I q).obj W') :
    F'valHom I q W' y = F'val I q y := rfl

lemma coeffC_d (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) :
    coeffC I q K (i + 1) j ((F' I q).d (K' I q K) i z) =
      (OModulePresheaf.unit q).d K i (coeffC I q K i j z) := by
  funext s
  rw [coeffC_apply, d_reindex_apply, OModulePresheaf.d_apply]
  change _ = ∑ j' : Fin (i + 2), ((-1 : ℤ) ^ (j' : ℕ)) •
    (P.presheaf.map (homOfLE (K.inter_le_inter_face s j')).op).hom
      (coeffC I q K i j z (K.face s j'))
  rw [← F'valHom_apply, map_sum, map_sum, ← lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, lcoeff_apply, F'valHom_apply, F'_res_val, ΦC_res, coeff_map]
  rfl

lemma coeffC_smul (i j : ℕ) (r : Rr I) (z : (F' I q).cochain (K' I q K) i) :
    coeffC I q K i j (r • z) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j,
        ((Rr.val I r).coeff x.1) • coeffC I q K i x.2 z := by
  funext s
  rw [Finset.sum_apply, coeffC_apply, Pi.smul_apply, F'_rsmul_val, map_mul, ΦC_algR₁, coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map]
  rfl

lemma coeffC_mem (i j : ℕ) (z : (F' I q).cochain (K' I q K) i) (s : K.Idx i) :
    (show Γ(P, K.inter s) from coeffC I q K i j z s) ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom
        (I ^ j) := by
  obtain ⟨x, hx⟩ := F'_exists I q (z (indexEquiv I q K s))
  rw [coeffC_apply, ← hx]
  set J : Ideal Γ(P, K.inter s) := I.map (alg q (K.inter s)) with hJ
  let S : Subring Γ(P' I q, (K' I q K).inter (indexEquiv I q K s)) :=
    (reesAlgebra J).toSubring.comap
      ((ΦC I q K s).toRingHom.comp
        ((g I q).appLE ((K' I q K).inter (indexEquiv I q K s)) _ le_rfl).hom)
  have hS : Subring.closure (Set.range ((fst' I q).appLE (K.inter s)
      ((K' I q K).inter (indexEquiv I q K s))
      (e'_s I q K s)).hom ∪ Set.range ((π' I q).appLE ⊤ ((K' I q K).inter (indexEquiv I q K s))
        (le_preimage_top (π' I q) ((K' I q K).inter (indexEquiv I q K s)))).hom) ≤ S := by
    rw [Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨r₀, rfl⟩)
    · change ΦC I q K s (((g I q).appLE ((K' I q K).inter (indexEquiv I q K s)) _ le_rfl).hom
        (((fst' I q).appLE (K.inter s) ((K' I q K).inter (indexEquiv I q K s))
          (e'_s I q K s)).hom c)) ∈ reesAlgebra J
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, ← θ_C I q _ _ (e_s I q K s), ΦC_θ]
      exact Subalgebra.algebraMap_mem (reesAlgebra J) c
    · change ΦC I q K s (((g I q).appLE ((K' I q K).inter (indexEquiv I q K s)) _ le_rfl).hom
        (((π' I q).appLE ⊤ ((K' I q K).inter (indexEquiv I q K s))
          (le_preimage_top (π' I q) ((K' I q K).inter (indexEquiv I q K s)))).hom r₀)) ∈
        reesAlgebra J
      have hr₀ : r₀ = (Scheme.ΓSpecIso (CommRingCat.of (Rr I))).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (Rr I))).hom.hom r₀) := by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
      rw [hr₀]
      change ΦC I q K s (((g I q).appLE
        ((K' I q K).inter (indexEquiv I q K s)) _ le_rfl).hom (algR I q _ _)) ∈ _
      rw [g_appLE_algR, ΦC_algR₁]
      intro n
      rw [coeff_map, hJ, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (Rr.coeff_mem I _ n)
  rw [closure_eq_top I q (haff q K s) (hW' I q K s)] at hS
  have hxS : x ∈ S := hS (Subring.mem_top x)
  have : ΦC I q K s (((g I q).appLE
      ((K' I q K).inter (indexEquiv I q K s)) _ le_rfl).hom x) ∈ reesAlgebra J := hxS
  have := (mem_reesAlgebra_iff _ _).mp this j
  rwa [hJ, ← Ideal.map_pow] at this

def Sθ {i : ℕ} (s : K.Idx i) : Subring Γ(P, K.inter s)[X] :=
  (((g I q).appLE ((K' I q K).inter (indexEquiv I q K s)) _ le_rfl).hom.range).comap
    (θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s)) (e_s I q K s))

omit [IsSeparated q] in
lemma mem_range_of_mem_Sθ {i : ℕ} (s : K.Idx i) {p : Γ(P, K.inter s)[X]} (hp : p ∈ Sθ I q K s) :
    (show (OModulePresheaf.pushforwardUnit (π' I q) (g I q)).obj
      ((K' I q K).inter (indexEquiv I q K s)) from
      θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s)) (e_s I q K s) p) ∈
      LinearMap.range ((φg I q).app ((K' I q K).inter (indexEquiv I q K s))) :=
  (mem_F'_iff I q _ _).mpr (RingHom.mem_range.mp (Subring.mem_comap.mp hp))

omit [IsSeparated q] in
lemma C_mem_Sθ {i : ℕ} (s : K.Idx i) (c : Γ(P, K.inter s)) : C c ∈ Sθ I q K s := by
  refine Subring.mem_comap.mpr (RingHom.mem_range.mpr
    ⟨((fst' I q).appLE (K.inter s)
      ((K' I q K).inter (indexEquiv I q K s)) (e'_s I q K s)).hom c, ?_⟩)
  rw [θ_C, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

omit [IsSeparated q] in
lemma map_mem_Sθ {i : ℕ} (s : K.Idx i) (r : Rr I) :
    Polynomial.map (alg q (K.inter s)) (Rr.val I r) ∈ Sθ I q K s := by
  refine Subring.mem_comap.mpr (RingHom.mem_range.mpr ⟨algR I q _ r, ?_⟩)
  rw [g_appLE_algR, algR₁_eq_θ I q (K.inter s) _ (e_s I q K s)]

omit [IsSeparated q] in
lemma monomial_mem_Sθ {i : ℕ} (s : K.Idx i) {k : ℕ} {x : Γ(P, K.inter s)}
    (hx : x ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ k)) :
    monomial k x ∈ Sθ I q K s := by
  change x ∈ Ideal.map (alg q (K.inter s)) (I ^ k) at hx
  unfold Ideal.map at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, ha, rfl⟩ := h
    have : monomial k (alg q (K.inter s) a) = Polynomial.map (alg q (K.inter s))
        (Rr.val I (Rr.mk I (monomial k a) (reesAlgebra.monomial_mem.mpr ha))) :=
      (Polynomial.map_monomial _).symm
    rw [this]
    exact map_mem_Sθ I q K s _
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, ← C_mul_monomial]
    exact Subring.mul_mem _ (C_mem_Sθ I q K s c) hx

def zC (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i)
    (hb : ∀ s : K.Idx i, b s ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ k)) :
    (F' I q).cochain (K' I q K) i :=
  fun t =>
    let s : K.Idx i := (indexEquiv I q K).symm t
    ⟨_, mem_range_of_mem_Sθ I q K s (monomial_mem_Sθ I q K s (hb s))⟩

omit [IsSeparated q] in
lemma F'val_zC (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i)
    (hb : ∀ s : K.Idx i, b s ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ k)) (s : K.Idx i) :
    F'val I q (zC I q K i k b hb (indexEquiv I q K s)) =
      θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s))
        (e_s I q K s) (monomial k (b s)) := rfl

lemma coeffC_zC (i k j : ℕ) (b : (OModulePresheaf.unit q).cochain K i)
    (hb : ∀ s : K.Idx i, b s ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ k)) :
    coeffC I q K i j (zC I q K i k b hb) = if j = k then b else 0 := by
  funext s
  rw [coeffC_apply, F'val_zC, ΦC_θ]
  let bs : Γ(P, K.inter s) := b s
  by_cases hj : j = k
  · have hcoef : (monomial k bs).coeff j = bs := by
      rw [hj]
      exact coeff_monomial_same k bs
    have hite : (if j = k then b else 0) = b := ite_eq_left hj
    exact hcoef.trans (congr_fun hite s).symm
  · have hcoef : (monomial k bs).coeff j = 0 := coeff_monomial_of_ne bs hj
    have hite : (if j = k then b else 0) = 0 := ite_eq_right hj
    exact hcoef.trans (congr_fun hite s).symm

omit [IsSeparated q] in
lemma F'val_d_zC (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i)
    (hb : ∀ s : K.Idx i, b s ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ k)) (s : K.Idx (i + 1)) :
    F'val I q ((F' I q).d (K' I q K) i (zC I q K i k b hb) (indexEquiv I q K s)) =
      θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s)) (e_s I q K s)
        (monomial k ((OModulePresheaf.unit q).d K i b s)) := by
  rw [d_reindex_apply, OModulePresheaf.d_apply]
  change _ = θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s)) (e_s I q K s)
    (monomial k (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (P.presheaf.map (homOfLE (K.inter_le_inter_face s j)).op).hom (b (K.face s j))))
  rw [← F'valHom_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, F'valHom_apply, F'_res_val, F'val_zC,
    θ_res I q (e_s I q K (K.face s j)) (e_s I q K s) (K.inter_le_inter_face s j)]
  let bs : Γ(P, K.inter (K.face s j)) := b (K.face s j)
  let ρ : Γ(P, K.inter (K.face s j)) →+* Γ(P, K.inter s) :=
    (P.presheaf.map (homOfLE (K.inter_le_inter_face s j)).op).hom
  have hmap : Polynomial.map ρ (monomial k bs) = monomial k (ρ bs) :=
    Polynomial.map_monomial ρ (n := k) (a := bs)
  exact congrArg (fun p : Γ(P, K.inter s)[X] => ((-1 : ℤ) ^ (j : ℕ)) •
    θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s)) (e_s I q K s) p) hmap

omit [IsSeparated q] in
lemma d_zC_eq_zero (i k : ℕ) (b : (OModulePresheaf.unit q).cochain K i)
    (hb : ∀ s : K.Idx i, b s ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ k))
    (hdb : (OModulePresheaf.unit q).d K i b = 0) :
    (F' I q).d (K' I q K) i (zC I q K i k b hb) = 0 := by
  funext t
  obtain ⟨s, rfl⟩ := (indexEquiv I q K).surjective t
  apply F'_ext I q
  rw [F'val_d_zC]
  let dbs : Γ(P, K.inter s) := (OModulePresheaf.unit q).d K i b s
  have hdbs : dbs = 0 := congr_fun hdb s
  change θ I q (K.inter s) (g I q ⁻¹ᵁ (K' I q K).inter (indexEquiv I q K s))
      (e_s I q K s) (monomial k dbs) =
    F'val I q (0 : (F' I q).obj ((K' I q K).inter (indexEquiv I q K s)))
  rw [hdbs, map_zero, map_zero, F'_zero_val]

end Cochains

section Main

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {P : Scheme.{u}}
  (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q] (K : P.OrderedAffineCover)

def IC (m : ℕ) : Submodule A ((OModulePresheaf.unit q).cochain K 0) where
  carrier := {w | ∀ s, (show Γ(P, K.inter s) from w s) ∈
    Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ m)}; add_mem' hw hw' s := Ideal.add_mem _ (hw s) (hw' s)
  zero_mem' _ := Ideal.zero_mem _
  smul_mem' a _ hw s := Ideal.mul_mem_left _ (alg q (K.inter s) a) (hw s)

omit [IsNoetherianRing A] [IsProper q] in
lemma mem_IC {m : ℕ} (w : (OModulePresheaf.unit q).cochain K 0) :
    w ∈ IC I q K m ↔ ∀ s, (show Γ(P, K.inter s) from w s) ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ m) := Iff.rfl

omit [IsNoetherianRing A] [IsProper q] in
lemma IC_anti {m m' : ℕ} (h : m ≤ m') : IC I q K m' ≤ IC I q K m := fun _ hw s =>
  Ideal.map_mono (Ideal.pow_le_pow_right h) (hw s)

omit [IsNoetherianRing A] [IsProper q] in
lemma smul_mem_IC {a : A} {l m : ℕ} (ha : a ∈ I ^ l) {w : (OModulePresheaf.unit q).cochain K 0}
    (hw : w ∈ IC I q K m) : a • w ∈ IC I q K (l + m) := by
  intro s
  change alg q (K.inter s) a * (show Γ(P, K.inter s) from w s) ∈
    Ideal.map (alg q (K.inter s)) (I ^ (l + m))
  rw [pow_add, Ideal.map_mul]
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (hw s)

abbrev Dg (m : ℕ) : Submodule A ((OModulePresheaf.unit q).cochain K 1) :=
  (IC I q K m).map ((OModulePresheaf.unit q).d K 0)

def Z1 : Submodule (Rr I) ((F' I q).cochain (K' I q K) (0 + 1)) :=
  LinearMap.ker ((F' I q).d (K' I q K) (0 + 1))

def B1 : Submodule (Rr I) (Z1 I q K) :=
  (LinearMap.range ((F' I q).d (K' I q K) 0)).comap (Z1 I q K).subtype

omit [IsNoetherianRing A] [IsProper q] in
lemma mem_Z1 (z : (F' I q).cochain (K' I q K) (0 + 1)) :
    z ∈ Z1 I q K ↔ (F' I q).d (K' I q K) (0 + 1) z = 0 := LinearMap.mem_ker

omit [IsNoetherianRing A] [IsProper q] in
lemma mem_B1 (z : Z1 I q K) :
    z ∈ B1 I q K ↔ ∃ w', (F' I q).d (K' I q K) 0 w' = z.1 := by
  unfold B1; rw [Submodule.mem_comap]; exact LinearMap.mem_range

def M : Type u := Z1 I q K ⧸ B1 I q K

scoped instance : AddCommGroup (M I q K) := Submodule.Quotient.addCommGroup _
scoped instance : Module (Rr I) (M I q K) := Submodule.Quotient.module _

scoped instance : Module.Finite (Rr I) (M I q K) :=
  (AlgebraicGeometry.OModulePresheaf.cechFinite_of_isProper (F' I q) (isCoherent_F' I q)
    (isQuasicoherent_F' I q) (K' I q K)).2 0

scoped instance : IsNoetherian (Rr I) (M I q K) :=
  isNoetherian_of_isNoetherianRing_of_finite (Rr I) (M I q K)

def mkM (z : Z1 I q K) : M I q K := Submodule.Quotient.mk (p := B1 I q K) z

omit [IsNoetherianRing A] [IsProper q] in
lemma mkM_add (z z' : Z1 I q K) : mkM I q K (z + z') = mkM I q K z + mkM I q K z' := rfl
omit [IsNoetherianRing A] [IsProper q] in
lemma mkM_smul (r : Rr I) (z : Z1 I q K) : mkM I q K (r • z) = r • mkM I q K z := rfl
omit [IsNoetherianRing A] [IsProper q] in
lemma mkM_zero : mkM I q K 0 = 0 := rfl
omit [IsNoetherianRing A] [IsProper q] in
lemma mkM_eq_mkM {z z' : Z1 I q K} : mkM I q K z = mkM I q K z' ↔ z - z' ∈ B1 I q K :=
  Submodule.Quotient.eq _

def zZ (k : ℕ) (b : (OModulePresheaf.unit q).cochain K 1)
    (hb₁ : b ∈ LinearMap.range ((OModulePresheaf.unit q).d K 0))
    (hb₂ : ∀ s : K.Idx 1, b s ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ k)) : Z1 I q K :=
  ⟨zC I q K 1 k b hb₂, (mem_Z1 I q K _).mpr (d_zC_eq_zero I q K 1 k b hb₂ (by
    obtain ⟨w, rfl⟩ := hb₁
    exact LinearMap.congr_fun (AlgebraicGeometry.OModulePresheaf.d_comp_d
      (OModulePresheaf.unit q) K 0) w))⟩

def cls (k : ℕ) (b : (OModulePresheaf.unit q).cochain K 1)
    (hb₁ : b ∈ LinearMap.range ((OModulePresheaf.unit q).d K 0))
    (hb₂ : ∀ s : K.Idx 1, b s ∈ Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ k)) : M I q K :=
  mkM I q K (zZ I q K k b hb₁ hb₂)

def gens (m : ℕ) : Set (M I q K) :=
  {x | ∃ k, k ≤ m ∧ ∃ b hb₁ hb₂, x = cls I q K k b hb₁ hb₂}

def N (m : ℕ) : Submodule (Rr I) (M I q K) := Submodule.span (Rr I) (gens I q K m)

omit [IsNoetherianRing A] [IsProper q] in
lemma N_mono : Monotone (N I q K) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨k, hk, b, hb₁, hb₂, hx⟩ => ⟨k, hk.trans h, b, hb₁, hb₂, hx⟩

def Good (c₀ : ℕ) (x : M I q K) : Prop :=
  ∃ z : Z1 I q K, mkM I q K z = x ∧ ∀ j, coeffC I q K 1 j z.1 ∈ Dg I q K (j - c₀)

omit [IsNoetherianRing A] in
lemma good_of_mem (c₀ : ℕ) {x : M I q K} (hx : x ∈ N I q K c₀) : Good I q K c₀ x := by
  unfold N at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨k, hk, b, hb₁, hb₂, rfl⟩ := h
    refine ⟨zZ I q K k b hb₁ hb₂, rfl, fun j => ?_⟩
    change coeffC I q K 1 j (zC I q K 1 k b hb₂) ∈ _
    rw [coeffC_zC]
    split_ifs with hj
    · subst hj
      obtain ⟨w, rfl⟩ := hb₁
      refine Submodule.mem_map.mpr ⟨w, fun s => ?_, rfl⟩
      rw [Nat.sub_eq_zero_of_le hk, pow_zero, Ideal.one_eq_top, Ideal.map_top]
      trivial
    · exact Submodule.zero_mem _
  | zero =>
    exact ⟨0, mkM_zero I q K, fun j => by
      rw [Submodule.coe_zero, coeffC_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, rfl, hz⟩ := hx
    obtain ⟨z', rfl, hz'⟩ := hy
    refine ⟨z + z', mkM_add I q K z z', fun j => ?_⟩
    rw [Submodule.coe_add, coeffC_add]
    exact Submodule.add_mem _ (hz j) (hz' j)
  | smul r x _ hx =>
    obtain ⟨z, rfl, hz⟩ := hx
    refine ⟨r • z, mkM_smul I q K r z, fun j => ?_⟩
    rw [Submodule.coe_smul, coeffC_smul]
    refine Submodule.sum_mem _ fun x hx => ?_
    obtain ⟨w, hw, hdw⟩ := Submodule.mem_map.mp (hz x.2)
    rw [← hdw, ← LinearMap.map_smul]
    refine Submodule.mem_map.mpr ⟨_, IC_anti I q K ?_ (smul_mem_IC I q K (Rr.coeff_mem I r x.1) hw),
      rfl⟩
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    omega

theorem main (n : ℕ) :
    ∃ c : ℕ, ∀ w : (OModulePresheaf.unit q).cochain K 0,
      (∀ s : K.Idx 1, (OModulePresheaf.unit q).d K 0 w s ∈
        Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom
          (I ^ (n + c))) →
      ∃ w' : (OModulePresheaf.unit q).cochain K 0,
        (∀ s : K.Idx 0, w' s ∈
          Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
            q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom
            (I ^ n)) ∧
        (OModulePresheaf.unit q).d K 0 w' = (OModulePresheaf.unit q).d K 0 w := by
  obtain ⟨c₀, hc₀⟩ := (monotone_stabilizes_iff_noetherian (R := Rr I) (M := M I q K)).mpr
    inferInstance ⟨N I q K, N_mono I q K⟩
  refine ⟨c₀, fun w hw => ?_⟩
  set b := (OModulePresheaf.unit q).d K 0 w with hb
  have hb₁ : b ∈ LinearMap.range ((OModulePresheaf.unit q).d K 0) := ⟨w, rfl⟩
  have hmem : cls I q K (n + c₀) b hb₁ hw ∈ N I q K (n + c₀) :=
    Submodule.subset_span ⟨n + c₀, le_rfl, b, hb₁, hw, rfl⟩
  have hstab : N I q K c₀ = N I q K (n + c₀) := hc₀ (n + c₀) (Nat.le_add_left c₀ n)
  rw [← hstab] at hmem
  obtain ⟨z, hz, hgood⟩ := good_of_mem I q K c₀ hmem
  have hdiff : zZ I q K (n + c₀) b hb₁ hw - z ∈ B1 I q K := (mkM_eq_mkM I q K).mp hz.symm
  obtain ⟨w', hw'⟩ := (mem_B1 I q K _).mp hdiff
  change (F' I q).d (K' I q K) 0 w' = zC I q K 1 (n + c₀) b hw - z.1 at hw'
  have key := congrArg (coeffC I q K 1 (n + c₀)) hw'
  rw [coeffC_d, coeffC_sub, coeffC_zC, ite_eq_left rfl] at key
  obtain ⟨w₁, hw₁, hdw₁⟩ := Submodule.mem_map.mp (hgood (n + c₀))
  rw [Nat.add_sub_cancel] at hw₁
  refine ⟨w₁ + coeffC I q K 0 (n + c₀) w', fun s => ?_, ?_⟩
  · have h2 := Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_add_right n c₀))
      (coeffC_mem I q K 0 (n + c₀) w' s)
    change (show Γ(P, K.inter s) from w₁ s) +
        (show Γ(P, K.inter s) from coeffC I q K 0 (n + c₀) w' s) ∈
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom (I ^ n)
    exact Ideal.add_mem _ (hw₁ s) h2
  · rw [map_add, hdw₁, key, add_sub_cancel]

end Main

end SolKS

end
end ReesCechApproximation
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
end ProofImplementation
noncomputable section
open AlgebraicGeometry.Scheme.Hom (le_preimage_top)

open AlgebraicCurves
open AlgebraicCurves.Cohomology
open AlgebraicCurves.Cohomology.Sheaves
open AlgebraicCurves.Cohomology.Sheaves.Proofs
open AlgebraicCurves.Cohomology.Sheaves.Proofs.ReesCechApproximation
open CategoryTheory
open CategoryTheory.Limits
open Opposite
open TopologicalSpace
open AlgebraicGeometry
open Polynomial

universe u

open SolKS in
theorem AlgebraicGeometry.OModulePresheaf.exists_d_eq_d_of_forall_d_mem_pow_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    (K : P.OrderedAffineCover) (n : ℕ) :
    ∃ c : ℕ, ∀ w : (OModulePresheaf.unit q).cochain K 0,
      (∀ s : K.Idx 1, (OModulePresheaf.unit q).d K 0 w s ∈
        Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom
          (I ^ (n + c))) →
      ∃ w' : (OModulePresheaf.unit q).cochain K 0,
        (∀ s : K.Idx 0, w' s ∈
          Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
            q.appLE ⊤ (K.inter s) (le_preimage_top q (K.inter s))).hom
            (I ^ n)) ∧
        (OModulePresheaf.unit q).d K 0 w' = (OModulePresheaf.unit q).d K 0 w :=
  SolKS.main I q K n
end

end Src_DotTwoNeronPort275

section Src_DotTwoTamePort085

noncomputable section

open Polynomial

namespace DiscreteValuationField

open ValuationTheory.DiscreteValuationField

def PrimitiveIrreducibleReductionProperty
    {K : Type*} [Field K] (V : ValuationSubring K) : Prop :=
  ∀ Q : Polynomial V,
    Q.IsPrimitive → Irreducible (Q.map V.subtype) →
      let qbar := Q.map (IsLocalRing.residue V)
      (qbar.natDegree = 0 ∨ qbar.natDegree = Q.natDegree) ∧
        ∀ a b : Polynomial (IsLocalRing.ResidueField V),
          qbar = a * b → IsCoprime a b →
            a.natDegree = 0 ∨ b.natDegree = 0

theorem primitiveIrreducibleReduction_dvd_left_or_right_of_coprime
    {K : Type*} [Field K] (V : ValuationSubring K)
    (hproperty : PrimitiveIrreducibleReductionProperty V)
    (Q : Polynomial V) (hQprim : Q.IsPrimitive)
    (hQirr : Irreducible (Q.map V.subtype))
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hcoprime : IsCoprime gbar hbar)
    (hQdvd : Q.map (IsLocalRing.residue V) ∣ gbar * hbar) :
    Q.map (IsLocalRing.residue V) ∣ gbar ∨
      Q.map (IsLocalRing.residue V) ∣ hbar := by
  let qbar := Q.map (IsLocalRing.residue V)
  obtain ⟨q₁, q₂, hq₁g, hq₂h, hQfactor⟩ :=
    exists_dvd_and_dvd_of_dvd_mul hQdvd
  have hqcoprime : IsCoprime q₁ q₂ := by
    rcases hcoprime with ⟨A, B, hbez⟩
    obtain ⟨g', hg'⟩ := hq₁g
    obtain ⟨h', hh'⟩ := hq₂h
    refine ⟨A * g', B * h', ?_⟩
    calc
      (A * g') * q₁ + (B * h') * q₂ =
          A * (q₁ * g') + B * (q₂ * h') := by ring
      _ = A * gbar + B * hbar := by rw [← hg', ← hh']
      _ = 1 := hbez
  have hdegrees := (hproperty Q hQprim hQirr).2 q₁ q₂ hQfactor hqcoprime
  have hQbar0 : qbar ≠ 0 :=
    polynomial_residue_ne_zero_of_isPrimitive V hQprim
  have hqprod0 : q₁ * q₂ ≠ 0 := by
    rw [← hQfactor]
    exact hQbar0
  have hq₁0 : q₁ ≠ 0 := left_ne_zero_of_mul hqprod0
  have hq₂0 : q₂ ≠ 0 := right_ne_zero_of_mul hqprod0
  rcases hdegrees with hq₁deg | hq₂deg
  · right
    have hq₁unit : IsUnit q₁ := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,
        Polynomial.degree_eq_natDegree hq₁0, hq₁deg]
      rfl
    have hassoc : Associated (q₁ * q₂) q₂ :=
      associated_unit_mul_left q₂ q₁ hq₁unit
    change qbar ∣ hbar
    have hqfactor : qbar = q₁ * q₂ := hQfactor
    rw [hqfactor]
    exact hassoc.dvd_iff_dvd_left.mpr hq₂h
  · left
    have hq₂unit : IsUnit q₂ := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,
        Polynomial.degree_eq_natDegree hq₂0, hq₂deg]
      rfl
    have hassoc : Associated (q₁ * q₂) q₁ :=
      associated_mul_unit_left q₁ q₂ hq₂unit
    change qbar ∣ gbar
    have hqfactor : qbar = q₁ * q₂ := hQfactor
    rw [hqfactor]
    exact hassoc.dvd_iff_dvd_left.mpr hq₁g

theorem partition_primitive_irreducible_factors_along_coprime_reduction
    {K : Type*} [Field K] (V : ValuationSubring K)
    (hproperty : PrimitiveIrreducibleReductionProperty V)
    (factors : Multiset (Polynomial V))
    (hfactors : ∀ Q ∈ factors,
      Q.IsPrimitive ∧ Irreducible (Q.map V.subtype))
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hproduct :
      (factors.map (fun Q => Q.map (IsLocalRing.residue V))).prod =
        gbar * hbar)
    (hcoprime : IsCoprime gbar hbar) :
    ∃ G H : Polynomial V,
      factors.prod = G * H ∧
        G.map (IsLocalRing.residue V) = gbar ∧
          H.map (IsLocalRing.residue V) = hbar ∧
            G.natDegree = gbar.natDegree := by
  classical
  induction factors using Multiset.induction_on generalizing gbar hbar with
  | empty =>
      have hgh : gbar * hbar = 1 := by simpa using hproduct.symm
      have hgunit : IsUnit gbar :=
        isUnit_iff_exists_inv'.2 ⟨hbar, by simpa [mul_comm] using hgh⟩
      obtain ⟨c, hcunit, hcg⟩ := Polynomial.isUnit_iff.mp hgunit
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective c
      have hares : IsLocalRing.residue V a = c := ha
      have haunit : IsUnit a :=
        (IsLocalRing.residue_ne_zero_iff_isUnit a).1
          (by simpa [hares] using hcunit.ne_zero)
      obtain ⟨ua, hua⟩ := haunit
      let G : Polynomial V := Polynomial.C a
      let H : Polynomial V := Polynomial.C (ua⁻¹ : Vˣ)
      have hGH : G * H = 1 := by
        change Polynomial.C a * Polynomial.C ((ua⁻¹ : Vˣ) : V) =
          Polynomial.C 1
        rw [← Polynomial.C_mul]
        congr 1
        rw [← hua]
        exact Units.mul_inv ua
      have hGmap : G.map (IsLocalRing.residue V) = gbar := by
        simpa [G, hares] using hcg
      have hHmap : H.map (IsLocalRing.residue V) = hbar := by
        apply mul_left_cancel₀ hgunit.ne_zero
        calc
          gbar * H.map (IsLocalRing.residue V) =
              G.map (IsLocalRing.residue V) *
                H.map (IsLocalRing.residue V) := by rw [hGmap]
          _ = (G * H).map (IsLocalRing.residue V) := by
            rw [Polynomial.map_mul]
          _ = 1 := by simp [hGH]
          _ = gbar * hbar := hgh.symm
      have hGunit : IsUnit G := by
        dsimp [G]
        rw [← hua]
        exact Polynomial.isUnit_C.mpr ua.isUnit
      refine ⟨G, H, ?_, hGmap, hHmap, ?_⟩
      · simpa using hGH.symm
      · rw [Polynomial.natDegree_eq_zero_of_isUnit hGunit,
          Polynomial.natDegree_eq_zero_of_isUnit hgunit]
  | cons Q factors ih =>
      have hQdata : Q.IsPrimitive ∧ Irreducible (Q.map V.subtype) :=
        hfactors Q (Multiset.mem_cons_self Q factors)
      have htail : ∀ R ∈ factors,
          R.IsPrimitive ∧ Irreducible (R.map V.subtype) := by
        intro R hR
        exact hfactors R (by simp [hR])
      let qbar : Polynomial (IsLocalRing.ResidueField V) :=
        Q.map (IsLocalRing.residue V)
      have hQbar0 : qbar ≠ 0 :=
        polynomial_residue_ne_zero_of_isPrimitive V hQdata.1
      have hdegreeData := (hproperty Q hQdata.1 hQdata.2).1
      have hproduct' :
          qbar * (factors.map
            (fun R => R.map (IsLocalRing.residue V))).prod =
              gbar * hbar := by
        simpa [qbar] using hproduct
      have hQdvd : qbar ∣ gbar * hbar := by
        rw [← hproduct']
        exact dvd_mul_right _ _
      have hside :
          (qbar.natDegree = Q.natDegree ∧ qbar ∣ gbar) ∨
            qbar ∣ hbar := by
        rcases hdegreeData with hqconst | hqfull
        · right
          have hqunit : IsUnit qbar := by
            rw [Polynomial.isUnit_iff_degree_eq_zero,
              Polynomial.degree_eq_natDegree hQbar0, hqconst]
            rfl
          exact hqunit.dvd
        · rcases
            primitiveIrreducibleReduction_dvd_left_or_right_of_coprime
              V hproperty Q hQdata.1 hQdata.2 gbar hbar hcoprime hQdvd with
            hQg | hQh
          · exact Or.inl ⟨hqfull, hQg⟩
          · exact Or.inr hQh
      rcases hside with ⟨hQdegree, hQg⟩ | hQh
      · obtain ⟨g', hg'⟩ := hQg
        have hg'coprime : IsCoprime g' hbar := by
          rcases hcoprime with ⟨A, B, hbez⟩
          refine ⟨A * qbar, B, ?_⟩
          calc
            (A * qbar) * g' + B * hbar =
                A * (qbar * g') + B * hbar := by ring
            _ = A * gbar + B * hbar := by rw [← hg']
            _ = 1 := hbez
        have hrest :
            (factors.map
              (fun R => R.map (IsLocalRing.residue V))).prod =
                g' * hbar := by
          apply mul_left_cancel₀ hQbar0
          calc
            qbar * (factors.map
                (fun R => R.map (IsLocalRing.residue V))).prod =
                gbar * hbar := hproduct'
            _ = (qbar * g') * hbar := by rw [← hg']
            _ = qbar * (g' * hbar) := by ring
        obtain ⟨G, H, hfactorGH, hGbar, hHbar, hGdegree⟩ :=
          ih htail g' hbar hrest hg'coprime
        have hQ0 : Q ≠ 0 := hQdata.1.ne_zero
        have hg'0 : g' ≠ 0 := by
          have hrest0 :
              (factors.map
                (fun R => R.map (IsLocalRing.residue V))).prod ≠ 0 :=
            Multiset.prod_ne_zero (by
              intro hzeroMem
              rcases Multiset.mem_map.mp hzeroMem with ⟨R, hR, hRzero⟩
              exact
                (polynomial_residue_ne_zero_of_isPrimitive V (htail R hR).1)
                  hRzero)
          have hmul0 : g' * hbar ≠ 0 := by
            rw [← hrest]
            exact hrest0
          exact left_ne_zero_of_mul hmul0
        have hG0 : G ≠ 0 := by
          intro hzero
          rw [hzero] at hGbar
          exact hg'0 (by simpa using hGbar.symm)
        refine ⟨Q * G, H, ?_, ?_, hHbar, ?_⟩
        · simp only [Multiset.prod_cons, hfactorGH]
          ring
        · rw [Polynomial.map_mul, hGbar]
          exact hg'.symm
        · rw [Polynomial.natDegree_mul hQ0 hG0]
          calc
            Q.natDegree + G.natDegree =
                qbar.natDegree + g'.natDegree := by
              rw [hQdegree, hGdegree]
            _ = (qbar * g').natDegree :=
              (Polynomial.natDegree_mul hQbar0 hg'0).symm
            _ = gbar.natDegree := by rw [← hg']
      · obtain ⟨h', hh'⟩ := hQh
        have hh'coprime : IsCoprime gbar h' := by
          rcases hcoprime with ⟨A, B, hbez⟩
          refine ⟨A, B * qbar, ?_⟩
          calc
            A * gbar + (B * qbar) * h' =
                A * gbar + B * (qbar * h') := by ring
            _ = A * gbar + B * hbar := by rw [← hh']
            _ = 1 := hbez
        have hrest :
            (factors.map
              (fun R => R.map (IsLocalRing.residue V))).prod =
                gbar * h' := by
          apply mul_left_cancel₀ hQbar0
          calc
            qbar * (factors.map
                (fun R => R.map (IsLocalRing.residue V))).prod =
                gbar * hbar := hproduct'
            _ = gbar * (qbar * h') := by rw [← hh']
            _ = qbar * (gbar * h') := by ring
        obtain ⟨G, H, hfactorGH, hGbar, hHbar, hGdegree⟩ :=
          ih htail gbar h' hrest hh'coprime
        refine ⟨G, Q * H, ?_, hGbar, ?_, hGdegree⟩
        · simp only [Multiset.prod_cons, hfactorGH]
          ring
        · rw [Polynomial.map_mul, hHbar]
          exact hh'.symm

theorem henselFactorization_of_primitiveIrreducibleReductionProperty
    {K : Type*} [Field K] (V : ValuationSubring K)
    (hproperty : PrimitiveIrreducibleReductionProperty V) :
    HenselFactorizationProperty V := by
  intro f gbar hbar hfbar hfactor hcoprime
  have hfprim : f.IsPrimitive :=
    polynomial_isPrimitive_of_residue_ne_zero hfbar
  obtain ⟨factors, hfactors, hassoc⟩ :=
    primitive_associated_prod_primitive_irreducible_map_factors V f hfprim
  obtain ⟨u, hu⟩ := hassoc
  let U : Polynomial V := (u : Polynomial V)
  let ubar : (Polynomial (IsLocalRing.ResidueField V))ˣ :=
    Units.map (Polynomial.mapRingHom (IsLocalRing.residue V)) u
  let hbar' : Polynomial (IsLocalRing.ResidueField V) :=
    hbar * (ubar⁻¹ :
      (Polynomial (IsLocalRing.ResidueField V))ˣ)
  have hmapU : U.map (IsLocalRing.residue V) =
      (ubar : Polynomial (IsLocalRing.ResidueField V)) := by
    rfl
  have humap :
      (factors.map
          (fun Q => Q.map (IsLocalRing.residue V))).prod *
          (ubar : Polynomial (IsLocalRing.ResidueField V)) =
        gbar * hbar := by
    have h := congrArg (Polynomial.map (IsLocalRing.residue V)) hu
    rw [Polynomial.map_mul, Polynomial.map_multiset_prod] at h
    change
      (factors.map
          (fun Q => Q.map (IsLocalRing.residue V))).prod *
          (ubar : Polynomial (IsLocalRing.ResidueField V)) =
        f.map (IsLocalRing.residue V) at h
    exact h.trans hfactor
  have hproduct :
      (factors.map
          (fun Q => Q.map (IsLocalRing.residue V))).prod =
        gbar * hbar' := by
    apply mul_right_cancel₀ ubar.ne_zero
    calc
      (factors.map
            (fun Q => Q.map (IsLocalRing.residue V))).prod *
          (ubar : Polynomial (IsLocalRing.ResidueField V)) =
          gbar * hbar := humap
      _ = (gbar * hbar') *
          (ubar : Polynomial (IsLocalRing.ResidueField V)) := by
        dsimp [hbar']
        simp only [mul_assoc, Units.inv_mul, mul_one]
  have hcoprime' : IsCoprime gbar hbar' := by
    rcases hcoprime with ⟨A, B, hbez⟩
    refine ⟨A, B * (ubar : Polynomial (IsLocalRing.ResidueField V)), ?_⟩
    dsimp [hbar']
    calc
      A * gbar + (B * (ubar : Polynomial (IsLocalRing.ResidueField V))) *
          (hbar * (ubar⁻¹ :
            (Polynomial (IsLocalRing.ResidueField V))ˣ)) =
          A * gbar + B * hbar := by
        simp [mul_assoc, mul_comm, mul_left_comm]
      _ = 1 := hbez
  obtain ⟨G, H₀, hGH₀, hGmap, hH₀map, hGdegree⟩ :=
    partition_primitive_irreducible_factors_along_coprime_reduction
      V hproperty factors hfactors gbar hbar' hproduct hcoprime'
  let H : Polynomial V := H₀ * U
  have hfactorGH : f = G * H := by
    calc
      f = factors.prod * U := hu.symm
      _ = (G * H₀) * U := by rw [hGH₀]
      _ = G * H := by simp [H, mul_assoc]
  have hHmap : H.map (IsLocalRing.residue V) = hbar := by
    change (H₀ * U).map (IsLocalRing.residue V) = hbar
    rw [Polynomial.map_mul, hH₀map, hmapU]
    dsimp [hbar']
    simp only [mul_assoc, Units.inv_mul, mul_one]
  have hgh0 : gbar * hbar ≠ 0 := by
    rw [← hfactor]
    exact hfbar
  have hg0 : gbar ≠ 0 := left_ne_zero_of_mul hgh0
  have hh0 : hbar ≠ 0 := right_ne_zero_of_mul hgh0
  have hG0 : G ≠ 0 := by
    intro hzero
    rw [hzero] at hGmap
    exact hg0 (by simpa using hGmap.symm)
  have hH0 : H ≠ 0 := by
    intro hzero
    rw [hzero] at hHmap
    exact hh0 (by simpa using hHmap.symm)
  have hdegree : f.natDegree = G.natDegree + H.natDegree := by
    rw [hfactorGH, Polynomial.natDegree_mul hG0 hH0]
  have hHdegree : H.natDegree ≤ f.natDegree - gbar.natDegree := by
    rw [hGdegree] at hdegree
    omega
  exact ⟨G, H, hGdegree, hHdegree, hfactorGH, hGmap, hHmap⟩

end DiscreteValuationField

end

end Src_DotTwoTamePort085
