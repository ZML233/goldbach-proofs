import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.Topology.Sober
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M004
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M018
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M024
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M052
import Conjectures.Erdos.MerelMaximalWeil.M053
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M068
import Conjectures.Erdos.MerelMaximalWeil.M069
import Conjectures.Erdos.MerelMaximalWeil.M071
import Conjectures.Erdos.MerelMaximalWeil.M072

section Src_DotTwoNeronPort164

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal

local instance presheafSectionsModule {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule

noncomputable section

namespace AlgebraicGeometry
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
universe u
local instance presheafSectionsModule_s2r1 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
universe u
local instance presheafSectionsModule_s2r2 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
universe u
local instance presheafSectionsModule_s2r3 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

namespace PullbackTensorSections

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local instance : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint

local instance : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint

end PullbackTensorSections
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.PullbackTensorSections
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
universe u
local instance presheafSectionsModule_s2r4 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace PullbackTensorSections
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance s2rAnon5 : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint
local instance s2rAnon6 : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint

abbrev ι (Z : Scheme.{u}) : Z.Modules ⥤ Z.PresheafOfModules := SheafOfModules.toPMod Z.sheaf.obj
    Z.ringCatSheaf.property

end PullbackTensorSections
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.PullbackTensorSections
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
universe u
local instance presheafSectionsModule_s2r7 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace PullbackTensorSections
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance s2rAnon8 : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint
local instance s2rAnon9 : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint

local instance : (pf f).LaxMonoidal :=
  PresheafOfModules.pushforward_laxMonoidal
    (F := TopologicalSpace.Opens.map f.base) (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

abbrev adj₀ : pullback₀ f ⊣ pf f :=
  PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

abbrev e : Modules.sheafify Y ⋙ Modules.pullback f ≅ pullback₀ f ⋙ Modules.sheafify X :=
  SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom

def pb₀Section (P : Y.PresheafOfModules) (V : Y.Opens) (s : P.obj (op V)) :
    ((pullback₀ f).obj P).obj (op (f ⁻¹ᵁ V)) :=
  ((adj₀ f).unit.app P).app (op V) s

def shUnit {Z : Scheme.{u}} (A : Z.PresheafOfModules) (W : Z.Opens) (a : A.obj (op W)) :
    Γ((Modules.sheafify Z).obj A, W) :=
  ((adj Z).unit.app A).app (op W) a

lemma sheafify_map_app_shUnit {Z : Scheme.{u}} {A A' : Z.PresheafOfModules} (g : A ⟶ A') (W :
    Z.Opens)
    (z : A.obj (op W)) :
    Scheme.Modules.Hom.app ((Modules.sheafify Z).map g) W (shUnit A W z) = shUnit A' W (g.app
      (op W) z) := by
  have h := (adj Z).unit.naturality g
  exact ((congrArg (fun zq => zq.app (op W) z) h.symm) :)

lemma counit_app_shUnit (L : Y.Modules) (V : Y.Opens) (s : Γ(L, V)) :
    Scheme.Modules.Hom.app ((adj Y).counit.app L) V (shUnit ((ι Y).obj L) V s) = s := by
  have h := (adj Y).right_triangle_components L
  exact ((congrArg (fun zq => zq.app (op V) s) h) :)

lemma homEquiv_symm_app_pb₀Section {A : Y.PresheafOfModules} {B : X.PresheafOfModules}
    (k : A ⟶ (pf f).obj B) (V : Y.Opens) (z : A.obj (op V)) :
    (((adj₀ f).homEquiv A B).symm k).app (op (f ⁻¹ᵁ V)) (pb₀Section f A V z) =
      (k.app (op V) z : B.obj (op (f ⁻¹ᵁ V))) := by
  have h1 := (adj₀ f).homEquiv_unit (X := A) (Y := B) (f := ((adj₀ f).homEquiv A B).symm k)
  have h := (((adj₀ f).homEquiv A B).apply_symm_apply k).symm.trans h1
  exact ((congrArg (fun zq => zq.app (op V) z) h.symm) :)

lemma e_hom_app_pullbackLocalSection (P : Y.PresheafOfModules) (V : Y.Opens) (s : P.obj (op V)) :
    Scheme.Modules.Hom.app ((e f).hom.app P) (f ⁻¹ᵁ V) (pullbackLocalSection f (shUnit P V s)) =
      shUnit ((pullback₀ f).obj P) (f ⁻¹ᵁ V) (pb₀Section f P V s) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).comp
      (SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom))
    ((PresheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom.hom).comp
      (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj))) P
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at h
  exact ((congrArg (fun zq => zq.app (op V) s) h) :)

lemma e_inv_app_shUnit (P : Y.PresheafOfModules) (V : Y.Opens) (s : P.obj (op V)) :
    Scheme.Modules.Hom.app ((e f).inv.app P) (f ⁻¹ᵁ V) (shUnit ((pullback₀ f).obj P) (f ⁻¹ᵁ V)
      (pb₀Section f P V s)) =
      pullbackLocalSection f (shUnit P V s) := by
  rw [← e_hom_app_pullbackLocalSection]
  change Scheme.Modules.Hom.app ((e f).hom.app P ≫ (e f).inv.app P) (f ⁻¹ᵁ V) _ = _
  rw [Iso.hom_inv_id_app]
  rfl

lemma pb₀_δ_eq (P Q : Y.PresheafOfModules) :
    δ (pullback₀ f) P Q = ((adj₀ f).homEquiv _ _).symm
      (((adj₀ f).unit.app P ⊗ₘ (adj₀ f).unit.app Q) ≫ μ (pf f) _ _) := by
  exact Adjunction.leftAdjointOplaxMonoidal_δ (adj₀ f) P Q

lemma pb₀_δ_app_pb₀Section_tmul (P Q : Y.PresheafOfModules) (V : Y.Opens) (x : P.obj (op V)) (y
    : Q.obj (op V)) :
    (δ (pullback₀ f) P Q).app (op (f ⁻¹ᵁ V)) (pb₀Section f (P ⊗ Q) V (x ⊗ₜ[Γ(Y, V)] y)) =
      (pb₀Section f P V x ⊗ₜ[Γ(X, f ⁻¹ᵁ V)] pb₀Section f Q V y :
        (((pullback₀ f).obj P).obj (op (f ⁻¹ᵁ V)) ⊗[Γ(X, f ⁻¹ᵁ V)] ((pullback₀ f).obj Q).obj (op
          (f ⁻¹ᵁ V)) :)) := by
  rw [pb₀_δ_eq]
  refine (homEquiv_symm_app_pb₀Section f
    (((adj₀ f).unit.app P ⊗ₘ (adj₀ f).unit.app Q) ≫ μ (pf f) _ _) V (x ⊗ₜ[Γ(Y, V)] y)).trans ?_
  change (μ (pf f) ((pullback₀ f).obj P) ((pullback₀ f).obj Q)).app (op V)
    ((((adj₀ f).unit.app P ⊗ₘ (adj₀ f).unit.app Q)).app (op V) (x ⊗ₜ[Γ(Y, V)] y)) = _
  erw [PresheafOfModules.PullbackMonoidal.tensorHom_app_tmul]
  erw [PresheafOfModules.PullbackMonoidal.pf_μ_app_tmul]
  rfl

lemma sheafify_δ_app_shUnit_tmul (A B : X.PresheafOfModules) (W : X.Opens) (a : A.obj (op W)) (b
    : B.obj (op W)) :
    (δ (Modules.sheafify X) A B).app W (shUnit (A ⊗ B) W (a ⊗ₜ[Γ(X, W)] b)) =
      Modules.tensorSections (L := (Modules.sheafify X).obj A) (M := (Modules.sheafify X).obj B)
        (shUnit A W a) (shUnit B W b) := by
  have h := Modules.sheafify_mu_app_tensorSections A B a b
  have h2 := (congrArg (fun zq => zq.app W
    (Modules.tensorSections (L := (Modules.sheafify X).obj A) (M := (Modules.sheafify X).obj B)
      (shUnit A W a) (shUnit B W b))) (Functor.Monoidal.μ_δ (Modules.sheafify X) A B))
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h2
  change (δ (Modules.sheafify X) A B).app W ((μ (Modules.sheafify X) A B).app W _) = _ at h2
  erw [h] at h2
  exact h2

lemma e_hom_app_tensor_comp_δ (P Q : Y.PresheafOfModules) :
    (e f).hom.app (P ⊗ Q) ≫ δ (pullback₀ f ⋙ Modules.sheafify X) P Q =
      δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q ≫ ((e f).hom.app P ⊗ₘ (e f).hom.app Q) := by
  have : MorphismProperty.ContainsIdentities (C := Y.PresheafOfModules)
      (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj) :=
    MorphismProperty.ContainsIdentities.inverseImage
      (P := (Opens.grothendieckTopology Y).W (A := AddCommGrpCat.{u}))
      (PresheafOfModules.toPresheaf (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
  let := SheafOfModules.presheafW_isMonoidal
    (J := Opens.grothendieckTopology Y) Y.sheaf.obj Y.ringCatSheaf.property
  have hmon : NatTrans.IsMonoidal (F₁ := Modules.sheafify Y ⋙ Modules.pullback f)
      (F₂ := pullback₀ f ⋙ Modules.sheafify X) (e f).hom :=
    Localization.Monoidal.lifting_isMonoidal (Modules.sheafify Y)
      (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj)
      (Modules.pullback f) (pullback₀ f ⋙ Modules.sheafify X)
  have T := hmon.tensor P Q
  calc (e f).hom.app (P ⊗ Q) ≫ δ (pullback₀ f ⋙ Modules.sheafify X) P Q
      = (δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q ≫ μ (Modules.sheafify Y ⋙
        Modules.pullback f) P Q) ≫
          (e f).hom.app (P ⊗ Q) ≫ δ (pullback₀ f ⋙ Modules.sheafify X) P Q := by
        rw [Functor.Monoidal.δ_μ, Category.id_comp]
    _ = δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q ≫
          (((e f).hom.app P ⊗ₘ (e f).hom.app Q) ≫ μ (pullback₀ f ⋙ Modules.sheafify X) P Q) ≫
            δ (pullback₀ f ⋙ Modules.sheafify X) P Q := by
        rw [← T]; simp only [Category.assoc]
    _ = δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q ≫ ((e f).hom.app P ⊗ₘ (e f).hom.app Q) := by
        rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

lemma pf_ε_app (V : Y.Opens) (g : (𝟙_ Y.PresheafOfModules).obj (op V)) :
    (ε (pf f)).app (op V) g = (f.app V (show Γ(Y, V) from g) :
      ((pf f).obj (𝟙_ X.PresheafOfModules)).obj (op V)) := by
  let : (PresheafOfModules.restrictScalars
      (PresheafOfModules.ringCatHom (R := (TopologicalSpace.Opens.map f.base).op ⋙ X.sheaf.obj)
        f.c)).LaxMonoidal :=
    PresheafOfModules.restrictScalars_laxMonoidal
      (R := (TopologicalSpace.Opens.map f.base).op ⋙ X.sheaf.obj) (S := Y.sheaf.obj) f.c
  change (ε (PresheafOfModules.restrictScalars
      (PresheafOfModules.ringCatHom (R := (TopologicalSpace.Opens.map f.base).op ⋙ X.sheaf.obj)
        f.c)) ≫
    (PresheafOfModules.restrictScalars
      (PresheafOfModules.ringCatHom (R := (TopologicalSpace.Opens.map f.base).op ⋙ X.sheaf.obj)
        f.c)).map
        (ε (PresheafOfModules.pushforward₀OfCommRingCat (TopologicalSpace.Opens.map f.base)
          X.sheaf.obj))).app
      (op V) g = _
  erw [show ε (PresheafOfModules.pushforward₀OfCommRingCat (TopologicalSpace.Opens.map f.base)
    X.sheaf.obj)
      = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.comp_id]
  erw [ModuleCat.restrictScalars_η]

lemma pb₀_η_app_pb₀Section (V : Y.Opens) (g : (𝟙_ Y.PresheafOfModules).obj (op V)) :
    (η (pullback₀ f)).app (op (f ⁻¹ᵁ V)) (pb₀Section f (𝟙_ Y.PresheafOfModules) V g)
      = (f.app V (show Γ(Y, V) from g) : (𝟙_ X.PresheafOfModules).obj (op (f ⁻¹ᵁ V))) := by
  have h : η (pullback₀ f) = ((adj₀ f).homEquiv _ _).symm (ε (pf f)) :=
    Adjunction.leftAdjointOplaxMonoidal_η (adj₀ f)
  rw [h]
  erw [homEquiv_symm_app_pb₀Section f (ε (pf f)) V g]
  exact pf_ε_app f V g

lemma pb₀_ε_app (V : Y.Opens) (g : (𝟙_ Y.PresheafOfModules).obj (op V)) :
    (ε (pullback₀ f)).app (op (f ⁻¹ᵁ V)) (f.app V (show Γ(Y, V) from g) : (𝟙_
      X.PresheafOfModules).obj (op (f ⁻¹ᵁ V)))
      = pb₀Section f (𝟙_ Y.PresheafOfModules) V g := by
  have h1 := pb₀_η_app_pb₀Section f V g
  have h2 := (congrArg (fun zq => zq.app (op (f ⁻¹ᵁ V))
    (pb₀Section f (𝟙_ Y.PresheafOfModules) V g)) (Functor.Monoidal.η_ε (pullback₀ f)))
  change (ε (pullback₀ f)).app (op (f ⁻¹ᵁ V))
      ((η (pullback₀ f)).app (op (f ⁻¹ᵁ V)) (pb₀Section f (𝟙_ Y.PresheafOfModules) V g))
    = pb₀Section f (𝟙_ Y.PresheafOfModules) V g at h2
  rw [h1] at h2
  exact h2

lemma sheafify_ε_app {Z : Scheme.{u}} (W : Z.Opens) (c : Γ(𝟙_ Z.Modules, W)) :
    Scheme.Modules.Hom.app (ε (Modules.sheafify Z)) W c = shUnit (𝟙_ Z.PresheafOfModules) W c := by
  have h1 : Scheme.Modules.Hom.app (η (Modules.sheafify Z)) W (shUnit (𝟙_ Z.PresheafOfModules) W
    c) = c :=
    counit_app_shUnit (𝟙_ Z.Modules) W c
  have h2 := (congrArg (fun zq => zq.app W (shUnit (𝟙_
    Z.PresheafOfModules) W c)) (Functor.Monoidal.η_ε (Modules.sheafify Z)))
  change Scheme.Modules.Hom.app (ε (Modules.sheafify Z)) W
      (Scheme.Modules.Hom.app (η (Modules.sheafify Z)) W (shUnit (𝟙_ Z.PresheafOfModules) W c))
    = shUnit (𝟙_ Z.PresheafOfModules) W c at h2
  rw [h1] at h2
  exact h2

lemma pullback_ε_app_unitSection (V : Y.Opens) :
    Scheme.Modules.Hom.app (ε (Modules.pullback f)) (f ⁻¹ᵁ V) (Modules.unitSection (f ⁻¹ᵁ V))
      = pullbackLocalSection f (Modules.unitSection V) := by
  have : MorphismProperty.ContainsIdentities (C := Y.PresheafOfModules)
      (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj) :=
    MorphismProperty.ContainsIdentities.inverseImage
      (P := (Opens.grothendieckTopology Y).W (A := AddCommGrpCat.{u}))
      (PresheafOfModules.toPresheaf (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
  let := SheafOfModules.presheafW_isMonoidal
    (J := Opens.grothendieckTopology Y) Y.sheaf.obj Y.ringCatSheaf.property
  have hε := Localization.Monoidal.functorMonoidalOfComp_ε (Modules.sheafify Y)
    (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj)
    (Modules.pullback f) (pullback₀ f ⋙ Modules.sheafify X)
  erw [hε, Functor.LaxMonoidal.comp_ε]
  change Scheme.Modules.Hom.app ((Modules.pullback f).map (η (Modules.sheafify Y))) (f ⁻¹ᵁ V)
    (Scheme.Modules.Hom.app ((e f).inv.app (𝟙_ Y.PresheafOfModules)) (f ⁻¹ᵁ V)
      (Scheme.Modules.Hom.app ((Modules.sheafify X).map (ε (pullback₀ f))) (f ⁻¹ᵁ V)
        (Scheme.Modules.Hom.app (ε (Modules.sheafify X)) (f ⁻¹ᵁ V) (Modules.unitSection (f ⁻¹ᵁ
          V))))) = _
  rw [sheafify_ε_app]
  have hmap : Scheme.Modules.Hom.app ((Modules.sheafify X).map (ε (pullback₀ f))) (f ⁻¹ᵁ V)
      (shUnit (𝟙_ X.PresheafOfModules) (f ⁻¹ᵁ V) (Modules.unitSection (f ⁻¹ᵁ V)))
      = shUnit ((pullback₀ f).obj (𝟙_ Y.PresheafOfModules)) (f ⁻¹ᵁ V)
          ((ε (pullback₀ f)).app (op (f ⁻¹ᵁ V))
            (show (𝟙_ X.PresheafOfModules).obj (op (f ⁻¹ᵁ V)) from Modules.unitSection (f ⁻¹ᵁ
              V))) :=
    sheafify_map_app_shUnit (ε (pullback₀ f)) (f ⁻¹ᵁ V) _
  have h1 : (ε (pullback₀ f)).app (op (f ⁻¹ᵁ V))
      (show (𝟙_ X.PresheafOfModules).obj (op (f ⁻¹ᵁ V)) from Modules.unitSection (f ⁻¹ᵁ V))
        = pb₀Section f (𝟙_ Y.PresheafOfModules) V (Modules.unitSection V) := by
    erw [← pb₀_ε_app f V (Modules.unitSection V)]
    congr 1
    exact ((f.app V).hom.map_one).symm
  erw [hmap, h1, e_inv_app_shUnit, ← pullbackLocalSection_app]
  congr 1
  exact counit_app_shUnit (𝟙_ Y.Modules) V (Modules.unitSection V)

theorem pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection (V : Y.Opens) :
    (pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V) (pullbackLocalSection f (Modules.unitSection V))
      = Modules.unitSection (f ⁻¹ᵁ V) := by
  rw [← pullback_ε_app_unitSection]
  change Scheme.Modules.Hom.app (ε (Modules.pullback f) ≫ (Functor.Monoidal.εIso
    (Modules.pullback f)).inv)
    (f ⁻¹ᵁ V) (Modules.unitSection (f ⁻¹ᵁ V)) = _
  rw [Functor.Monoidal.εIso_inv, Functor.Monoidal.ε_η]
  rfl

theorem pullbackTensorUnitObjIso_hom_app_pullbackLocalSection' (V : Y.Opens) (g : Γ(𝟙_
    Y.Modules, V)) :
    ((pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V)) (pullbackLocalSection f g) =
      (show Γ(𝟙_ X.Modules, f ⁻¹ᵁ V) from f.app V (show Γ(Y, V) from g)) := by
  have hg : (show Γ(Y, V) from g) • Modules.unitSection V = g := by
    change (show Γ(Y, V) from g) * 1 = (show Γ(Y, V) from g)
    exact mul_one _
  have key : ((pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V))
      (pullbackLocalSection f ((show Γ(Y, V) from g) • Modules.unitSection V)) =
        (show Γ(𝟙_ X.Modules, f ⁻¹ᵁ V) from f.app V (show Γ(Y, V) from g)) := by
    rw [pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul,
      pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection]
    change f.app V (show Γ(Y, V) from g) * 1 = _
    rw [mul_one]
  rw [hg] at key
  exact key

end PullbackTensorSections
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
universe u
local instance presheafSectionsModule_s2r10 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
universe u
local instance presheafSectionsModule_s2r11 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section

end

end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
end ProofImplementation

section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
universe u
local instance presheafSectionsModule_s2r11_s2d1 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
theorem AlgebraicGeometry.Scheme.Modules.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
    {X Y : AlgebraicGeometry.Scheme.{u}} (φ : X ⟶ Y) (U : Y.Opens) :
    (AlgebraicGeometry.Scheme.Modules.pullbackTensorUnitObjIso φ).hom.app (φ ⁻¹ᵁ U)
      (AlgebraicGeometry.Scheme.Modules.pullbackLocalSection φ
        (AlgebraicGeometry.Scheme.Modules.unitSection U)) =
    AlgebraicGeometry.Scheme.Modules.unitSection (φ ⁻¹ᵁ U) :=
  AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection φ U

end

section ProofImplementation
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
universe u
local instance presheafSectionsModule_s2r11_s2d2 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end ProofImplementation

end Src_DotTwoNeronPort164

section Src_DotTwoNeronPort193

section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace LocalExtensionCharts

theorem isDominant_of_genericPoint_mem {X Y : Scheme.{u}} [IrreducibleSpace Y] (f : X ⟶ Y)
    (h : genericPoint Y ∈ Set.range f.base) : IsDominant f := by
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  have hc : closure ({genericPoint Y} : Set Y) = (⊤ : Set Y) := genericPoint_spec Y
  rw [Set.top_eq_univ] at hc
  rw [← hc]
  exact closure_mono (Set.singleton_subset_iff.mpr h)

end LocalExtensionCharts

theorem exists_nhds_extension_chart_of_catchesIndexOnePoints
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)} [IsSeparated gK]
    (M : ModelFamily R K gK) (hM : ∀ i, LocallyOfFiniteType (M.str i))
    (hpts : M.CatchesIndexOnePoints)
    {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (ζ : Z) (hζ : z.base ζ = IsLocalRing.closedPoint R)
    (hmax : ∀ y : Z, y ⤳ ζ → z.base y = IsLocalRing.closedPoint R → y = ζ) :
    ∃ (i : M.ι) (U : Z.Opens) (_ : ζ ∈ U) (u : SchemeHomOver (U.ι ≫ z) (M.str i)),
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K (M.str i) (U.ι ≫ z) u)
        (M.chart i)).1 =
        pullback.map (U.ι ≫ z) (specGenericFibreInclusion R K) z (specGenericFibreInclusion R K)
          U.ι (𝟙 _)
          (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            uK.1 := by
  classical
  let g : CommRingCat.of R ⟶ (Spec (CommRingCat.of R)).presheaf.stalk (z.base ζ) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec (CommRingCat.of R)).presheaf.germ ⊤ (z.base
      ζ) trivial
  let φc : CommRingCat.of R ⟶ Z.presheaf.stalk ζ := g ≫ z.stalkMap ζ
  let algRO : Algebra R (Z.presheaf.stalk ζ) := φc.hom.toAlgebra
  have hfac : Z.fromSpecStalk ζ ≫ z = Spec.map φc := by
    rw [Spec.map_comp, ← Scheme.SpecMap_stalkMap_fromSpecStalk z, Spec.fromSpecStalk_eq]
  have halg : Z.fromSpecStalk ζ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap R
    (Z.presheaf.stalk ζ))) := by
    rw [hfac]; rfl
  obtain ⟨hdom, hdvr, hloc, hidx⟩ :=
    NeronModelInfra.isIndexOneExtension_stalk_of_smooth_of_forall_specializes z ζ hζ hmax halg
  have : IsDomain (Z.presheaf.stalk ζ) := hdom
  have : IsDiscreteValuationRing (Z.presheaf.stalk ζ) := hdvr
  have : IsLocalHom (algebraMap R (Z.presheaf.stalk ζ)) := hloc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hne0 : algebraMap R (Z.presheaf.stalk ζ) ϖ ≠ 0 := by
    intro h0
    apply IsDiscreteValuationRing.not_a_field (Z.presheaf.stalk ζ)
    rw [← hidx.map_maximalIdeal, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      Ideal.map_span,
      Set.image_singleton, h0, Ideal.span_singleton_eq_bot]
  have hinj : Function.Injective (algebraMap R (Z.presheaf.stalk ζ)) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hker
    have : (RingHom.ker (algebraMap R (Z.presheaf.stalk ζ))).IsPrime := RingHom.ker_isPrime _
    have hmax' := Ring.DimensionLEOne.maximalOfPrime hker this
    have : ϖ ∈ RingHom.ker (algebraMap R (Z.presheaf.stalk ζ)) := by
      rw [IsLocalRing.eq_maximalIdeal hmax']; exact hϖm
    exact hne0 this
  have hinjK : Function.Injective (algebraMap R (FractionRing (Z.presheaf.stalk ζ))) := by
    rw [IsScalarTower.algebraMap_eq R (Z.presheaf.stalk ζ) (FractionRing (Z.presheaf.stalk ζ))]
    exact (IsFractionRing.injective (Z.presheaf.stalk ζ) (FractionRing (Z.presheaf.stalk
      ζ))).comp hinj
  let algKK : Algebra K (FractionRing (Z.presheaf.stalk ζ)) := (IsFractionRing.lift
    hinjK).toAlgebra
  have : IsScalarTower R K (FractionRing (Z.presheaf.stalk ζ)) :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap hinjK r).symm
  let xZ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ζ)))) z :=
    ⟨Z.fromSpecStalk ζ, halg⟩
  obtain ⟨i, x, hx⟩ := hpts (Z.presheaf.stalk ζ) (FractionRing (Z.presheaf.stalk ζ)) hidx
    (schemeHomOverComp (pointGenericFibre (K := K) (K' := FractionRing (Z.presheaf.stalk ζ)) xZ)
      uK)
  have : LocallyOfFiniteType (M.str i) := hM i
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  obtain ⟨U, hζU, v, hv, hvx⟩ :=
    AlgebraicGeometry.Scheme.exists_opens_extension_of_fromSpecStalk z (M.str i) ζ x.1
      (x.2.trans halg.symm)
  have hstalk : ∀ y : Z, IsDomain (Z.presheaf.stalk y) := fun y =>
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R
      z y).1
  have : IsReduced Z := by
    have : ∀ y : Z, IsReduced (Z.presheaf.stalk y) := fun y =>
      have : IsDomain (Z.presheaf.stalk y) := hstalk y
      inferInstance
    exact isReduced_of_isReduced_stalk Z
  obtain ⟨hCopen, -⟩ := AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk hstalk ζ
  let C : Z.Opens := ⟨irreducibleComponent ζ, hCopen⟩
  let U' : Z.Opens := U ⊓ C
  have hζU' : ζ ∈ U' := ⟨hζU, mem_irreducibleComponent⟩
  have hqs : QuasiSober (U' : Set Z) := U'.isOpen.isOpenEmbedding_subtypeVal.quasiSober
  have hirr : IrreducibleSpace (U' : Set Z) := by
    refine Subtype.irreducibleSpace ⟨⟨ζ, hζU'⟩, ?_⟩
    exact isIrreducible_irreducibleComponent.isPreirreducible.open_subset U'.isOpen (fun y hy =>
      hy.2)
  have hqs' : QuasiSober (U' : Scheme.{u}) := hqs
  have hirr' : IrreducibleSpace (U' : Scheme.{u}) := hirr
  let v' : (U' : Scheme.{u}) ⟶ M.X i := Z.homOfLE inf_le_left ≫ v
  have hv' : v' ≫ M.str i = U'.ι ≫ z := by
    rw [Category.assoc, hv, ← Category.assoc, Scheme.homOfLE_ι]
  have hvx' : U'.fromSpecStalkOfMem ζ hζU' ≫ v' = x.1 := by
    rw [← hvx, ← Category.assoc]
    congr 1
    rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι]
  refine ⟨i, U', hζU', ⟨v', hv'⟩, ?_⟩
  have : IsOpenImmersion (specGenericFibreInclusion R K) := inferInstance
  have : IsReduced (U' : Scheme.{u}) := isReduced_of_isOpenImmersion U'.ι
  have : IsReduced (pullback (U'.ι ≫ z) (specGenericFibreInclusion R K)) :=
    isReduced_of_isOpenImmersion (pullback.fst (U'.ι ≫ z) (specGenericFibreInclusion R K))
  let xU : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ζ))))
    (U'.ι ≫ z) :=
    ⟨U'.fromSpecStalkOfMem ζ hζU', by
      rw [← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
      exact halg⟩
  let ιK := (pointGenericFibre (K := K) (K' := FractionRing (Z.presheaf.stalk ζ)) xU).1
  have hdomO : IsDominant (U'.fromSpecStalkOfMem ζ hζU') := by
    apply LocalExtensionCharts.isDominant_of_genericPoint_mem
    have hsp : (U'.ι).base (genericPoint (U' : Scheme.{u})) ⤳ ζ :=
      (genericPoint_specializes (⟨ζ, hζU'⟩ : (U' : Scheme.{u}))).map U'.ι.base.hom.continuous
    have hmem : (U'.ι).base (genericPoint (U' : Scheme.{u})) ∈ Set.range (Z.fromSpecStalk
      ζ).base := by
      rw [Scheme.range_fromSpecStalk]; exact hsp
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q, ?_⟩
    apply U'.ι.isOpenEmbedding.injective
    rw [← hq, ← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι]
  have hdomK : IsDominant (Spec.map (CommRingCat.ofHom
      (algebraMap (Z.presheaf.stalk ζ) (FractionRing (Z.presheaf.stalk ζ))))) := by
    apply LocalExtensionCharts.isDominant_of_genericPoint_mem
    refine ⟨IsLocalRing.closedPoint _, ?_⟩
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap (Z.presheaf.stalk ζ) (FractionRing (Z.presheaf.stalk ζ)))
      (IsLocalRing.maximalIdeal (FractionRing (Z.presheaf.stalk ζ))) = ⊥
    have hm : IsLocalRing.maximalIdeal (FractionRing (Z.presheaf.stalk ζ)) = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    rw [hm, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective (Z.presheaf.stalk ζ) _)]
  have : IsDominant ιK := by
    have hcomp : ιK ≫ pullback.fst (U'.ι ≫ z) (specGenericFibreInclusion R K) =
        Spec.map (CommRingCat.ofHom (algebraMap (Z.presheaf.stalk ζ) (FractionRing
          (Z.presheaf.stalk ζ)))) ≫
          U'.fromSpecStalkOfMem ζ hζU' :=
      pointGenericFibre_coe_comp_fst xU
    have : IsDominant (ιK ≫ pullback.fst (U'.ι ≫ z) (specGenericFibreInclusion R K)) := by
      rw [hcomp]; infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion ιK (pullback.fst (U'.ι ≫ z)
      (specGenericFibreInclusion R K))
  have hxval : (pointGenericFibre (K := K) (K' := FractionRing (Z.presheaf.stalk ζ)) x).1 ≫
    (M.chart i).1 =
      (pointGenericFibre (K := K) (K' := FractionRing (Z.presheaf.stalk ζ)) xZ).1 ≫ uK.1 :=
    congrArg Subtype.val hx
  have hleft : ιK ≫ (genericFibreRestrict R K (M.str i) (U'.ι ≫ z) ⟨v', hv'⟩).1 =
      (pointGenericFibre (K := K) (K' := FractionRing (Z.presheaf.stalk ζ)) x).1 := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      simp only [genericFibreRestrict, pullback.lift_fst]
      rw [← Category.assoc, show ιK ≫ pullback.fst (U'.ι ≫ z) (specGenericFibreInclusion R K) =
        _ from
        pointGenericFibre_coe_comp_fst xU, pointGenericFibre_coe_comp_fst x, Category.assoc, hvx']
    · rw [Category.assoc]
      simp only [genericFibreRestrict, pullback.lift_snd]
      rw [show ιK ≫ pullback.snd (U'.ι ≫ z) (specGenericFibreInclusion R K) = _ from
        pointGenericFibre_coe_comp_snd xU, pointGenericFibre_coe_comp_snd x]
  have hright : ιK ≫ pullback.map (U'.ι ≫ z) (specGenericFibreInclusion R K) z
    (specGenericFibreInclusion R K) U'.ι
      (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) =
      (pointGenericFibre (K := K) (K' := FractionRing (Z.presheaf.stalk ζ)) xZ).1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show ιK ≫ pullback.fst (U'.ι ≫ z) (specGenericFibreInclusion R K) = _ from
          pointGenericFibre_coe_comp_fst xU,
        pointGenericFibre_coe_comp_fst xZ, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
        show ιK ≫ pullback.snd (U'.ι ≫ z) (specGenericFibreInclusion R K) = _ from
          pointGenericFibre_coe_comp_snd xU,
        pointGenericFibre_coe_comp_snd xZ, Category.comp_id]
  apply ext_of_isDominant_of_isSeparated gK ?_ ιK ?_
  · rw [(schemeHomOverComp (genericFibreRestrict R K (M.str i) (U'.ι ≫ z) ⟨v', hv'⟩) (M.chart
    i)).2,
      Category.assoc, uK.2, pullback.lift_snd, Category.comp_id]
  · rw [schemeHomOverComp_coe, ← Category.assoc, hleft, hxval, ← Category.assoc, hright]

end NeronModelInfra
end

end Src_DotTwoNeronPort193

section Src_DotTwoNeronPort225

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs
namespace OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih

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
namespace PivotAux

theorem support_vanishingIdeal' {V : Scheme.{u}} (Z : Closeds V) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z :=
  SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)

end AlgebraicGeometry.OModulePresheaf.PivotAux
end

section

open CategoryTheory
open TopologicalSpace
open Opposite

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace PivotAux

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

end AlgebraicGeometry.OModulePresheaf.PivotAux

end

section

open CategoryTheory
open TopologicalSpace
open Opposite

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace PivotAux

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

theorem cechFinite_pow [IsNoetherianRing R] [IsSeparated π] (K : V.OrderedAffineCover)
    {F : OModulePresheaf π} (n : ℕ) (hF : F.CechFinite K) : (F.pow n).CechFinite K := by
  induction n with
  | zero =>
    have hC : ∀ q, Subsingleton ((F.pow 0).cochain K q) :=
      fun q => ⟨fun a b => funext fun s => funext fun k => k.elim0⟩
    exact ⟨(haveI := hC 0; ⟨⟨∅, Subsingleton.elim _ _⟩⟩),
      fun i => (haveI := hC (i + 1); ⟨⟨∅, Subsingleton.elim _ _⟩⟩)⟩
  | succ m ih =>
    exact cechFinite_of_affSES_mid (AffSES.powSucc F m) K ih hF

end AlgebraicGeometry.OModulePresheaf.PivotAux

end

end

end OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open AlgebraicCurves.Cohomology.Cech.Proofs in
open AlgebraicGeometry.OModulePresheaf
  OModulePresheaf_cechFinite_pushforward_of_isIntegral_of_ih.AlgebraicGeometry.OModulePresheaf in
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_of_isIntegral_of_ih
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    (K : V.OrderedAffineCover) {Z₀ : TopologicalSpace.Closeds V} (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (hO : (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
      Z₀).subschemeι).CechFinite K)
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
      G.CechFinite K)
    (H : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hc : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsCoherent)
    (hq : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsQuasicoherent) :
    (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).CechFinite K := by
  have : IsSeparated π := inferInstance
  have : IsNoetherian V := LocallyOfFiniteType.isNoetherian π
  have : IsLocallyNoetherian V := inferInstance
  let Z₀S := (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme
  let iZ := (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
  let G : OModulePresheaf π := OModulePresheaf.pushforward π iZ H
  let O : OModulePresheaf π := OModulePresheaf.pushforwardUnit π iZ
  have := hint
  have : IsProper (iZ ≫ π) := inferInstance
  have hOc : O.IsCoherent := isCoherent_pushforwardUnit iZ
  have hOq : O.IsQuasicoherent := isQuasicoherent_pushforwardUnit iZ
  change G.CechFinite K
  obtain ⟨r, Z₁, hZ₁_lt, P, hPc, hPq, α, β, hαbij, hβbij⟩ :
      ∃ (r : ℕ) (Z₁ : Closeds V), Z₁ < Z₀ ∧
        ∃ (P : OModulePresheaf π), P.IsCoherent ∧ P.IsQuasicoherent ∧
        ∃ (α : OModulePresheaf.Hom P G) (β : OModulePresheaf.Hom P (O.pow r)),
          (∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Z₁ = ∅ →
            Function.Bijective (α.app U.1)) ∧
          (∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Z₁ = ∅ →
            Function.Bijective (β.app U.1)) := by
    obtain ⟨U₀, f, hW₀Z, r, y, hψbij⟩ :=
      AlgebraicGeometry.OModulePresheaf.exists_basicOpen_sections_free_of_isIntegral π hZ₀ hint H
        hc hq
    set W₀ := V.basicOpen f
    have hW₀U₀ : W₀ ≤ U₀.1 := V.basicOpen_le f
    set Z₁ : Closeds V := ⟨(Z₀ : Set V) \ W₀, Z₀.2.sdiff W₀.2⟩
    have hZ₁_lt : Z₁ < Z₀ := ⟨fun x hx => hx.1,
      fun h => let ⟨x, hxW, hxZ⟩ := hW₀Z; (h hxZ).2 hxW⟩
    set Or := O.pow r
    let ψ₀ : ∀ (W : V.Opens), W ≤ U₀.1 → Or.obj W →ₗ[R] G.obj W := fun W hWU =>
      letI := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W)
      haveI := H.isScalarTower (iZ ⁻¹ᵁ W)
      ∑ i, ({ toFun := fun mm => (mm i : Γ(Z₀S, iZ ⁻¹ᵁ W)) •
                H.res ((Opens.map iZ.base).monotone hWU) (y i)
              map_add' := fun a b => add_smul _ _ _
              map_smul' := fun c a => smul_assoc c _ _ } :
        (Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W)) →ₗ[R] H.obj (iZ ⁻¹ᵁ W))
    have hψ₀_apply : ∀ {W} (hWU : W ≤ U₀.1) (m : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W)),
        ψ₀ W hWU m = ∑ i, m i • H.res ((Opens.map iZ.base).monotone hWU) (y i) :=
      fun {W} hWU m => by
        let := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W)
        exact LinearMap.sum_apply (M₂ := H.obj (iZ ⁻¹ᵁ W)) _ _ m
    have hψ₀_Γlin : ∀ {W} (hWU : W ≤ U₀.1) (b : Γ(V, W)) (m : Or.obj W),
        ψ₀ W hWU (b • m) = b • ψ₀ W hWU m := fun {W} hWU b m => by
      let := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W)
      let m' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W) := m
      let bm' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W) := b • m
      refine (hψ₀_apply hWU bm').trans
        (Eq.trans ?_ (congrArg (b • ·) (hψ₀_apply hWU m').symm))
      change (∑ i, bm' i • H.res ((Opens.map iZ.base).monotone hWU) (y i) : H.obj (iZ ⁻¹ᵁ W))
        = (iZ.appLE W (iZ ⁻¹ᵁ W) le_rfl).hom b
            • ∑ i, m' i • H.res ((Opens.map iZ.base).monotone hWU) (y i)
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_smul _ (m' i) _
    have hψ₀_nat : ∀ {W W' : V.Opens} (hWW' : W ≤ W') (hW'U : W' ≤ U₀.1) (m : Or.obj W'),
        G.res hWW' (ψ₀ W' hW'U m) = ψ₀ W (hWW'.trans hW'U) (Or.res hWW' m) :=
      fun {W W'} hWW' hW'U m => by
        let := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W')
        let := (fun O => (Scheme.TwoAffineOpenCover.algebraOfHom (iZ ≫ π) O).toModule) (iZ ⁻¹ᵁ W)
        let m' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W') := m
        let rm' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W) := Or.res hWW' m
        refine (congrArg (G.res hWW') (hψ₀_apply hW'U m')).trans
          (Eq.trans ?_ (hψ₀_apply (hWW'.trans hW'U) rm').symm)
        change (H.res ((Opens.map iZ.base).monotone hWW')
              (∑ i, m' i • H.res ((Opens.map iZ.base).monotone hW'U) (y i)) : H.obj (iZ ⁻¹ᵁ W))
          = ∑ i, rm' i • H.res ((Opens.map iZ.base).monotone (hWW'.trans hW'U)) (y i)
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (H.res_smul ((Opens.map iZ.base).monotone hWW') (m' i) _).trans
            (congrArg (rm' i • ·) (LinearMap.congr_fun (H.res_comp _ _).symm (y i)))
    let δapp : ∀ U : V.Opens, G.obj U × Or.obj U →ₗ[R] G.obj (U ⊓ W₀) := fun U =>
      (G.res (inf_le_left : U ⊓ W₀ ≤ U)).comp (LinearMap.fst R _ _) -
        (ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀)).comp
          ((Or.res (inf_le_left : U ⊓ W₀ ≤ U)).comp (LinearMap.snd R _ _))
    have hδapp_apply : ∀ (U : V.Opens) (xm : (G.prod Or).obj U),
        δapp U xm = G.res inf_le_left xm.1
          - ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀) (Or.res inf_le_left xm.2) := fun U xm => rfl
    let δ : OModulePresheaf.Hom (G.prod Or)
        (G.restrOpen W₀) :=
      { app := δapp
        app_smul := fun U a xm =>
          (congrArg₂ (· - ·) (G.res_smul inf_le_left a xm.1)
            ((congrArg (ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀))
              (Or.res_smul inf_le_left a xm.2)).trans
              (hψ₀_Γlin (inf_le_right.trans hW₀U₀) _ _))).trans
            (smul_sub ((V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom a)
              (G.res inf_le_left xm.1)
              (ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀) (Or.res inf_le_left xm.2))).symm
        naturality := fun {U U'} h => LinearMap.ext fun xm =>
          (congrArg₂ (· - ·)
            ((LinearMap.congr_fun (G.res_comp inf_le_left h).symm xm.1).trans
              (LinearMap.congr_fun (G.res_comp (inf_le_inf_right W₀ h) inf_le_left) xm.1))
            ((congrArg (ψ₀ (U ⊓ W₀) (inf_le_right.trans hW₀U₀))
              ((LinearMap.congr_fun (Or.res_comp inf_le_left h).symm xm.2).trans
                (LinearMap.congr_fun
                  (Or.res_comp (inf_le_inf_right W₀ h) inf_le_left) xm.2))).trans
              (hψ₀_nat (inf_le_inf_right W₀ h) (inf_le_right.trans hW₀U₀)
                (Or.res inf_le_left xm.2)).symm)).trans
            (map_sub (G.res (inf_le_inf_right W₀ h)) _ _).symm }
    let P := OModulePresheaf.ker δ
    let ιP := (OModulePresheaf.kerImSES δ).inc
    let α := (G.fstHom Or).comp ιP
    let β := (G.sndHom Or).comp ιP
    have hαβbij : ∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Z₁ = ∅ →
        Function.Bijective (α.app U.1) ∧ Function.Bijective (β.app U.1) := fun U hU => by
      have hrange : Set.range iZ.base = (Z₀ : Set V) :=
        (Scheme.IdealSheafData.range_subschemeι _).trans
          (congrArg SetLike.coe (PivotAux.support_vanishingIdeal' Z₀))
      have hpre_le : iZ ⁻¹ᵁ U.1 ≤ iZ ⁻¹ᵁ (U.1 ⊓ W₀) := fun z hz =>
        ⟨hz, not_not.mp fun hnw => Set.eq_empty_iff_forall_notMem.mp hU (iZ.base z)
          ⟨hz, hrange ▸ Set.mem_range_self z, hnw⟩⟩
      have hGres_bij : Function.Bijective (G.res (inf_le_left : U.1 ⊓ W₀ ≤ U.1)) := by
        change Function.Bijective (H.res _)
        exact ⟨Function.LeftInverse.injective (g := H.res hpre_le) fun a =>
            LinearMap.congr_fun ((H.res_comp hpre_le _).symm.trans (H.res_refl _)) a,
          Function.RightInverse.surjective (g := H.res hpre_le) fun a =>
            LinearMap.congr_fun ((H.res_comp _ hpre_le).symm.trans (H.res_refl _)) a⟩
      have hOrres_bij : Function.Bijective (Or.res (inf_le_left : U.1 ⊓ W₀ ≤ U.1)) := by
        let S := OModulePresheaf.unit (iZ ≫ π)
        have hSbij : Function.Bijective (S.res
            ((Opens.map iZ.base).monotone (inf_le_left : U.1 ⊓ W₀ ≤ U.1))) :=
          ⟨Function.LeftInverse.injective (g := S.res hpre_le) fun a =>
              LinearMap.congr_fun ((S.res_comp hpre_le _).symm.trans (S.res_refl _)) a,
            Function.RightInverse.surjective (g := S.res hpre_le) fun a =>
              LinearMap.congr_fun ((S.res_comp _ hpre_le).symm.trans (S.res_refl _)) a⟩
        exact ⟨fun a b hab => funext fun i => hSbij.1 (congrFun hab i),
          fun c => ⟨fun i => (hSbij.2 (c i)).choose, funext fun i => (hSbij.2 (c i)).choose_spec⟩⟩
      have hψ₀_bij : Function.Bijective (ψ₀ (U.1 ⊓ W₀) (inf_le_right.trans hW₀U₀)) :=
        (funext (hψ₀_apply (W := U.1 ⊓ W₀) (inf_le_right.trans hW₀U₀)) :
            ⇑(ψ₀ (U.1 ⊓ W₀) (inf_le_right.trans hW₀U₀)) = _).symm ▸
          hψbij (U.1 ⊓ W₀) inf_le_right (Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated
            π U.2 (U₀.2.basicOpen f))
      have hψOr_bij := hψ₀_bij.comp hOrres_bij
      have hδeq : ∀ (p : P.obj U.1), G.res inf_le_left p.1.1
          = ψ₀ (U.1 ⊓ W₀) (inf_le_right.trans hW₀U₀) (Or.res inf_le_left p.1.2) := fun p =>
        sub_eq_zero.mp (LinearMap.mem_ker.mp p.2)
      refine ⟨⟨fun p₁ p₂ hp => Subtype.ext (Prod.ext hp (hψOr_bij.1
          ((hδeq p₁).symm.trans ((congrArg (G.res inf_le_left) (show p₁.1.1 = p₂.1.1 from hp)).trans
            (hδeq p₂))))), fun x =>
          let ⟨m, hm⟩ := hψOr_bij.2 (G.res inf_le_left x)
          ⟨⟨(x, m), LinearMap.mem_ker.mpr (sub_eq_zero.mpr hm.symm)⟩, rfl⟩⟩,
        ⟨fun p₁ p₂ hp => Subtype.ext (Prod.ext (hGres_bij.1
          ((hδeq p₁).trans ((congrArg _ (congrArg (Or.res inf_le_left)
            (show p₁.1.2 = p₂.1.2 from hp))).trans (hδeq p₂).symm))) hp), fun m =>
          let ⟨x, hx⟩ := hGres_bij.2 (ψ₀ _ (inf_le_right.trans hW₀U₀) (Or.res inf_le_left m))
          ⟨⟨(x, m), LinearMap.mem_ker.mpr (sub_eq_zero.mpr hx)⟩, rfl⟩⟩⟩
    have haff : ∀ U : V.affineOpens, IsAffineOpen (U.1 ⊓ W₀) := fun U =>
      Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π U.2 (U₀.2.basicOpen f)
    exact ⟨r, Z₁, hZ₁_lt, P,
      isCoherent_ker δ (isCoherent_prod hc
        (isCoherent_pow r hOc)),
      isQuasicoherent_ker δ (isQuasicoherent_prod hq
        (isQuasicoherent_pow r hOq)) (isQuasicoherent_restrOpen W₀ haff hq),
      α, β, fun U hU => (hαβbij U hU).1, fun U hU => (hαβbij U hU).2⟩
  have hOr : (O.pow r).CechFinite K :=
    PivotAux.cechFinite_pow K r hO
  have hOrc : (O.pow r).IsCoherent :=
    isCoherent_pow r hOc
  have hOrq : (O.pow r).IsQuasicoherent :=
    isQuasicoherent_pow r hOq
  have hflk : ∀ {F' G' : OModulePresheaf π} (φ : OModulePresheaf.Hom F' G')
      (_ : F'.IsCoherent) (_ : F'.IsQuasicoherent)
      (_ : G'.IsCoherent) (_ : G'.IsQuasicoherent)
      (_ : ∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Z₁ = ∅ →
        Function.Bijective (φ.app U.1)),
      (OModulePresheaf.ker φ).CechFinite K ∧
        (OModulePresheaf.coker φ).CechFinite K := by
    intro F' G' φ hF'c hF'q hG'c hG'q hbij
    exact ⟨ih Z₁ hZ₁_lt _ (isCoherent_ker φ hF'c)
        (isQuasicoherent_ker φ hF'q hG'q)
        (fun U hU => ⟨fun a b => Subtype.ext ((hbij U hU).1 (a.2.trans b.2.symm))⟩),
      ih Z₁ hZ₁_lt _ (isCoherent_coker φ hG'c)
        (isQuasicoherent_coker φ hG'q hF'q)
        (fun U hU => Submodule.Quotient.subsingleton_iff.mpr
          (LinearMap.range_eq_top.mpr (hbij U hU).2))⟩
  obtain ⟨hkβ, hcβ⟩ := hflk β hPc hPq hOrc hOrq hβbij
  have himβ : (OModulePresheaf.im β).CechFinite K :=
    OModulePresheaf.cechFinite_of_affSES_left (OModulePresheaf.imCokerSES β).toAffSES K hOr hcβ
  have hP : P.CechFinite K :=
    OModulePresheaf.cechFinite_of_affSES_mid (OModulePresheaf.kerImSES β).toAffSES K hkβ himβ
  obtain ⟨hkα, hcα⟩ := hflk α hPc hPq hc hq hαbij
  have himα : (OModulePresheaf.im α).CechFinite K :=
    OModulePresheaf.cechFinite_of_affSES_right (OModulePresheaf.kerImSES α).toAffSES K hkα hP
  exact OModulePresheaf.cechFinite_of_affSES_mid (OModulePresheaf.imCokerSES α).toAffSES K himα hcα
end
end ProofImplementation

end Src_DotTwoNeronPort225

section Src_DotTwoNeronPort261

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf.Leray
namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_nonempty_E2I_equiv

universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace Leray

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')


def ker_dV_equiv (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    LinearMap.ker (((LerayDblCpx p πZ K K')).dV a b) ≃ₗ[R] ∀ σ : K.Idx a, LinearMap.ker (relAltd p πZ K' (K.inter σ) b) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun x σ => ⟨biC_uncurry p πZ K K' a b x.1 σ, by
      rw [LinearMap.mem_ker, ← dV_uncurry p πZ K K' a b x.1 σ]
      have hx : ((LerayDblCpx p πZ K K')).dV a b x.1 = 0 := LinearMap.mem_ker.mp x.2
      exact congrFun (congrArg (biC_uncurry p πZ K K' a (b + 1)) hx) σ ▸
        congrFun (map_zero (biC_uncurry p πZ K K' a (b + 1))) σ⟩
    invFun := fun y => ⟨(biC_uncurry p πZ K K' a b).symm (fun σ => (y σ).1), by
      refine LinearMap.mem_ker.mpr ((biC_uncurry p πZ K K' a (b + 1)).injective (funext fun σ =>
        ?_))
      have h := dV_uncurry p πZ K K' a b ((biC_uncurry p πZ K K' a b).symm (fun σ' => (y σ').1)) σ
      rw [(biC_uncurry p πZ K K' a b).apply_symm_apply] at h
      exact (h.trans (LinearMap.mem_ker.mp (y σ).2)).trans
        (congrFun (map_zero (biC_uncurry p πZ K K' a (b + 1))) σ).symm⟩
    map_add' := fun x y => by funext σ; rfl
    map_smul' := fun r x => by funext σ; rfl
    left_inv := fun x => Subtype.ext ((biC_uncurry p πZ K K' a b).symm_apply_apply x.1)
    right_inv := fun y => funext fun σ => Subtype.ext (congrFun ((biC_uncurry p πZ K K' a
      b).apply_symm_apply _) σ) }

theorem ker_dV_equiv_apply_coe (a b : ℕ) (z : LinearMap.ker (((LerayDblCpx p πZ K K')).dV a b)) (σ : K.Idx a) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (ker_dV_equiv p πZ K K' a b z σ).1 = biC_uncurry p πZ K K' a b z.1 σ := rfl

theorem colB_eq_pi (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (DoubleComplex.colB ((LerayDblCpx p πZ K K')) a b).map (ker_dV_equiv p πZ K K' a b).toLinearMap
      = Submodule.pi Set.univ (fun σ => relAltHB p πZ K' (K.inter σ) b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  rcases b with _ | b'
  · refine (Submodule.map_bot _).trans (Eq.symm ((Submodule.eq_bot_iff _).mpr fun y hy => ?_))
    exact funext fun σ => (Submodule.mem_bot R).mp (hy σ (Set.mem_univ σ))
  · ext y
    simp only [Submodule.mem_map, DoubleComplex.colB, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, true_implies, relAltHB,
        LinearEquiv.coe_toLinearMap]
    have hptw : ∀ (z : LinearMap.ker (((LerayDblCpx p πZ K K')).dV a (b' + 1))), ker_dV_equiv p πZ K K' a (b' + 1) z = y →
        ∀ σ, biC_uncurry p πZ K K' a (b' + 1) z.1 σ = (y σ).1 :=
      fun z hzy σ => (ker_dV_equiv_apply_coe p πZ K K' a (b' + 1) z σ).symm.trans (congrArg (fun f
        => (f σ).1) hzy)
    constructor
    · rintro ⟨z, ⟨w, hw⟩, hzy⟩ σ
      refine ⟨biC_uncurry p πZ K K' a b' w σ, ?_⟩
      have h := dV_uncurry p πZ K K' a b' w σ
      exact h.symm.trans (hw ▸ hptw z hzy σ)
    · intro hy
      refine ⟨(ker_dV_equiv p πZ K K' a (b' + 1)).symm y, ?_, (ker_dV_equiv p πZ K K' a (b' +
        1)).apply_symm_apply y⟩
      choose v hv using hy
      refine ⟨(biC_uncurry p πZ K K' a b').symm v,
        (biC_uncurry p πZ K K' a (b' + 1)).injective (funext fun σ => ?_)⟩
      have h := dV_uncurry p πZ K K' a b' ((biC_uncurry p πZ K K' a b').symm v) σ
      rw [(biC_uncurry p πZ K K' a b').apply_symm_apply] at h
      exact (h.trans (hv σ)).trans (hptw _ ((ker_dV_equiv p πZ K K' a (b' + 1)).apply_symm_apply
        y) σ).symm

def colH_iso (a b : ℕ) :
    DoubleComplex.colH ((LerayDblCpx p πZ K K')) a b ≃ₗ[R] (relHPresheaf p πZ K' b).cochain K a :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  (Submodule.Quotient.equiv _ _ (ker_dV_equiv p πZ K K' a b) (colB_eq_pi p πZ K K' a b)).trans
    (Submodule.quotientPi (fun σ => relAltHB p πZ K' (K.inter σ) b))

theorem colH_iso_mk (a b : ℕ) (x : LinearMap.ker (((LerayDblCpx p πZ K K')).dV a b)) (σ : K.Idx a) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    colH_iso p πZ K K' a b (Submodule.Quotient.mk x) σ = Submodule.Quotient.mk (ker_dV_equiv p πZ
      K K' a b x σ) :=
  rfl

theorem colH_iso_intertwine (a b : ℕ) :
    (colH_iso p πZ K K' (a + 1) b).toLinearMap ∘ₗ DoubleComplex.colHdH ((LerayDblCpx p πZ K K')) a b
      = (relHPresheaf p πZ K' b).d K a ∘ₗ (colH_iso p πZ K K' a b).toLinearMap := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine LinearMap.ext fun z => z.inductionOn' fun x => funext fun σ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, OModulePresheaf.d_apply]
  refine (congrArg (Submodule.mkQ (relAltHB p πZ K' (K.inter σ) b))
      (Subtype.ext (a2 := (∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        relResKer p πZ K' (K.inter_le_inter_face σ j) b (ker_dV_equiv p πZ K K' a b x (K.face σ
          j))))
        (funext fun τ => ?_))).trans ?_
  · simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact (dH_apply' p πZ K K' a b x.1 (σ, τ)).trans (Finset.sum_congr rfl fun j _ => rfl)
  · exact (map_sum (Submodule.mkQ _) _ Finset.univ).trans
      (Finset.sum_congr rfl fun j _ => map_zsmul (Submodule.mkQ _) _ _)

def ker_colHdH_equiv (a b : ℕ) :
    LinearMap.ker (DoubleComplex.colHdH ((LerayDblCpx p πZ K K')) a b) ≃ₗ[R] LinearMap.ker ((relHPresheaf p πZ K' b).d K
      a) :=
  have hI : ∀ x, colH_iso p πZ K K' (a + 1) b (DoubleComplex.colHdH ((LerayDblCpx p πZ K K')) a b x)
      = (relHPresheaf p πZ K' b).d K a (colH_iso p πZ K K' a b x) :=
    fun x => LinearMap.congr_fun (colH_iso_intertwine p πZ K K' a b) x
  LinearEquiv.ofLinearMap
    ((colH_iso p πZ K K' a b).toLinearMap.restrict fun x hx =>
      LinearMap.mem_ker.mpr <| (hI x).symm.trans <| (congrArg _ (LinearMap.mem_ker.mp hx)).trans
        ((colH_iso p πZ K K' (a + 1) b).map_zero))
    ((colH_iso p πZ K K' a b).symm.toLinearMap.restrict fun y hy =>
      LinearMap.mem_ker.mpr <| (colH_iso p πZ K K' (a + 1) b).injective <|
        (hI ((colH_iso p πZ K K' a b).symm y)).trans <|
          (congrArg _ (LinearEquiv.apply_symm_apply _ y)).trans ((LinearMap.mem_ker.mp hy).trans
            (colH_iso p πZ K K' (a + 1) b).map_zero.symm))
    (LinearMap.ext fun y => Subtype.ext ((colH_iso p πZ K K' a b).apply_symm_apply y.1))
    (LinearMap.ext fun x => Subtype.ext ((colH_iso p πZ K K' a b).symm_apply_apply x.1))

theorem ker_colHdH_equiv_apply_coe (a b : ℕ) (x : LinearMap.ker (DoubleComplex.colHdH ((LerayDblCpx p πZ K K')) a b)) :
    (ker_colHdH_equiv p πZ K K' a b x).1 = colH_iso p πZ K K' a b x.1 := rfl

def E2I_zero_equiv (b : ℕ) : DoubleComplex.E₂I ((LerayDblCpx p πZ K K')) 0 b ≃ₗ[R] (relHPresheaf p πZ K' b).H0 K :=
  (Submodule.quotEquivOfEqBot _ rfl).trans (ker_colHdH_equiv p πZ K K' 0 b)

theorem E2IB_map_eq (a b : ℕ) :
    (DoubleComplex.E₂IB ((LerayDblCpx p πZ K K')) (a + 1) b).map (ker_colHdH_equiv p πZ K K' (a + 1) b).toLinearMap
      = (LinearMap.range ((relHPresheaf p πZ K' b).d K a)).comap
          (LinearMap.ker ((relHPresheaf p πZ K' b).d K (a + 1))).subtype := by
  have hI : ∀ a' x, colH_iso p πZ K K' (a' + 1) b (DoubleComplex.colHdH ((LerayDblCpx p πZ K K')) a' b x)
      = (relHPresheaf p πZ K' b).d K a' (colH_iso p πZ K K' a' b x) :=
    fun a' x => LinearMap.congr_fun (colH_iso_intertwine p πZ K K' a' b) x
  ext g
  simp only [Submodule.mem_map, DoubleComplex.E₂IB, Submodule.mem_comap, Submodule.coe_subtype,
    LinearMap.mem_range,
    LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨z, ⟨y, hy⟩, rfl⟩
    refine ⟨colH_iso p πZ K K' a b y, ?_⟩
    rw [ker_colHdH_equiv_apply_coe, ← hI a y, hy]
  · rintro ⟨c, hc⟩
    refine ⟨⟨DoubleComplex.colHdH ((LerayDblCpx p πZ K K')) a b ((colH_iso p πZ K K' a b).symm c), LinearMap.mem_ker.mpr
      ?_⟩, ?_, ?_⟩
    · apply (colH_iso p πZ K K' (a + 2) b).injective
      rw [hI (a + 1), hI a, LinearEquiv.apply_symm_apply, LinearEquiv.map_zero, hc]
      exact LinearMap.mem_ker.mp g.2
    · exact ⟨(colH_iso p πZ K K' a b).symm c, rfl⟩
    · apply Subtype.ext
      rw [ker_colHdH_equiv_apply_coe]
      change colH_iso p πZ K K' (a + 1) b (DoubleComplex.colHdH ((LerayDblCpx p πZ K K')) a b ((colH_iso p πZ K K' a
        b).symm c)) = g.1
      rw [hI a, LinearEquiv.apply_symm_apply, hc]

def E2I_succ_equiv (a b : ℕ) : DoubleComplex.E₂I ((LerayDblCpx p πZ K K')) (a + 1) b ≃ₗ[R] (relHPresheaf p πZ K'
    b).HSucc K a :=
  Submodule.Quotient.equiv _ _ (ker_colHdH_equiv p πZ K K' (a + 1) b) (E2IB_map_eq p πZ K K' a b)

end AlgebraicGeometry.OModulePresheaf.Leray

end

end AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_nonempty_E2I_equiv
end ProofImplementation

universe u
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_nonempty_E2I_equiv CategoryTheory AlgebraicGeometry TopologicalSpace Opposite in
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry.OModulePresheaf.Leray
  OModulePresheaf_Leray_nonempty_E2I_equiv.AlgebraicGeometry.OModulePresheaf.Leray in
theorem AlgebraicGeometry.OModulePresheaf.Leray.nonempty_E2I_equiv
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover) :
    (∀ b : ℕ, Nonempty (DoubleComplex.E₂I (OModulePresheaf.Leray.LerayDblCpx p πZ K K') 0 b
        ≃ₗ[R] (OModulePresheaf.Leray.relHPresheaf p πZ K' b).H0 K)) ∧
      ∀ a b : ℕ, Nonempty (DoubleComplex.E₂I (OModulePresheaf.Leray.LerayDblCpx p πZ K K') (a + 1) b
        ≃ₗ[R] (OModulePresheaf.Leray.relHPresheaf p πZ K' b).HSucc K a) :=
  ⟨fun b => ⟨E2I_zero_equiv p πZ K K' b⟩, fun a b => ⟨E2I_succ_equiv p πZ K K' a b⟩⟩

end Src_DotTwoNeronPort261

section Src_DotTwoNeronPort264

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf.Leray
namespace AlgebraicCurves.Cohomology.Sheaves.Proofs
namespace OModulePresheaf_Leray_isCoherent_relHPresheaf_chow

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

theorem lift_isClosedImm [IsSeparated πZ] :
    IsClosedImmersion (Limits.pullback.lift D.ιN D.p D.hoverN) := by
  have hbase : MorphismProperty.IsStableUnderBaseChange
      (fun {X Y : Scheme.{u}} (f : X ⟶ Y) => IsSeparated f) :=
    IsSeparated.isStableUnderBaseChange
  have : IsSeparated (Limits.pullback.fst (ProjSpace.π R D.Nd) πZ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun {X Y : Scheme.{u}} (f : X ⟶ Y) => IsSeparated f)
      (IsPullback.of_hasPullback (ProjSpace.π R D.Nd) πZ).flip inferInstance
  have : IsClosedImmersion (Limits.pullback.lift D.ιN D.p D.hoverN
      ≫ Limits.pullback.fst (ProjSpace.π R D.Nd) πZ) := by
    rw [Limits.pullback.lift_fst]; exact D.hιN_closed
  exact IsClosedImmersion.of_comp _ (Limits.pullback.fst (ProjSpace.π R D.Nd) πZ)

theorem finite_relHPresheaf_obj_chow [IsNoetherianRing R] [IsProper πZ]
    {W : Z.Opens} (hW : IsAffineOpen W) (b : ℕ) :
    Module.Finite Γ(Z, W) ((relHPresheaf D.p πZ
      (ProjSpace.stdCoverPullback D.ιN) b).obj W) := by
  have : IsSeparated (D.p ≫ πZ) := inferInstance
  have := lift_isClosedImm πZ D
  let : Algebra R Γ(Z, W) := Scheme.TwoAffineOpenCover.algebraOfHom πZ W
  have : IsNoetherian Z := isNoeth_of_proper πZ
  have hNoeth : IsNoetherianRing Γ(Z, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  set K' := ProjSpace.stdCoverPullback D.ιN
  set pW : D.V'.Opens := (Opens.map D.p.base).obj W
  suffices key : Module.Finite Γ(Z, W) (relAltH D.p πZ K' W b) by exact key
  have hsq : (pW.ι ≫ D.ιN) ≫ ProjSpace.π R D.Nd
      = ((D.p ∣_ W) ≫ hW.isoSpec.hom)
        ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, W))) := by
    rw [Category.assoc, D.hoverN, Category.assoc,
      show hW.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, W))) = W.ι ≫ πZ from by
        rw [specMap_algebraMap_eq_fromSpec_comp πZ hW,
            ← hW.isoSpec_inv_ι, ← Category.assoc, hW.isoSpec.hom_inv_id_assoc],
      ← Category.assoc, ← morphismRestrict_ι D.p W, Category.assoc]
  let ιW := (ProjSpace.isPullback_map R Γ(Z, W) D.Nd).lift _ _ hsq
  have hιW_fst := (ProjSpace.isPullback_map R Γ(Z, W) D.Nd).lift_fst _ _ hsq
  have hιW_snd := (ProjSpace.isPullback_map R Γ(Z, W) D.Nd).lift_snd _ _ hsq
  have hιW_cl : IsClosedImmersion ιW := by
    have : IsProper (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd) := hιW_snd ▸ inferInstance
    have hprop : IsProper ιW := IsProper.of_comp ιW (ProjSpace.π Γ(Z, W) D.Nd)
    have : Mono (pW.ι ≫ D.ιN) := mono_comp _ _
    have hmono : Mono ιW := mono_of_mono_fac hιW_fst
    exact (IsClosedImmersion.iff_isProper_and_mono ιW).mpr ⟨hprop, hmono⟩
  have hiva := @OModulePresheaf.cechFinite_unit_of_isClosedImmersion_proj Γ(Z, W) _ hNoeth D.Nd _
    ιW hιW_cl
  have hopen : ∀ {q} (τ : K'.Idx q),
      pW.ι ''ᵁ (ProjSpace.stdCoverPullback ιW).inter τ
        = K'.inter τ ⊓ (Opens.map D.p.base).obj W := fun τ => by
    have hchart : ∀ j, (ProjSpace.stdCoverPullback ιW).U j = pW.ι ⁻¹ᵁ K'.U j := fun j => by
      change ιW ⁻¹ᵁ (ProjSpace.stdCover Γ(Z, W) D.Nd).U j
        = pW.ι ⁻¹ᵁ (D.ιN ⁻¹ᵁ (ProjSpace.stdCover R D.Nd).U j)
      rw [← Scheme.Hom.comp_preimage, ← hιW_fst, Scheme.Hom.comp_preimage,
        show (ProjSpace.stdCover R D.Nd).U j
          = AlgebraicGeometry.Proj.basicOpen _ (MvPolynomial.X j.down) from rfl,
        ProjSpace.map_preimage_basicOpen_X R Γ(Z, W) D.Nd j.down]
      rfl
    rw [show (ProjSpace.stdCoverPullback ιW).inter τ
          = pW.ι ⁻¹ᵁ K'.inter τ from
        (iInf_congr fun j => hchart (τ.1 j)).trans (map_iInf_fin pW.ι _).symm,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  let instMR : ∀ O : (pW : Scheme.{u}).Opens, Module Γ(Z, W) Γ((pW : Scheme.{u}), O) :=
    fun O => (OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).module O
  have hact : ∀ (O : (pW : Scheme.{u}).Opens),
      (Scheme.ΓSpecIso (CommRingCat.of Γ(Z, W))).inv
          ≫ (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd).app ⊤
          ≫ (pW : Scheme.{u}).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
        = D.p.appLE W (pW.ι ''ᵁ O) (Scheme.Opens.ι_image_le _ _) := fun O => by
    rw [show (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd).app ⊤
          ≫ (pW : Scheme.{u}).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
        = hW.isoSpec.hom.appTop ≫ (D.p ∣_ W).appLE ⊤ O le_top from
        hιW_snd ▸ Scheme.Hom.comp_appLE _ _ ⊤ O le_top,
      IsAffineOpen.isoSpec_hom_appTop,
      show (Scheme.ΓSpecIso (CommRingCat.of Γ(Z, W))).inv = (Scheme.ΓSpecIso Γ(Z, W)).inv
        from rfl,
      Category.assoc (obj := CommRingCat), Iso.inv_hom_id_assoc]
    erw [morphismRestrict_appLE, Scheme.Opens.topIso_inv]
    erw [Scheme.Hom.map_appLE]
  let φC : ∀ q, (OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).cochain
        (ProjSpace.stdCoverPullback ιW) q
      ≃ₗ[Γ(Z, W)] relAltC D.p πZ K' W q := fun q =>
    { toFun := fun f τ => (D.V'.presheaf.map (homOfLE (hopen τ).ge).op).hom (f τ)
      invFun := fun g τ => (D.V'.presheaf.map (homOfLE (hopen τ).le).op).hom (g τ)
      left_inv := fun f => funext fun τ =>
        (res_res' _ _ _).trans (res_refl' _ _)
      right_inv := fun g => funext fun τ =>
        (res_res' _ _ _).trans (res_refl' _ _)
      map_add' := fun _ _ => funext fun τ => map_add _ _ _
      map_smul' := fun r f => funext fun τ => by
        have hstep : ∀ (x : Γ(D.V', pW.ι ''ᵁ
            (ProjSpace.stdCoverPullback ιW).inter τ)),
            (D.V'.presheaf.map (homOfLE (hopen τ).ge).op).hom
                ((D.p.appLE W _ (Scheme.Opens.ι_image_le _ _)).hom r * x)
              = (D.p.appLE W (K'.inter τ ⊓ (Opens.map D.p.base).obj W)
                  inf_le_right).hom r
                * (D.V'.presheaf.map (homOfLE (hopen τ).ge).op).hom x := fun x => by
          rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
        refine (congrArg _ (?_ : (r • f) τ = _)).trans (hstep (f τ))
        exact congrArg₂ (α := Γ(D.V', _)) (· * ·)
          (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hact _)) r) rfl }
  have hcomm : ∀ q f, φC (q + 1)
        ((OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).d
          (ProjSpace.stdCoverPullback ιW) q f)
      = relAltd D.p πZ K' W q (φC q f) := fun q f => funext fun τ => by
    change (D.V'.presheaf.map (homOfLE (hopen τ).ge).op).hom
        ((OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).d (ProjSpace.stdCoverPullback ιW)
          q f τ)
      = relAltd D.p πZ K' W q (φC q f) τ
    erw [OModulePresheaf.d_apply, relAltd_apply']
    refine (map_sum ((D.V'.presheaf.map (homOfLE (hopen τ).ge).op).hom : _ →+* _) _ _).trans
      (Finset.sum_congr rfl fun j _ => (map_zsmul
          ((D.V'.presheaf.map (homOfLE (hopen τ).ge).op).hom : _ →+* _) _ _).trans
        (congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·) ?_))
    exact (res_res' (V := D.V') (hopen τ).ge _
        (f (K'.face τ j))).trans
      (res_res' (V := D.V') (inf_le_inf_right _ (K'.inter_le_inter_face τ j))
        (hopen (K'.face τ j)).ge (f (K'.face τ j))).symm
  let Φker : ∀ q, ↥(LinearMap.ker ((OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).d
        (ProjSpace.stdCoverPullback ιW) q))
      →ₗ[Γ(Z, W)] relAltH D.p πZ K' W q := fun q =>
    { toFun := fun x => Submodule.Quotient.mk ⟨φC q x.1, LinearMap.mem_ker.mpr
        ((hcomm q x.1).symm.trans ((congrArg _ (LinearMap.mem_ker.mp x.2)).trans (map_zero _)))⟩
      map_add' := fun _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _))
      map_smul' := fun a x => congrArg Submodule.Quotient.mk
        (Subtype.ext ((φC q).map_smul a x.1)) }
  have hΦsurj : ∀ q, Function.Surjective (Φker q) := fun q z => z.inductionOn' fun y =>
    ⟨⟨(φC q).symm y.1, LinearMap.mem_ker.mpr ((φC (q + 1)).injective
        ((hcomm q _).trans ((congrArg _ ((φC q).apply_symm_apply y.1)).trans
          ((LinearMap.mem_ker.mp y.2).trans (map_zero _).symm))))⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext ((φC q).apply_symm_apply y.1))⟩
  rcases b with _ | b'
  · have := hiva.1; exact Module.Finite.of_surjective (Φker 0) (hΦsurj 0)
  · have hfinite : Module.Finite Γ(Z, W)
        ((OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).HSucc
          (ProjSpace.stdCoverPullback ιW) b') := hiva.2 b'
    let B : Submodule Γ(Z, W)
        (LinearMap.ker ((OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).d
          (ProjSpace.stdCoverPullback ιW) (b' + 1))) :=
      (LinearMap.range ((OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).d
        (ProjSpace.stdCoverPullback ιW) b')).comap
        (LinearMap.ker ((OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).d
          (ProjSpace.stdCoverPullback ιW) (b' + 1))).subtype
    have hB : B ≤ LinearMap.ker (Φker (b' + 1)) := by
      intro x hxB
      obtain ⟨y, hy⟩ :
          ∃ y : (OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).cochain
              (ProjSpace.stdCoverPullback ιW) b',
            (OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).d
              (ProjSpace.stdCoverPullback ιW) b' y = x.1 := hxB
      apply LinearMap.mem_ker.mpr
      apply (Submodule.Quotient.mk_eq_zero (relAltHB D.p πZ K' W (b' + 1))).mpr
      exact ⟨φC b' y, (hcomm b' y).symm.trans (congrArg (φC (b' + 1)) hy)⟩
    let ΦH : (OModulePresheaf.unit (ιW ≫ ProjSpace.π Γ(Z, W) D.Nd)).HSucc
        (ProjSpace.stdCoverPullback ιW) b' →ₗ[Γ(Z, W)] relAltH D.p πZ K' W (b' + 1) :=
      B.liftQ (Φker (b' + 1)) hB
    apply Module.Finite.of_surjective ΦH
    apply (LinearMap.range_eq_top (f := ΦH)).mp
    exact (Submodule.range_liftQ B (Φker (b' + 1)) hB).trans
      (LinearMap.range_eq_top_of_surjective (Φker (b' + 1)) (hΦsurj (b' + 1)))

theorem isCoherent_relHPresheaf_chow' [IsNoetherianRing R] [IsProper πZ] (b : ℕ) :
    (relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) b).IsCoherent :=
  fun W => finite_relHPresheaf_obj_chow πZ D W.2 b

end RelHPresheafChow

end AlgebraicGeometry.OModulePresheaf.Leray

private noncomputable local instance s5GradedAlgebra2 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)
end
end OModulePresheaf_Leray_isCoherent_relHPresheaf_chow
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
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_isCoherent_relHPresheaf_chow
universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open CategoryTheory.Limits

private noncomputable local instance s5GradedAlgebra2_r3 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)
theorem AlgebraicGeometry.OModulePresheaf.Leray.isCoherent_relHPresheaf_chow {R : Type u}
    [CommRing R] [IsNoetherianRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsProper πZ] (D : ChowDatumProj πZ) (b : ℕ) :
    (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) b).IsCoherent :=
  AlgebraicGeometry.OModulePresheaf.Leray.isCoherent_relHPresheaf_chow' πZ D b
end

end Src_DotTwoNeronPort264

section Src_DotTwoNeronPort268

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs
namespace OModulePresheaf_Leray_exists_hom_relHPresheaf_zero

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
namespace RelHZero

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

variable (K' : Scheme.OrderedAffineCover V')

theorem idx_zero_ext {σ τ : K'.Idx 0} (h : σ.1 0 = τ.1 0) : σ = τ :=
  Subtype.ext (funext fun j => by rw [Fin.fin_one_eq_zero j]; exact h)

theorem inter_zero (σ : K'.Idx 0) : K'.inter σ = K'.U (σ.1 0) :=
  le_antisymm (K'.inter_le σ 0)
    (show K'.U (σ.1 0) ≤ ⨅ j, K'.U (σ.1 j) from le_iInf fun j => by rw [Fin.fin_one_eq_zero j])

variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) (U : Z.Opens)

theorem relCover_le :
    (⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U
      ≤ ⨆ τ : K'.Idx 0, K'.inter τ ⊓ (Opens.map p.base).obj U := by
  rw [← iSup_inf_eq]
  refine inf_le_inf_right _ (K'.iSup_eq_top.ge.trans (iSup_le fun i => ?_))
  let τ : K'.Idx 0 := ⟨fun _ => i, fun a b hab => absurd hab (
    by rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]; exact lt_irrefl _)⟩
  exact le_iSup_of_le (f := fun τ : K'.Idx 0 => K'.inter τ) τ (inter_zero K' τ).ge

theorem ker_relAltd_zero :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    LinearMap.ker (relAltd p πZ K' U 0) = LinearMap.range (relAug p πZ K' U) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine le_antisymm (fun z hz => ?_) (fun _ ⟨w, hw⟩ => hw ▸ ?_)
  · have hkey : ∀ (σ σ' : K'.Idx 0), σ' = σ → ∀ {O : V'.Opens}
        (hσ : O ≤ K'.inter σ ⊓ (Opens.map p.base).obj U)
        (hσ' : O ≤ K'.inter σ' ⊓ (Opens.map p.base).obj U),
        (V'.presheaf.map (homOfLE hσ').op).hom (z σ')
          = (V'.presheaf.map (homOfLE hσ).op).hom (z σ) := by
      rintro σ _ rfl O hσ hσ'; rfl
    have hcore : ∀ (a b : K'.ι), a < b → ∀ (σ τ : K'.Idx 0),
        σ.1 0 = a → τ.1 0 = b → ∀ {O : V'.Opens}
        (hOσ : O ≤ K'.inter σ ⊓ (Opens.map p.base).obj U)
        (hOτ : O ≤ K'.inter τ ⊓ (Opens.map p.base).obj U),
        O ≤ (K'.U a ⊓ K'.U b) ⊓ (Opens.map p.base).obj U →
        (V'.presheaf.map (homOfLE hOσ).op).hom (z σ)
          = (V'.presheaf.map (homOfLE hOτ).op).hom (z τ) := by
      intro a b hab σ τ hσ hτ O hOσ hOτ hOab
      let ρ : K'.Idx 1 := ⟨![a, b], by
        intro c d hcd
        fin_cases c <;> fin_cases d
        · exact (Nat.lt_irrefl 0 hcd).elim
        · exact hab
        · exact (Nat.not_lt_zero 1 hcd).elim
        · exact (Nat.lt_irrefl 1 hcd).elim⟩
      have h00 : Fin.succAbove (0 : Fin 2) 0 = 1 := by decide
      have h10 : Fin.succAbove (1 : Fin 2) 0 = 0 := by decide
      have hρ0 : K'.face ρ 0 = τ := idx_zero_ext K'
        (show (![a, b] : Fin 2 → K'.ι) (Fin.succAbove 0 0) = τ.1 0 by rw [h00]; exact hτ.symm)
      have hρ1 : K'.face ρ 1 = σ := idx_zero_ext K'
        (show (![a, b] : Fin 2 → K'.ι) (Fin.succAbove 1 0) = σ.1 0 by rw [h10]; exact hσ.symm)
      have hOρ : O ≤ K'.inter ρ ⊓ (Opens.map p.base).obj U :=
        le_inf (hOab.trans (inf_le_left.trans (le_iInf fun j => by
          fin_cases j; exacts [inf_le_left, inf_le_right]))) (hOσ.trans inf_le_right)
      have hk := congrFun (LinearMap.mem_ker.mp hz) ρ
      rw [relAltd_apply', Fin.sum_univ_two, Pi.zero_apply, Fin.val_zero,
        Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg] at hk
      have key := congrArg (V'.presheaf.map (homOfLE hOρ).op).hom (sub_eq_zero.mp hk)
      erw [res_res, res_res,
        hkey τ _ hρ0 hOτ (hOρ.trans (inf_le_inf_right _ (K'.inter_le_inter_face ρ 0))),
        hkey σ _ hρ1 hOσ (hOρ.trans (inf_le_inf_right _ (K'.inter_le_inter_face ρ 1)))]
        at key
      exact key.symm
    have hcompat : TopCat.Presheaf.IsCompatible V'.sheaf.1
        (fun τ => K'.inter τ ⊓ (Opens.map p.base).obj U) z := by
      intro σ τ
      have hOab : (K'.inter σ ⊓ (Opens.map p.base).obj U) ⊓
            (K'.inter τ ⊓ (Opens.map p.base).obj U)
          ≤ (K'.U (σ.1 0) ⊓ K'.U (τ.1 0)) ⊓ (Opens.map p.base).obj U :=
        le_inf (inf_le_inf (inf_le_left.trans (inter_zero K' σ).le)
          (inf_le_left.trans (inter_zero K' τ).le)) (inf_le_left.trans inf_le_right)
      rcases lt_trichotomy (σ.1 0) (τ.1 0) with h | h | h
      · exact hcore _ _ h σ τ rfl rfl inf_le_left inf_le_right hOab
      · exact hkey τ σ (idx_zero_ext K' h) inf_le_right inf_le_left
      · exact (hcore _ _ h τ σ rfl rfl inf_le_right inf_le_left
          (hOab.trans (inf_le_inf_right _ (inf_comm _ _).le))).symm
    obtain ⟨w, hw, -⟩ := V'.sheaf.existsUnique_gluing'
      (fun τ => K'.inter τ ⊓ (Opens.map p.base).obj U)
      ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U)
      (fun τ => homOfLE (inf_le_inf_right _ le_top))
      (relCover_le K' p U) z hcompat
    exact ⟨w, funext hw⟩
  · refine LinearMap.mem_ker.mpr (funext fun ρ => ?_)
    rw [relAltd_apply', Fin.sum_univ_two, Pi.zero_apply, Fin.val_zero,
      Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
    refine add_neg_eq_zero.mpr ?_
    change (V'.presheaf.map _).hom ((V'.presheaf.map _).hom w)
      = (V'.presheaf.map _).hom ((V'.presheaf.map _).hom w)
    erw [res_res, res_res]

theorem relAug_injective :
    Function.Injective (relAug p πZ K' U) := fun w₁ w₂ hw =>
  V'.sheaf.eq_of_locally_eq'
    (fun τ => K'.inter τ ⊓ (Opens.map p.base).obj U)
    ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U)
    (fun _ => homOfLE (inf_le_inf_right _ le_top))
    (relCover_le K' p U) w₁ w₂ fun τ => congrFun hw τ

def toRelH :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (pullOpen p πZ (⊤ : V'.Opens)).obj U →ₗ[R] (relHPresheaf p πZ K' 0).obj U :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  (relAltHB p πZ K' U 0).mkQ ∘ₗ
    ((relAug p πZ K' U).codRestrict _ fun w => (ker_relAltd_zero K' p πZ U).ge ⟨w, rfl⟩)

theorem toRelH_apply (w : (pullOpen p πZ (⊤ : V'.Opens)).obj U) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    toRelH K' p πZ U w
      = Submodule.Quotient.mk ⟨relAug p πZ K' U w, (ker_relAltd_zero K' p πZ U).ge ⟨w, rfl⟩⟩ :=
  rfl

theorem toRelH_bijective : Function.Bijective (toRelH K' p πZ U) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  have hbot : relAltHB p πZ K' U 0 = ⊥ := rfl
  constructor
  · intro w₁ w₂ h
    rw [toRelH_apply, toRelH_apply] at h
    have h' := (Submodule.Quotient.eq (relAltHB p πZ K' U 0)).mp h
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at h'
    exact relAug_injective K' p πZ U (congrArg Subtype.val h')
  · intro z
    induction z using Quotient.inductionOn' with | _ x => ?_
    obtain ⟨w, hw⟩ := (ker_relAltd_zero K' p πZ U).le x.2
    exact ⟨w, congrArg Submodule.Quotient.mk (Subtype.ext hw)⟩

theorem toRelH_smul (a : Γ(Z, U)) (w : (pullOpen p πZ (⊤ : V'.Opens)).obj U) :
    toRelH K' p πZ U (a • w) = a • toRelH K' p πZ U w := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun τ => ?_))
  have hstep : ∀ (x : Γ(V', (⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U)),
      (V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U)
          (le_top : K'.inter τ ≤ ⊤))).op).hom
        ((p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom a * x)
      = (p.appLE U (K'.inter τ ⊓ (Opens.map p.base).obj U) inf_le_right).hom a
          * (V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U)
              (le_top : K'.inter τ ≤ ⊤))).op).hom x := fun x => by
    rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  exact hstep w

theorem toRelH_res {U U' : Z.Opens} (h : U ≤ U') (w : (pullOpen p πZ (⊤ : V'.Opens)).obj U') :
    toRelH K' p πZ U ((pullOpen p πZ (⊤ : V'.Opens)).res h w)
      = (relHPresheaf p πZ K' 0).res h (toRelH K' p πZ U' w) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun τ => ?_))
  change (V'.presheaf.map _).hom ((V'.presheaf.map _).hom w)
    = (V'.presheaf.map _).hom ((V'.presheaf.map _).hom w)
  erw [res_res, res_res]

def relHEquiv :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (relHPresheaf p πZ K' 0).obj U ≃ₗ[R] (pullOpen p πZ (⊤ : V'.Opens)).obj U :=
  (LinearEquiv.ofBijective (toRelH K' p πZ U) (toRelH_bijective K' p πZ U)).symm

theorem toRelH_relHEquiv (z : (relHPresheaf p πZ K' 0).obj U) :
    toRelH K' p πZ U (relHEquiv K' p πZ U z) = z :=
  (LinearEquiv.ofBijective (toRelH K' p πZ U) (toRelH_bijective K' p πZ U)).apply_symm_apply z

theorem relHEquiv_toRelH (w : (pullOpen p πZ (⊤ : V'.Opens)).obj U) :
    relHEquiv K' p πZ U (toRelH K' p πZ U w) = w :=
  (LinearEquiv.ofBijective (toRelH K' p πZ U) (toRelH_bijective K' p πZ U)).symm_apply_apply w

def relHZeroHom :
    OModulePresheaf.Hom (relHPresheaf p πZ K' 0) (pullOpen p πZ (⊤ : V'.Opens)) where
  app U := (relHEquiv K' p πZ U).toLinearMap
  app_smul U a z := by
    obtain ⟨w, rfl⟩ := (toRelH_bijective K' p πZ U).2 z
    change relHEquiv K' p πZ U (a • toRelH K' p πZ U w) = a • relHEquiv K' p πZ U (toRelH K' p πZ
      U w)
    rw [← toRelH_smul, relHEquiv_toRelH, relHEquiv_toRelH]
  naturality {U U'} h := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := (toRelH_bijective K' p πZ U').2 z
    change relHEquiv K' p πZ U ((relHPresheaf p πZ K' 0).res h (toRelH K' p πZ U' w))
      = (pullOpen p πZ (⊤ : V'.Opens)).res h (relHEquiv K' p πZ U' (toRelH K' p πZ U' w))
    rw [← toRelH_res, relHEquiv_toRelH, relHEquiv_toRelH]

theorem relHZeroHom_app (U : Z.Opens) (z : (relHPresheaf p πZ K' 0).obj U) :
    (relHZeroHom K' p πZ).app U z = relHEquiv K' p πZ U z := rfl

theorem relAug_relHZeroHom_mk (U : Z.Opens)
    (x : letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
      ↥(LinearMap.ker (relAltd p πZ K' U 0))) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAug p πZ K' U ((relHZeroHom K' p πZ).app U (Submodule.Quotient.mk x)) = x.1 := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  have hbot : relAltHB p πZ K' U 0 = ⊥ := rfl
  set w := (relHZeroHom K' p πZ).app U (Submodule.Quotient.mk x) with hw
  have h1 : toRelH K' p πZ U w = Submodule.Quotient.mk x := toRelH_relHEquiv K' p πZ U _
  rw [toRelH_apply] at h1
  have h2 := (Submodule.Quotient.eq (relAltHB p πZ K' U 0)).mp h1
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at h2
  exact congrArg Subtype.val h2

end AlgebraicGeometry.OModulePresheaf.Leray.RelHZero

end

end

end OModulePresheaf_Leray_exists_hom_relHPresheaf_zero
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_Leray_exists_hom_relHPresheaf_zero
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry.OModulePresheaf.Leray
  OModulePresheaf_Leray_exists_hom_relHPresheaf_zero.AlgebraicGeometry.OModulePresheaf.Leray in
theorem AlgebraicGeometry.OModulePresheaf.Leray.exists_hom_relHPresheaf_zero
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    (K' : V'.OrderedAffineCover) :
    ∃ φ : OModulePresheaf.Hom (OModulePresheaf.Leray.relHPresheaf p πZ K' 0)
        (OModulePresheaf.Leray.pullOpen p πZ (⊤ : V'.Opens)),
      (∀ U : Z.Opens, Function.Bijective (φ.app U)) ∧
      ∀ (U : Z.Opens) (x : LinearMap.ker (OModulePresheaf.Leray.relAltd p πZ K' U 0)),
        OModulePresheaf.Leray.relAug p πZ K' U (φ.app U (Submodule.Quotient.mk x)) = x.1 :=
  ⟨RelHZero.relHZeroHom K' p πZ, fun U => (RelHZero.relHEquiv K' p πZ U).bijective,
    RelHZero.relAug_relHZeroHom_mk K' p πZ⟩
end
end ProofImplementation

end Src_DotTwoNeronPort268

section Src_DotTwoReducedIdentityPortDraft

open CategoryTheory AlgebraicGeometry NeronModelInfra
open CategoryTheory.Limits hiding pair
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw TopologicalSpace Topology

universe u

section

namespace DotTwoMerel.ReducedIdentityPortDraft

open CategoryTheory
open CategoryTheory.Limits hiding pair
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open TopologicalSpace
open Topology

noncomputable section

namespace ReducedIdentityComponent

open scoped
  AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw.ClosedSubmonoid
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian

section Reduced

open AlgebraicGeometry.Scheme.IdealSheafData

open
  AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw.ClosedSubmonoid
  (redSub redι redLift redLift_ι range_redι)

abbrev Gr (G : Scheme.{u}) : Scheme.{u} := redSub (⊤ : Closeds G)

abbrev ιr (G : Scheme.{u}) : Gr G ⟶ G := redι (⊤ : Closeds G)

theorem range_ιr (G : Scheme.{u}) : Set.range (ιr G) = Set.univ :=
  range_redι (⊤ : Closeds G)

theorem surjective_ιr (G : Scheme.{u}) : Function.Surjective (ιr G) :=
  Set.range_eq_univ.mp (range_ιr G)

theorem isHomeomorph_ιr (G : Scheme.{u}) : IsHomeomorph (ιr G) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(ιr G).isClosedEmbedding.isEmbedding, surjective_ιr G⟩

def liftr {G T : Scheme.{u}} [IsReduced T] (g : T ⟶ G) : T ⟶ Gr G :=
  redLift (⊤ : Closeds G) g (fun _ _ => trivial)

@[simp]
theorem liftr_ι {G T : Scheme.{u}} [IsReduced T] (g : T ⟶ G) : liftr g ≫ ιr G = g :=
  redLift_ι (⊤ : Closeds G) g (fun _ _ => trivial)

@[simp]
theorem liftr_ι_assoc {G T : Scheme.{u}} [IsReduced T] (g : T ⟶ G) {Z : _} (h : _ ⟶ Z) :
    liftr g ≫ ιr G ≫ h = g ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply liftr_ι
  all_goals assumption


end Reduced

section Law

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)

abbrev fr (f : G ⟶ Spec (CommRingCat.of k)) : Gr G ⟶ Spec (CommRingCat.of k) := ιr G ≫ f

def toG {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (fr f)) :
    SchemeHomOver t f :=
  ⟨x.1 ≫ ιr G, by rw [Category.assoc]; exact x.2⟩

@[local simp]
theorem toG_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (fr f)) :
    (toG x).1 = x.1 ≫ ιr G := rfl

theorem toG_eq {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (fr f)) :
    toG x = NeronModelInfra.schemeHomOverComp x (⟨ιr G, rfl⟩ : SchemeHomOver (fr f) f) := rfl

theorem toG_injective {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} :
    Function.Injective (toG (f := f) (T := T) (t := t)) := by
  intro x y h
  exact Subtype.ext ((cancel_mono (ιr G)).mp (congrArg Subtype.val h))

theorem toG_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t (fr f)) :
    toG (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
      GoodReductionJacobian.schemeHomOverComp ψ hψ (toG x) :=
  Subtype.ext (Category.assoc _ _ _)

def liftPt {T : Scheme.{u}} [IsReduced T] {t : T ⟶ Spec (CommRingCat.of k)}
    (y : SchemeHomOver t f) : SchemeHomOver t (fr f) :=
  ⟨liftr y.1, by rw [liftr_ι_assoc]; exact y.2⟩

@[local simp]
theorem toG_liftPt {T : Scheme.{u}} [IsReduced T] {t : T ⟶ Spec (CommRingCat.of k)}
    (y : SchemeHomOver t f) : toG (liftPt y) = y :=
  Subtype.ext (liftr_ι _)

theorem toG_surjective {T : Scheme.{u}} [IsReduced T] {t : T ⟶ Spec (CommRingCat.of k)} :
    Function.Surjective (toG (f := f) (T := T) (t := t)) :=
  fun y => ⟨liftPt y, toG_liftPt y⟩

variable [PerfectField k] [LocallyOfFiniteType f]

theorem geometricallyReduced_fr : GeometricallyReduced (fr f) :=
  AlgebraicGeometry.GeometricallyReduced.of_isReduced_of_perfectField (fr f)

theorem isReduced_pullback_fr : IsReduced (pullback (fr f) (fr f)) := by
  have : GeometricallyReduced (fr f) := geometricallyReduced_fr
  have : IsLocallyNoetherian (Gr G) := LocallyOfFiniteType.isLocallyNoetherian (fr f)
  infer_instance

def M : pullback (fr f) (fr f) ⟶ G :=
  (L.mul (pullback.fst (fr f) (fr f) ≫ fr f)
    ⟨pullback.fst (fr f) (fr f) ≫ ιr G, by simp only [Category.assoc]⟩
    ⟨pullback.snd (fr f) (fr f) ≫ ιr G, by simpa only [Category.assoc] using
      pullback.condition.symm⟩).1

def Mr : pullback (fr f) (fr f) ⟶ Gr G :=
  have : IsReduced (pullback (fr f) (fr f)) := isReduced_pullback_fr
  liftr (M L)

theorem Mr_ι : Mr L ≫ ιr G = M L := by
  have : IsReduced (pullback (fr f) (fr f)) := isReduced_pullback_fr
  exact liftr_ι _

theorem Mr_ι_assoc {Z : _} (h : _ ⟶ Z) :
    Mr L ≫ ιr G ≫ h = M L ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply Mr_ι
  all_goals assumption


def mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (fr f)) :
    SchemeHomOver t (fr f) :=
  ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ Mr L, by
    have h := (L.mul (pullback.fst (fr f) (fr f) ≫ fr f)
      ⟨pullback.fst (fr f) (fr f) ≫ ιr G, by simp only [Category.assoc]⟩
      ⟨pullback.snd (fr f) (fr f) ≫ ιr G, by simpa only [Category.assoc] using
        pullback.condition.symm⟩).2
    rw [Category.assoc, Mr_ι_assoc, M, h, pullback.lift_fst_assoc]
    exact x.2⟩

theorem toG_mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (fr f)) :
    toG (mulPt L t x y) = L.mul t (toG x) (toG y) := by
  apply Subtype.ext
  rw [toG_coe]
  change (pullback.lift x.1 y.1 _ ≫ Mr L) ≫ ιr G = _
  rw [Category.assoc, Mr_ι, M]
  have hψ : pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ pullback.fst (fr f) (fr f) ≫ fr f = t := by
    rw [pullback.lift_fst_assoc]; exact x.2
  have h := L.mul_natural (pullback.fst (fr f) (fr f) ≫ fr f) t
    (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ
    ⟨pullback.fst (fr f) (fr f) ≫ ιr G, by simp only [Category.assoc]⟩
    ⟨pullback.snd (fr f) (fr f) ≫ ιr G, by simpa only [Category.assoc] using
      pullback.condition.symm⟩
  have h1 : GoodReductionJacobian.schemeHomOverComp (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ
      (⟨pullback.fst (fr f) (fr f) ≫ ιr G, by simp only [Category.assoc]⟩ : SchemeHomOver _ f) =
        toG x :=
    Subtype.ext (by
      rw [GoodReductionJacobian.schemeHomOverComp_coe, toG_coe, pullback.lift_fst_assoc])
  have h2 : GoodReductionJacobian.schemeHomOverComp (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ
      (⟨pullback.snd (fr f) (fr f) ≫ ιr G, by simpa only [Category.assoc] using
        pullback.condition.symm⟩ :
        SchemeHomOver _ f) = toG y :=
    Subtype.ext (by
      rw [GoodReductionJacobian.schemeHomOverComp_coe, toG_coe, pullback.lift_snd_assoc])
  rw [h1, h2] at h
  exact congrArg Subtype.val h

def er : Spec (CommRingCat.of k) ⟶ Gr G := liftr (L.one (𝟙 _)).1

omit [PerfectField k] [LocallyOfFiniteType f] in
theorem er_ι : er L ≫ ιr G = (L.one (𝟙 _)).1 := liftr_ι _

omit [PerfectField k] [LocallyOfFiniteType f] in
theorem er_ι_assoc {Z : _} (h : _ ⟶ Z) :
    er L ≫ ιr G ≫ h = (L.one (𝟙 _)).1 ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply er_ι
  all_goals assumption


def onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) : SchemeHomOver t (fr f) :=
  ⟨t ≫ er L, by
    rw [Category.assoc, er_ι_assoc, (L.one (𝟙 _)).2, Category.comp_id]⟩

omit [PerfectField k] [LocallyOfFiniteType f] in
theorem toG_onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    toG (onePt L t) = L.one t := by
  have h := L.one_natural (𝟙 _) t t (Category.comp_id t)
  apply Subtype.ext
  rw [toG_coe]
  change (t ≫ er L) ≫ ιr G = _
  rw [Category.assoc, er_ι, ← h]
  rfl

def jr : Gr G ⟶ Gr G := liftr (L.inv (fr f) ⟨ιr G, rfl⟩).1

omit [PerfectField k] [LocallyOfFiniteType f] in
theorem jr_ι : jr L ≫ ιr G = (L.inv (fr f) ⟨ιr G, rfl⟩).1 := liftr_ι _

omit [PerfectField k] [LocallyOfFiniteType f] in
theorem jr_ι_assoc {Z : _} (h : _ ⟶ Z) :
    jr L ≫ ιr G ≫ h = (L.inv (fr f) ⟨ιr G, rfl⟩).1 ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply jr_ι
  all_goals assumption


def invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (fr f)) :
    SchemeHomOver t (fr f) :=
  ⟨x.1 ≫ jr L, by
    rw [Category.assoc, jr_ι_assoc, (L.inv (fr f) ⟨ιr G, rfl⟩).2]
    exact x.2⟩

omit [PerfectField k] [LocallyOfFiniteType f] in
theorem toG_invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t (fr f)) : toG (invPt L t x) = L.inv t (toG x) := by
  have h := L.inv_natural (fr f) t x.1 x.2 ⟨ιr G, rfl⟩
  have h1 : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (⟨ιr G, rfl⟩ : SchemeHomOver (fr f) f) =
      toG x := Subtype.ext rfl
  rw [h1] at h
  apply Subtype.ext
  rw [toG_coe, ← h]
  change (x.1 ≫ jr L) ≫ ιr G = _
  rw [Category.assoc, jr_ι]
  rfl

def lawr : RelativeGroupLaw k (fr f) where
  mul t x y := mulPt L t x y
  one t := onePt L t
  inv t x := invPt L t x
  mul_assoc t x y z := by
    apply toG_injective
    simp only [toG_mulPt]
    exact L.mul_assoc t _ _ _
  one_mul t x := by
    apply toG_injective
    simp only [toG_mulPt, toG_onePt]
    exact L.one_mul t _
  mul_one t x := by
    apply toG_injective
    simp only [toG_mulPt, toG_onePt]
    exact L.mul_one t _
  inv_mul_cancel t x := by
    apply toG_injective
    simp only [toG_mulPt, toG_invPt, toG_onePt]
    exact L.inv_mul_cancel t _
  mul_natural t t' ψ hψ x y := by
    apply toG_injective
    rw [toG_transition]
    simp only [toG_mulPt]
    rw [L.mul_natural t t' ψ hψ, toG_transition, toG_transition]

theorem toG_lawr_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (fr f)) :
    toG ((lawr L).mul t x y) = L.mul t (toG x) (toG y) :=
  toG_mulPt L t x y

theorem toG_lawr_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    toG ((lawr L).one t) = L.one t :=
  toG_onePt L t

theorem hom_ιr {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (fr f)) :
    NeronModelInfra.schemeHomOverComp ((lawr L).mul t x y) (⟨ιr G, rfl⟩ : SchemeHomOver (fr f) f) =
      L.mul t (NeronModelInfra.schemeHomOverComp x (⟨ιr G, rfl⟩ : SchemeHomOver (fr f) f))
        (NeronModelInfra.schemeHomOverComp y (⟨ιr G, rfl⟩ : SchemeHomOver (fr f) f)) :=
  toG_lawr_mul L t x y

theorem isCommutative_lawr (hc : L.IsCommutative) : (lawr L).IsCommutative := by
  intro T t x y
  apply toG_injective
  rw [toG_lawr_mul, toG_lawr_mul, hc t]

theorem smooth_fr (L : RelativeGroupLaw k f) : Smooth (fr f) :=
  have : GeometricallyReduced (fr f) := geometricallyReduced_fr
  smooth_of_geometricallyReduced_of_locallyOfFiniteType (lawr L)

end Law

section Cast

variable {k : Type u} [Field k]

def castLaw {X : Scheme.{u}} {f₁ f₂ : X ⟶ Spec (CommRingCat.of k)} (e : f₁ = f₂)
    (L : RelativeGroupLaw k f₁) : RelativeGroupLaw k f₂ := e ▸ L

theorem castLaw_mul_val {X : Scheme.{u}} {f₁ f₂ : X ⟶ Spec (CommRingCat.of k)} (e : f₁ = f₂)
    (L : RelativeGroupLaw k f₁) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t f₂) :
    ((castLaw e L).mul t x y).1 =
      (L.mul t ⟨x.1, by rw [e]; exact x.2⟩ ⟨y.1, by rw [e]; exact y.2⟩).1 := by
  subst e
  rfl

theorem isCommutative_castLaw {X : Scheme.{u}} {f₁ f₂ : X ⟶ Spec (CommRingCat.of k)} (e : f₁ = f₂)
    (L : RelativeGroupLaw k f₁) (hc : L.IsCommutative) : (castLaw e L).IsCommutative := by
  subst e
  exact hc

end Cast

section Topo

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

theorem image_connectedComponent_of_isHomeomorph {φ : α → β} (hφ : IsHomeomorph φ) (a : α) :
    φ '' connectedComponent a = connectedComponent (φ a) := by
  have h := (hφ.homeomorph φ).image_connectedComponentIn (s := Set.univ) (x := a) (Set.mem_univ a)
  rw [Set.image_univ, connectedComponentIn_univ] at h
  have hr : Set.range (hφ.homeomorph φ) = Set.univ := (hφ.homeomorph φ).surjective.range_eq
  rw [hr, connectedComponentIn_univ] at h
  exact h

end Topo

end ReducedIdentityComponent

end

end DotTwoMerel.ReducedIdentityPortDraft

namespace DotTwoMerel.ReducedIdentityPortDraft

open DotTwoMerel.ReducedIdentityPortDraft.ReducedIdentityComponent

theorem
    exists_reduced_identity_component
    (k : Type u) [Field k] [PerfectField k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f) :
    ∃ (G₀ : Scheme.{u}) (i : G₀ ⟶ G) (L₀ : RelativeGroupLaw k (i ≫ f)) (n : ℕ),
      IsClosedImmersion i ∧ IrreducibleSpace G₀ ∧ SmoothOfRelativeDimension n (i ≫ f) ∧
      GeometricallyIrreducible (i ≫ f) ∧
      IsOpen (Set.range i) ∧
      Set.range i =
        connectedComponent ((L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)) ∧
      topologicalKrullDim G₀ = n ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (L₀.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) ∧
      (L.IsCommutative → L₀.IsCommutative) ∧
      ∃ S : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f), S.Finite ∧
        ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
          ∃ s ∈ S, ∃ a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f),
            x = L.mul (𝟙 (Spec (CommRingCat.of k))) s
              (NeronModelInfra.schemeHomOverComp a (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) := by
  have : Smooth (fr f) := smooth_fr L
  have : QuasiCompact (fr f) := inferInstance
  obtain ⟨G₀, i₀, L₀, hoi, hci, hirr, hgi, -, hrange, -, hhom, hcomm, S, hSfin, hS⟩ :=
    exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
      k (lawr L)
  have e : i₀ ≫ ιr G ≫ f = (i₀ ≫ ιr G) ≫ f := (Category.assoc _ _ _).symm
  have : Smooth ((i₀ ≫ ιr G) ≫ f) := by rw [Category.assoc]; infer_instance
  obtain ⟨n, hn⟩ := (castLaw e L₀).exists_smoothOfRelativeDimension_of_smooth
  have : Nonempty G₀ := inferInstance
  refine ⟨G₀, i₀ ≫ ιr G, castLaw e L₀, n, inferInstance, hirr, hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc]; exact hgi
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact (isHomeomorph_ιr G).isOpenMap _ i₀.isOpenEmbedding.isOpen_range
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hrange,
      image_connectedComponent_of_isHomeomorph (isHomeomorph_ιr G)]
    congr 1
    have h1 : ((lawr L).one (𝟙 _)).1 ≫ ιr G = (L.one (𝟙 _)).1 :=
      congrArg Subtype.val (toG_lawr_one L (𝟙 _))
    rw [← h1]
    rfl
  · have : SmoothOfRelativeDimension n ((i₀ ≫ ιr G) ≫ f) := hn
    exact le_antisymm
      (AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le ((i₀ ≫ ιr G) ≫ f) n)
      (AlgebraicGeometry.SmoothOfRelativeDimension.le_topologicalKrullDim ((i₀ ≫ ιr G) ≫ f) n)
  · intro T t x y
    apply Subtype.ext
    rw [NeronModelInfra.schemeHomOverComp_coe, castLaw_mul_val]
    set x' : SchemeHomOver t (i₀ ≫ ιr G ≫ f) := ⟨x.1, by rw [e]; exact x.2⟩ with hx'
    set y' : SchemeHomOver t (i₀ ≫ ιr G ≫ f) := ⟨y.1, by rw [e]; exact y.2⟩ with hy'
    have h1 := congrArg Subtype.val (hhom t x' y')
    have h2 := congrArg Subtype.val (hom_ιr L t
      (NeronModelInfra.schemeHomOverComp x' (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ fr f) (fr f)))
      (NeronModelInfra.schemeHomOverComp y' (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ fr f) (fr f))))
    simp only [NeronModelInfra.schemeHomOverComp_coe] at h1 h2
    rw [← Category.assoc, h1, h2]
    congr 2
  · intro hc
    exact isCommutative_castLaw e L₀ (hcomm (isCommutative_lawr L hc))
  · refine ⟨toG '' S, hSfin.image _, fun x => ?_⟩
    obtain ⟨x', hx'⟩ := toG_surjective (f := f) x
    obtain ⟨s, hs, a, ha⟩ := hS x'
    refine ⟨toG s, Set.mem_image_of_mem _ hs, ⟨a.1, by rw [← e]; exact a.2⟩, ?_⟩
    rw [← hx', ha, toG_lawr_mul]
    congr 1

end DotTwoMerel.ReducedIdentityPortDraft
end

end Src_DotTwoReducedIdentityPortDraft

section Src_DotTwoTamePort070

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {f g0 h0 : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hcop : IsCoprime gbar hbar)
    (hf : f.natDegree ≤ d)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  classical
  rcases henselFactorization_exists_bezout_lifts
      (IsLocalRing.residue R) IsLocalRing.residue_surjective
      hcop hg0map hh0map with
    ⟨a, b, hbez⟩
  let S := henselFactorization_twoPolynomialCoeffFinset
    (f - g0 * h0) (a * g0 + b * h0 - 1)
  by_cases hs : S.Nonempty
  · rcases henselFactorization_exists_pi_factor_initial_errors_of_residue_lifts_of_nonempty
      (R := R) (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b)
      (gbar := gbar) (hbar := hbar)
      hfbar hg0map hh0map hbez (by simpa [S] using hs) with
      ⟨π, hπmem, hπcoeff, ⟨f1, hfactor0⟩, ⟨e, hbezFactor⟩⟩
    have hπne : π ≠ 0 :=
      henselFactorization_ne_zero_of_mem_twoPolynomialCoeffFinset hπcoeff
    exact henselFactorization_exists_limit_factorization_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (hbar := hbar) (m := m) (d := d)
      hf hg0map hh0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd
  · have hSempty :
        henselFactorization_twoPolynomialCoeffFinset
          (f - g0 * h0) (a * g0 + b * h0 - 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hs ⟨x, by simpa [S] using hx⟩
    have hzeros :=
      henselFactorization_twoPolynomialCoeffFinset_empty_iff.mp hSempty
    rcases hzeros with ⟨hfactor0, _hbez0⟩
    refine ⟨g0, h0, ?_, hh0deg, ?_, hg0map, hh0map⟩
    · simp [hg0nat]
    · exact sub_eq_zero.mp hfactor0

theorem henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing_principal
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    (hpre : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsPrecomplete (Ideal.span ({π} : Set R)) R)
    (hhaus : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsHausdorff (Ideal.span ({π} : Set R)) R)
    {f g0 h0 : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hcop : IsCoprime gbar hbar)
    (hf : f.natDegree ≤ d)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  classical
  rcases henselFactorization_exists_bezout_lifts
      (IsLocalRing.residue R) IsLocalRing.residue_surjective
      hcop hg0map hh0map with
    ⟨a, b, hbez⟩
  let S := henselFactorization_twoPolynomialCoeffFinset
    (f - g0 * h0) (a * g0 + b * h0 - 1)
  by_cases hs : S.Nonempty
  · rcases henselFactorization_exists_pi_factor_initial_errors_of_residue_lifts_of_nonempty
      (R := R) (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b)
      (gbar := gbar) (hbar := hbar)
      hfbar hg0map hh0map hbez (by simpa [S] using hs) with
      ⟨π, hπmem, hπcoeff, ⟨f1, hfactor0⟩, ⟨e, hbezFactor⟩⟩
    have hπne : π ≠ 0 :=
      henselFactorization_ne_zero_of_mem_twoPolynomialCoeffFinset hπcoeff
    let : IsPrecomplete (Ideal.span ({π} : Set R)) R :=
      hpre π hπne hπmem
    let : IsHausdorff (Ideal.span ({π} : Set R)) R :=
      hhaus π hπne hπmem
    exact henselFactorization_exists_limit_factorization_of_mem_span_principal
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (hbar := hbar) (m := m) (d := d)
      hf hg0map hh0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd
  · have hSempty :
        henselFactorization_twoPolynomialCoeffFinset
          (f - g0 * h0) (a * g0 + b * h0 - 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hs ⟨x, by simpa [S] using hx⟩
    have hzeros :=
      henselFactorization_twoPolynomialCoeffFinset_empty_iff.mp hSempty
    rcases hzeros with ⟨hfactor0, _hbez0⟩
    refine ⟨g0, h0, ?_, hh0deg, ?_, hg0map, hh0map⟩
    · simp [hg0nat]
    · exact sub_eq_zero.mp hfactor0

theorem henselFactorization_exists_degreeControlledLifts_of_residual_factorization
    {R : Type*} [CommRing R] [IsLocalRing R]
    {f : R[X]} {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hprim : f.map (IsLocalRing.residue R) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar) :
    ∃ g0 h0 : R[X],
      g0.map (IsLocalRing.residue R) = gbar ∧
        h0.map (IsLocalRing.residue R) = hbar ∧
          g0.natDegree = gbar.natDegree ∧
            h0.natDegree ≤ f.natDegree - gbar.natDegree ∧
              gbar.natDegree ≤ f.natDegree ∧
                gbar.leadingCoeff ≠ 0 := by
  have hfmap :
      (f.map (IsLocalRing.residue R)).natDegree ≤ f.natDegree :=
    henselFactorization_map_natDegree_le_of_natDegree_le
      (IsLocalRing.residue R) le_rfl
  have hgbar_ne : gbar ≠ 0 := by
    intro hgbar
    apply hprim
    rw [hfbar, hgbar, zero_mul]
  have hhbar_ne : hbar ≠ 0 := by
    intro hhbar
    apply hprim
    rw [hfbar, hhbar, mul_zero]
  have hglead : gbar.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hgbar_ne
  have hprod_degree :
      (gbar * hbar).natDegree ≤ f.natDegree := by
    simpa [hfbar] using hfmap
  have hsum :
      gbar.natDegree + hbar.natDegree ≤ f.natDegree := by
    simpa [Polynomial.natDegree_mul hgbar_ne hhbar_ne] using hprod_degree
  have hmd : gbar.natDegree ≤ f.natDegree :=
    (Nat.le_add_right gbar.natDegree hbar.natDegree).trans hsum
  have hhbar_deg :
      hbar.natDegree ≤ f.natDegree - gbar.natDegree :=
    henselFactorization_residual_right_natDegree_le
      (fbar := f.map (IsLocalRing.residue R))
      (gbar := gbar) (hbar := hbar)
      (m := gbar.natDegree) (d := f.natDegree)
      hfbar hfmap rfl hglead
  rcases henselFactorization_exists_polynomial_lift_natDegree_eq
      (IsLocalRing.residue R) IsLocalRing.residue_surjective gbar with
    ⟨g0, hg0map, hg0nat⟩
  rcases henselFactorization_exists_polynomial_lift_natDegree_eq
      (IsLocalRing.residue R) IsLocalRing.residue_surjective hbar with
    ⟨h0, hh0map, hh0nat⟩
  refine ⟨g0, h0, hg0map, hh0map, hg0nat, ?_, hmd, hglead⟩
  simpa [hh0nat] using hhbar_deg

theorem henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {f : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hprim : f.map (IsLocalRing.residue R) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ G H : R[X],
      G.natDegree = gbar.natDegree ∧
        H.natDegree ≤ f.natDegree - gbar.natDegree ∧
          f = G * H ∧
            G.map (IsLocalRing.residue R) = gbar ∧
              H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_degreeControlledLifts_of_residual_factorization
      hprim hfbar with
    ⟨g0, h0, hg0map, hh0map, hg0nat, hh0deg, hmd, hglead⟩
  rcases henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing
      (f := f) (g0 := g0) (h0 := h0)
      (gbar := gbar) (hbar := hbar)
      (m := gbar.natDegree) (d := f.natDegree)
      hfbar hg0map hh0map hcop le_rfl hg0nat rfl hglead hh0deg hmd with
    ⟨G, H, hGle, hHle, hfactor, hGmap, hHmap⟩
  have hGdegree : G.natDegree = gbar.natDegree :=
    henselFactorization_natDegree_eq_of_residue_eq_of_le
      (R := R) (P := G) (gbar := gbar) (m := gbar.natDegree)
      hGle hGmap rfl hglead
  exact ⟨G, H, hGdegree, hHle, hfactor, hGmap, hHmap⟩

theorem henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing_principal
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    (hpre : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsPrecomplete (Ideal.span ({π} : Set R)) R)
    (hhaus : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsHausdorff (Ideal.span ({π} : Set R)) R)
    {f : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hprim : f.map (IsLocalRing.residue R) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ G H : R[X],
      G.natDegree = gbar.natDegree ∧
        H.natDegree ≤ f.natDegree - gbar.natDegree ∧
          f = G * H ∧
            G.map (IsLocalRing.residue R) = gbar ∧
              H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_degreeControlledLifts_of_residual_factorization
      hprim hfbar with
    ⟨g0, h0, hg0map, hh0map, hg0nat, hh0deg, hmd, hglead⟩
  rcases
      henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing_principal
        (R := R) hpre hhaus
        (f := f) (g0 := g0) (h0 := h0)
        (gbar := gbar) (hbar := hbar)
        (m := gbar.natDegree) (d := f.natDegree)
        hfbar hg0map hh0map hcop le_rfl hg0nat rfl hglead hh0deg hmd with
    ⟨G, H, hGle, hHle, hfactor, hGmap, hHmap⟩
  have hGdegree : G.natDegree = gbar.natDegree :=
    henselFactorization_natDegree_eq_of_residue_eq_of_le
      (R := R) (P := G) (gbar := gbar) (m := gbar.natDegree)
      hGle hGmap rfl hglead
  exact ⟨G, H, hGdegree, hHle, hfactor, hGmap, hHmap⟩

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort070
