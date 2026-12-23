import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.QuasiSeparated
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M011

section Src_DotTwoNeronPort154

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace

namespace PresheafOfModules
end PresheafOfModules
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open PresheafOfModules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace PresheafOfModules

variable {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u}) (n : ℕ)

noncomputable def piPowAb : Cᵒᵖ ⥤ Ab.{u} where
  obj X := AddCommGrpCat.of (Fin n → R.obj X)
  map {X Y} f := AddCommGrpCat.ofHom (AddMonoidHom.compLeft (R.map f).hom.toAddMonoidHom (Fin n))
  map_id X := by
    apply AddCommGrpCat.ext
    intro v
    funext i
    change R.map (𝟙 X) (v i) = v i
    exact ConcreteCategory.congr_hom (R.map_id X) (v i)
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro v
    funext i
    change R.map (f ≫ g) (v i) = R.map g (R.map f (v i))
    exact ConcreteCategory.congr_hom (R.map_comp f g) (v i)

noncomputable scoped instance instModulePiPowAb (X : Cᵒᵖ) :
    Module ((R ⋙ forget₂ CommRingCat RingCat).obj X) ((piPowAb R n).obj X) :=
  inferInstanceAs (Module (R.obj X) (Fin n → R.obj X))

noncomputable def piPow : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) :=
  @ofPresheaf C _ (R ⋙ forget₂ CommRingCat RingCat) (piPowAb R n) (fun X => instModulePiPowAb R n X)
    (fun X Y f r v => by
      funext i
      exact map_mul (R.map f).hom (show R.obj X from r) (v i))

lemma piPow_map_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (v : Fin n → R.obj X) (i : Fin n) :
    ((piPow R n).map f (show (piPow R n).obj X from v) : Fin n → R.obj Y) i = R.map f (v i) := rfl

lemma piPow_map_basisFun {X Y : Cᵒᵖ} (f : X ⟶ Y) (j : Fin n) :
    ((piPow R n).map f (show (piPow R n).obj X from Pi.basisFun (R.obj X) (Fin n) j) :
      Fin n → R.obj Y) = Pi.basisFun (R.obj Y) (Fin n) j := by
  funext i
  rw [piPow_map_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  by_cases h : i = j
  · subst i
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact map_one (R.map f).hom
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    exact map_zero (R.map f).hom

end PresheafOfModules
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u

namespace PresheafOfModules
end PresheafOfModules
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open PresheafOfModules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace PresheafOfModules

lemma sum_app {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{u}} {M N : PresheafOfModules.{u} R}
    {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (X : Cᵒᵖ) :
    (∑ i ∈ s, f i).app X = ∑ i ∈ s, (f i).app X :=
  Functor.map_sum (evaluation R X) f s

end PresheafOfModules
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u

namespace SheafOfModules
end SheafOfModules
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open SheafOfModules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace SheafOfModules

lemma sum_val {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  Functor.map_sum (SheafOfModules.forget R) f s

end SheafOfModules
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u

namespace AlgebraicGeometry
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

open TopologicalSpace

variable (X : Scheme.{u}) (n : ℕ)

noncomputable abbrev piPowPresheaf : X.PresheafOfModules := PresheafOfModules.piPow X.sheaf.obj n

noncomputable abbrev ringCatSheafAb : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ RingCat.{u} AddCommGrpCat.{u})).obj
      X.ringCatSheaf

noncomputable def piPowCone :
    Cone (Discrete.functor (fun _ : Fin n => ringCatSheafAb X) ⋙ sheafToPresheaf _ _) where
  pt := (piPowPresheaf X n).presheaf
  π := Discrete.natTrans (fun i =>
    { app := fun V => AddCommGrpCat.ofHom (X := Fin n → (X.presheaf.obj V : Type u))
        (Y := (X.presheaf.obj V : Type u))
        (Pi.evalAddMonoidHom (fun _ : Fin n => (X.presheaf.obj V : Type u)) i.as)
      naturality := fun V W g => by ext v; rfl })

noncomputable def isLimitPiPowCone : IsLimit (piPowCone X n) :=
  evaluationJointlyReflectsLimits _ (fun V =>
    { lift := fun s => AddCommGrpCat.ofHom (X := (s.pt : Type u)) (Y := Fin n → (X.presheaf.obj V :
        Type u))
        (AddMonoidHom.pi (fun i : Fin n =>
          (show (s.pt : Type u) →+ (X.presheaf.obj V : Type u) from (s.π.app ⟨i⟩).hom)))
      fac := fun s j => by
        obtain ⟨i⟩ := j
        ext x
        rfl
      uniq := fun s m h => by
        ext x
        funext i
        exact ConcreteCategory.congr_hom (h ⟨i⟩) x })

lemma isSheaf_piPowPresheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (piPowPresheaf X n).presheaf :=
  Sheaf.isSheaf_of_isLimit _ (piPowCone X n) (isLimitPiPowCone X n)

end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
end ProofImplementation

section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules
open TopologicalSpace
variable (X : Scheme.{u}) (n : ℕ)
noncomputable def AlgebraicGeometry.Scheme.Modules.piPow : X.Modules where
  val := piPowPresheaf X n
  isSheaf := isSheaf_piPowPresheaf X n

end

section ProofImplementation
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
open TopologicalSpace
variable (X : Scheme.{u}) (n : ℕ)

end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
open TopologicalSpace
variable (X : Scheme.{u}) (n : ℕ)

noncomputable def piPowπ (i : Fin n) : piPow X n ⟶ SheafOfModules.unit X.ringCatSheaf :=
  ⟨PresheafOfModules.homMk (M₂ := PresheafOfModules.unit _)
    { app := fun V => AddCommGrpCat.ofHom (X := Fin n → (X.presheaf.obj V : Type u))
        (Y := (X.presheaf.obj V : Type u))
        (Pi.evalAddMonoidHom (fun _ : Fin n => (X.presheaf.obj V : Type u)) i)
      naturality := fun V W g => by ext v; rfl }
    (fun V r v => rfl)⟩

lemma piPowπ_apply (i : Fin n) (V : X.Opensᵒᵖ) (v : Fin n → (X.presheaf.obj V : Type u)) :
    ((piPowπ X n i).val.app V (show (piPow X n).val.obj V from v) : X.presheaf.obj V) = v i := rfl

noncomputable def piPowι (i : Fin n) : SheafOfModules.unit X.ringCatSheaf ⟶ piPow X n :=
  ⟨PresheafOfModules.homMk (M₁ := PresheafOfModules.unit _)
    { app := fun V => AddCommGrpCat.ofHom (X := (X.presheaf.obj V : Type u))
        (Y := Fin n → (X.presheaf.obj V : Type u))
        (AddMonoidHom.single (fun _ : Fin n => (X.presheaf.obj V : Type u)) i)
      naturality := fun V W g => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : X.presheaf.obj V) => ?_)
        funext k
        change (Pi.single i (X.presheaf.map g a) : Fin n → X.presheaf.obj W) k =
          X.presheaf.map g ((Pi.single i a : Fin n → X.presheaf.obj V) k)
        by_cases h : k = i
        · subst k
          rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
          exact (map_zero (X.presheaf.map g).hom).symm }
    (fun V (r : X.presheaf.obj V) (a : X.presheaf.obj V) => by
      funext k
      change (Pi.single i (r * a) : Fin n → X.presheaf.obj V) k =
        r * (Pi.single i a : Fin n → X.presheaf.obj V) k
      by_cases h : k = i
      · subst k
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero])⟩

lemma piPowι_apply (i : Fin n) (V : X.Opensᵒᵖ) (a : (X.presheaf.obj V : Type u)) :
    ((piPowι X n i).val.app V (show (SheafOfModules.unit X.ringCatSheaf).val.obj V from a) :
      Fin n → X.presheaf.obj V) = Pi.single i a := rfl

noncomputable def piPowBicone :
    Bicone (fun _ : ULift.{u} (Fin n) => SheafOfModules.unit X.ringCatSheaf) where
  pt := piPow X n
  π j := piPowπ X n j.down
  ι j := piPowι X n j.down
  ι_π j j' := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
      (LinearMap.ext fun (a : X.presheaf.obj V) => ?_))
    by_cases h : j = j'
    · subst h
      rw [dite_eq_left rfl]
      change (Pi.single j.down a : Fin n → X.presheaf.obj V) j.down = a
      exact Pi.single_eq_same (M := fun _ : Fin n => X.presheaf.obj V) j.down a
    · rw [dite_eq_right h]
      have h' : j'.down ≠ j.down := fun e => h (ULift.ext e.symm)
      change (Pi.single j.down a : Fin n → X.presheaf.obj V) j'.down = (0 : X.presheaf.obj V)
      exact Pi.single_eq_of_ne (M := fun _ : Fin n => X.presheaf.obj V) h' a

lemma piPowBicone_total :
    ∑ j : ULift.{u} (Fin n), (piPowBicone X n).π j ≫ (piPowBicone X n).ι j = 𝟙 (piPow X n) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun (v : Fin n → X.presheaf.obj V) => ?_))
  rw [SheafOfModules.sum_val, PresheafOfModules.sum_app, ModuleCat.hom_sum]
  refine (LinearMap.sum_apply Finset.univ
    (fun j : ULift.{u} (Fin n) =>
      (((piPowBicone X n).π j ≫ (piPowBicone X n).ι j).val.app V).hom)
    (show (piPow X n).val.obj V from v)).trans ?_
  change (∑ j : ULift.{u} (Fin n), (Pi.single j.down (v j.down) : Fin n → X.presheaf.obj V)) = v
  rw [Fintype.sum_equiv Equiv.ulift
    (fun j : ULift.{u} (Fin n) => (Pi.single j.down (v j.down) : Fin n → X.presheaf.obj V))
    (fun i : Fin n => Pi.single i (v i)) (fun _ => rfl)]
  exact Finset.univ_sum_single _

noncomputable def isBilimitPiPowBicone : (piPowBicone X n).IsBilimit :=
  isBilimitOfTotal _ (piPowBicone_total X n)

noncomputable def freeIsoPiPow : SheafOfModules.free.{u} (ULift.{u} (Fin n)) ≅ piPow X n :=
  IsColimit.coconePointUniqueUpToIso
    (SheafOfModules.isColimitFreeCofan.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin n)))
    (isBilimitPiPowBicone X n).isColimit

end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u

namespace AlgebraicGeometry
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

variable {X : Scheme.{u}}

section helpers

lemma map_eq_map' {M : X.Modules} {W₁ W₂ : X.Opens} (i j : W₁ ⟶ W₂) (m : Γ(M, W₂)) :
    M.presheaf.map i.op m = M.presheaf.map j.op m := by
  rw [Subsingleton.elim i j]

lemma map_map_of_eq {M : X.Modules} {W₁ W₂ : X.Opens} (h : W₁ = W₂) (m : Γ(M, W₂)) :
    M.presheaf.map (homOfLE h.ge).op (M.presheaf.map (homOfLE h.le).op m) = m := by
  subst h
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  have : ((homOfLE (le_refl W₁)).op ≫ (homOfLE (le_refl W₁)).op) = 𝟙 _ := Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id]
  rfl

lemma ringMap_ringMap_of_eq {W₁ W₂ : X.Opens} (h : W₁ = W₂) (a : Γ(X, W₂)) :
    X.presheaf.map (homOfLE h.ge).op (X.presheaf.map (homOfLE h.le).op a) = a := by
  subst h
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  have : ((homOfLE (le_refl W₁)).op ≫ (homOfLE (le_refl W₁)).op) = 𝟙 _ := Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id]
  rfl

lemma image_preimage_eq_of_le {V W : X.Opens} (hW : W ≤ V) : V.ι ''ᵁ (V.ι ⁻¹ᵁ W) = W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 hW]

lemma restrictFunctor_obj_presheaf_map (M : X.Modules) (V : X.Opens) {W₁ W₂ : (V :
  Scheme.{u}).Opens}
    (i : W₁ ⟶ W₂) (m : Γ((restrictFunctor V.ι).obj M, W₂)) :
    ((restrictFunctor V.ι).obj M).presheaf.map i.op m =
      M.presheaf.map (homOfLE (V.ι.image_mono i.le)).op (m : Γ(M, V.ι ''ᵁ W₂)) := by
  rw [Scheme.Modules.restrict_map]
  exact map_eq_map' _ _ _

end helpers

namespace IsLocallyFreeOfRank
end IsLocallyFreeOfRank
end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
variable {X : Scheme.{u}}
namespace IsLocallyFreeOfRank
end IsLocallyFreeOfRank
end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
variable {X : Scheme.{u}}
namespace IsLocallyFreeOfRank
end IsLocallyFreeOfRank
end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
end ProofImplementation

section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules
variable {X : Scheme.{u}}
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank
open scoped AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank in
private theorem AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.exists_basis_impl {n :
    ℕ} {M : X.Modules} (hM : IsLocallyFreeOfRank n M) (x : X) :
    ∃ (V : X.Opens), x ∈ V ∧ ∃ e : Fin n → Γ(M, V), ∀ (W : X.Opens) (hW : W ≤ V),
      ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i) :=
          by
  obtain ⟨V, hxV, ⟨e⟩⟩ := hM.exists_trivialization x
  let t : (restrictFunctor V.ι).obj M ≅ piPow (V : Scheme.{u}) n :=
    (restrictFunctorIsoPullback V.ι).app M ≪≫ e ≪≫ freeIsoPiPow (V : Scheme.{u}) n
  have hV : V.ι ''ᵁ ⊤ = V := V.ι_image_top
  let std : ∀ (W' : (V : Scheme.{u}).Opens), Fin n → Γ(piPow (V : Scheme.{u}) n, W') :=
    fun W' i => (Pi.single i 1 : Fin n → ((V : Scheme.{u}).presheaf.obj (op W')))
  let e₀ : Fin n → Γ(M, V.ι ''ᵁ ⊤) := fun i => (t.inv.app ⊤ (std ⊤ i) : Γ(M, V.ι ''ᵁ ⊤))
  refine ⟨V, hxV, fun i => M.presheaf.map (homOfLE hV.ge).op (e₀ i), fun W hW => ?_⟩
  let W' : (V : Scheme.{u}).Opens := V.ι ⁻¹ᵁ W
  have hW' : V.ι ''ᵁ W' = W := image_preimage_eq_of_le hW
  let ρ : Γ(M, W) → Γ(M, V.ι ''ᵁ W') := fun m => M.presheaf.map (homOfLE hW'.le).op m
  let σ : Γ(M, V.ι ''ᵁ W') → Γ(M, W) := fun m => M.presheaf.map (homOfLE hW'.ge).op m
  let ρR : Γ(X, W) → Γ(X, V.ι ''ᵁ W') := fun a => X.presheaf.map (homOfLE hW'.le).op a
  let σR : Γ(X, V.ι ''ᵁ W') → Γ(X, W) := fun a => X.presheaf.map (homOfLE hW'.ge).op a
  have hσρ : ∀ m, σ (ρ m) = m := fun m => map_map_of_eq hW' m
  have hσρR : ∀ a, σR (ρR a) = a := fun a => ringMap_ringMap_of_eq hW' a
  have hρ_smul : ∀ (a : Γ(X, W)) (m : Γ(M, W)), ρ (a • m) = ρR a • ρ m :=
    fun a m => Modules.map_smul M _ a m
  have hσ_smul : ∀ (a : Γ(X, V.ι ''ᵁ W')) (m : Γ(M, V.ι ''ᵁ W')), σ (a • m) = σR a • σ m :=
    fun a m => Modules.map_smul M _ a m
  have hρ0 : ρ 0 = 0 := map_zero (ConcreteCategory.hom (M.presheaf.map (homOfLE hW'.le).op))
  have hσR0 : σR 0 = 0 := map_zero (ConcreteCategory.hom (X.presheaf.map (homOfLE hW'.ge).op))
  have hρsum : ∀ (f : Fin n → Γ(M, W)), ρ (∑ j, f j) = ∑ j, ρ (f j) :=
    fun f => map_sum (ConcreteCategory.hom (M.presheaf.map (homOfLE hW'.le).op)) _ _
  have hσsum : ∀ (f : Fin n → Γ(M, V.ι ''ᵁ W')), σ (∑ j, f j) = ∑ j, σ (f j) :=
    fun f => map_sum (ConcreteCategory.hom (M.presheaf.map (homOfLE hW'.ge).op)) _ _
  have key : ∀ i, ρ (M.presheaf.map (homOfLE hW).op (M.presheaf.map (homOfLE hV.ge).op (e₀ i))) =
      (t.inv.app W' (std W' i) : Γ(M, V.ι ''ᵁ W')) := by
    intro i
    have h1 : ρ (M.presheaf.map (homOfLE hW).op (M.presheaf.map (homOfLE hV.ge).op (e₀ i))) =
        M.presheaf.map (homOfLE (V.ι.image_mono (le_top : W' ≤ ⊤))).op (e₀ i) := by
      change M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _ (e₀ i))) = _
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp, ←
          Functor.map_comp]
      exact map_eq_map' _ _ _
    rw [h1]
    have h2 := (congrArg (fun zq => zq (std ⊤ i)) (t.inv.mapPresheaf.naturality (homOfLE (le_top : W' ≤ ⊤)).op))
    simp only [CategoryTheory.comp_apply, mapPresheaf_app] at h2
    have h3 : (piPow (V : Scheme.{u}) n).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op (std ⊤ i) = std
        W' i := by
      funext j
      change (V : Scheme.{u}).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op ((Pi.single i 1 : Fin n →
          _) j) =
        (Pi.single i 1 : Fin n → _) j
      by_cases h : j = i
      · subst j
        rw [Pi.single_eq_same, Pi.single_eq_same]
        exact map_one ((V : Scheme.{u}).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op).hom
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
        exact map_zero ((V : Scheme.{u}).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op).hom
    rw [h3] at h2
    rw [h2]
    exact (restrictFunctor_obj_presheaf_map M V (homOfLE (le_top : W' ≤ ⊤)) _).symm
  let A : Type u := Γ((V : Scheme.{u}), W')
  let N : Type u := Γ((restrictFunctor V.ι).obj M, W')
  have ht₁ : ∀ m : N, (t.inv.app W') (t.hom.app W' m) = m := fun m => by
    rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, t.hom_inv_id,
        Scheme.Modules.Hom.id_app]
    rfl
  have ht₂ : ∀ v : Γ(piPow (V : Scheme.{u}) n, W'), (t.hom.app W') (t.inv.app W' v) = v := fun v =>
      by
    rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, t.inv_hom_id,
        Scheme.Modules.Hom.id_app]
    rfl
  let tW : N ≃ₗ[A] (Fin n → A) :=
    { toFun := fun m => (t.hom.app W' m : (Fin n → A))
      invFun := fun v => (t.inv.app W' v : N)
      map_add' := fun m m' => (t.hom.app W').hom.map_add m m'
      map_smul' := fun a m => by
        rw [RingHom.id_apply]
        exact Hom.app_smul t.hom a m
      left_inv := ht₁
      right_inv := ht₂ }
  let b' : Module.Basis (Fin n) A N := (Pi.basisFun A (Fin n)).map tW.symm
  have hb' : ∀ i, b' i = (t.inv.app W' (std W' i) : N) := fun i => by
    simp only [b', Module.Basis.map_apply, Pi.basisFun_apply]
    rfl
  have hXN : ∀ (a : Γ(X, V.ι ''ᵁ W')) (m : Γ(M, V.ι ''ᵁ W')), a • m = @HSMul.hSMul A N N _ a m := by
    intro a m
    change _ = (((V.ι.appIso W').inv a : Γ(X, V.ι ''ᵁ W')) • m : Γ(M, V.ι ''ᵁ W'))
    rw [Scheme.Opens.ι_appIso]
    rfl
  let v : Fin n → Γ(M, W) := fun i => M.presheaf.map (homOfLE hW).op (M.presheaf.map (homOfLE
      hV.ge).op (e₀ i))
  have hρv : ∀ i, ρ (v i) = (b' i : Γ(M, V.ι ''ᵁ W')) := fun i => (key i).trans (hb' i).symm
  have hli : LinearIndependent Γ(X, W) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ∑ j, @HSMul.hSMul A N N _ (ρR (c j)) (b' j) = (0 : N) := by
      have h := congrArg ρ hc
      rw [hρ0, hρsum] at h
      have he : ∑ j, ρ (c j • v j) = ∑ j, @HSMul.hSMul A N N _ (ρR (c j)) (b' j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (hρ_smul (c j) (v j)).trans
          ((hXN (ρR (c j)) (ρ (v j))).trans
            (congrArg (fun m : N => (show A from ρR (c j)) • m) (hρv j)))
      exact he.symm.trans h
    have h1 : ρR (c i) = 0 :=
      (Fintype.linearIndependent_iff.mp b'.linearIndependent) (fun j => ρR (c j)) h0 i
    rw [← hσρR (c i)]
    change σR (ρR (c i)) = 0
    rw [h1, hσR0]
  have hsp : ⊤ ≤ Submodule.span (X.presheaf.obj (op W)) (Set.range v) := by
    rintro m -
    set r := b'.repr (ρ m) with hr
    have hm : ρ m = ∑ j, @HSMul.hSMul A N N _ (r j) (b' j) := (b'.sum_repr (ρ m)).symm
    have hm' : m = ∑ j, σR (r j) • v j := by
      have hs : σ (∑ j, (show Γ(M, V.ι ''ᵁ W') from (r j) • b' j)) =
          ∑ j, σ (show Γ(M, V.ι ''ᵁ W') from (r j) • b' j) :=
        hσsum (fun j => (show Γ(M, V.ι ''ᵁ W') from (r j) • b' j))
      have ht : ∀ j : Fin n,
          σ (show Γ(M, V.ι ''ᵁ W') from (r j) • b' j) = σR (r j) • v j := by
        intro j
        have hb : σ (show Γ(M, V.ι ''ᵁ W') from b' j) = v j :=
          (congrArg σ (hρv j).symm).trans (hσρ (v j))
        exact ((congrArg σ (hXN (r j) (b' j)).symm).trans
          (hσ_smul (r j) (b' j))).trans
            (congrArg (fun z : Γ(M, W) => σR (r j) • z) hb)
      exact ((hσρ m).symm.trans (congrArg σ hm)).trans
        (hs.trans (Finset.sum_congr rfl (fun j _ => ht j)))
    rw [hm']
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  exact ⟨Module.Basis.mk hli hsp, fun i => by rw [Module.Basis.mk_apply]⟩

end

section ProofImplementation
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
variable {X : Scheme.{u}}
namespace IsLocallyFreeOfRank

end IsLocallyFreeOfRank
end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
variable {X : Scheme.{u}}
end Modules
end Scheme
end AlgebraicGeometry
end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u

end Scheme_Modules_IsLocallyFreeOfRank_exists_basis
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
end ProofImplementation

section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis
universe u
theorem AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.exists_basis {X :
  AlgebraicGeometry.Scheme.{u}} {n : ℕ} {M : X.Modules}
    (hM : AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank n M) (x : X) :
    ∃ (V : X.Opens), x ∈ V ∧ ∃ e : Fin n → Γ(M, V), ∀ (W : X.Opens) (hW : W ≤ V),
      ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i) :=
  hM.exists_basis_impl x

end

end Src_DotTwoNeronPort154

section Src_DotTwoNeronPort240

section ProofImplementation

open AlgebraicGeometry
namespace AlgebraicCurves.Geometry.Schemes.Proofs.ChowDatum_nonempty

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial

namespace AlgebraicGeometry

private noncomputable local instance gradedAlgebraNeronPort240L1 {σ : Type*} {R : Type*} [CommSemiring R] :

    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

namespace ChowLemma

structure FinAffCover (V : Scheme.{u}) where

  ι : Type u

  [fι : Fintype ι]

  [linι : LinearOrder ι]

  U : ι → V.Opens

  hU : ∀ i, IsAffineOpen (U i)

  hcov : ⨆ i, U i = ⊤

scoped instance finAffCoverInstFintypeι {V : Scheme.{u}} (C : FinAffCover V) : Fintype C.ι :=
  C.fι

scoped instance finAffCoverInstLinearOrderι {V : Scheme.{u}} (C : FinAffCover V) : LinearOrder C.ι :=
  C.linι

theorem FinAffCover.exists_of_isProper {R : Type u} [CommRing R] {V : Scheme.{u}}
    (π : V ⟶ Spec (CommRingCat.of R)) [IsProper π] :
    Nonempty (FinAffCover V) := by
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  have hcov_all : (⊤ : Set V) ⊆ ⋃ W : V.affineOpens, (W.1 : Set V) := fun x _ => by
    obtain ⟨W, hWaff, hxW, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens
        (show x ∈ (⊤ : V.Opens) from trivial)
    exact Set.mem_iUnion.mpr ⟨⟨W, hWaff⟩, hxW⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun W : V.affineOpens => (W.1 : Set V))
    (fun W => W.1.2) hcov_all
  let _lo : LinearOrder V.affineOpens := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨{ ι := S, U := fun i => i.1.1, hU := fun i => i.1.2, hcov := ?_ }⟩
  refine le_antisymm le_top (fun x _ => ?_)
  rcases Set.mem_iUnion₂.mp (hS (Set.mem_univ x)) with ⟨W, hWS, hxW⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hWS⟩, hxW⟩

section CanonicalAlg

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R))

abbrev canonicalAlg (W : V.Opens) : Algebra R Γ(V, W) :=
  ((V.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom.comp
    (π.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra

theorem canonicalAlg_compat (W : V.Opens) :
    ∀ c, letI := canonicalAlg π W
      algebraMap R Γ(V, W) c = (V.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
        (π.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) :=
  fun _ => rfl

end CanonicalAlg

section PerChart

open AlgebraicGeometry.Proj

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
  [LocallyOfFiniteType π]
variable (W : V.Opens) (hW : IsAffineOpen W)
include hW

theorem gammaFiniteType :
    letI := canonicalAlg π W
    Algebra.FiniteType R Γ(V, W) := by
  let := canonicalAlg π W
  have happ : (π.appLE ⊤ W le_top).hom.FiniteType :=
    π.finiteType_appLE (isAffineOpen_top _) hW le_top
  have hcomp : ((π.appLE ⊤ W le_top).hom.comp
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom).FiniteType :=
    RingHom.finiteType_respectsIso.2 _ _ happ
  refine RingHom.finiteType_algebraMap.mp ?_
  convert hcomp using 2
  exact RingHom.ext fun _ => rfl

def chartN : ℕ :=
  letI := canonicalAlg π W
  (Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (gammaFiniteType π W hW)).choose


def chartφ :
    MvPolynomial (Fin (chartN π W hW + 1)) R →+* Γ(W.toScheme, ⊤) :=
  letI := canonicalAlg π W
  let hft := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (gammaFiniteType π W hW)
  let f₀ : MvPolynomial (Fin hft.choose) R →ₐ[R] Γ(V, W) := hft.choose_spec.choose
  W.topIso.inv.hom.comp
    (MvPolynomial.eval₂Hom (algebraMap R _) (Fin.cons 1 (fun k => f₀ (MvPolynomial.X k))))

theorem chartφ_surj : Function.Surjective (chartφ π W hW) := by
  let := canonicalAlg π W
  refine (W.topIso.symm.commRingCatIsoToRingEquiv.surjective).comp ?_
  set hft := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (gammaFiniteType π W hW) with hft_def
  set f₀ : MvPolynomial (Fin hft.choose) R →ₐ[R] Γ(V, W) := hft.choose_spec.choose with f₀_def
  have hf₀surj : Function.Surjective f₀ := hft.choose_spec.choose_spec
  intro x
  obtain ⟨p, rfl⟩ := hf₀surj x
  refine ⟨MvPolynomial.rename Fin.succ p, ?_⟩
  change MvPolynomial.eval₂Hom (algebraMap R _)
      (Fin.cons 1 (fun k => f₀ (MvPolynomial.X k))) (MvPolynomial.rename Fin.succ p) = f₀ p
  induction p using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', hp, Fin.cons_succ]

theorem chartφ_X0 : chartφ π W hW (MvPolynomial.X 0) = 1 := by
  unfold chartφ
  simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X', Fin.cons_zero,
    map_one]

theorem chartφ_irr :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R)).toIdeal.map (chartφ π W hW) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← chartφ_X0 π W hW]
  refine Ideal.mem_map_of_mem _ ?_
  change (MvPolynomial.X 0 : MvPolynomial _ R) ∈ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R)
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne _
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R _))
      one_ne_zero]

def chartJ : W.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) :=
  Proj.fromOfGlobalSections _ (chartφ π W hW) (chartφ_irr π W hW)

theorem chartJ_over :
    chartJ π W hW ≫ ProjSpace.π R (chartN π W hW)
      = W.ι ≫ π := by
  let := canonicalAlg π W
  rw [chartJ, ProjSpace.π, ← Category.assoc,
    Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have hg : CommRingCat.ofHom (((chartφ π W hW).comp (algebraMap _ _)).comp
        (ProjSpace.grad0Equiv R (chartN π W hW)).toRingHom)
      = (Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ π).appTop := by
    ext r
    change chartφ π W hW
        ((algebraMap ((MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) 0) (MvPolynomial (Fin (chartN π W hW + 1)) R))
          ((ProjSpace.grad0Equiv R (chartN π W hW)) r))
      = ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ π).appTop) r
    have hCr : (algebraMap ((MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) 0) (MvPolynomial (Fin (chartN π W hW + 1)) R))
        ((ProjSpace.grad0Equiv R (chartN π W hW)) r) = MvPolynomial.C r := rfl
    rw [hCr]
    change W.topIso.inv.hom (MvPolynomial.eval₂Hom (algebraMap R Γ(V, W)) _ (MvPolynomial.C r))
      = ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ π).appTop) r
    rw [MvPolynomial.eval₂Hom_C, canonicalAlg_compat π W r]
    change (V.presheaf.map _)
        ((V.presheaf.map _) (π.appTop ((Scheme.ΓSpecIso (.of R)).inv r)))
      = (V.presheaf.map _) (π.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    exact congrFun (congrArg (fun h => ⇑(V.presheaf.map h)) (Subsingleton.elim _ _)) _
  rw [hg, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem chartJ_preimage_D0 :
    chartJ π W hW ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) (MvPolynomial.X 0) = ⊤ := by
  rw [chartJ, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R _)),
    chartφ_X0, Scheme.basicOpen_one]

def chartJD :
    W.toScheme ⟶ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) (MvPolynomial.X 0)).toScheme :=
  (Scheme.topIso W.toScheme).inv ≫
    (chartJ π W hW).resLE _ ⊤ (chartJ_preimage_D0 π W hW).ge

theorem chartJD_ι :
    chartJD π W hW ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) (MvPolynomial.X 0)).ι
      = chartJ π W hW := by
  rw [chartJD, Category.assoc, Scheme.Hom.resLE_comp_ι,
    ← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp]

theorem chartJD_closed : IsClosedImmersion (chartJD π W hW) := by
  have : IsAffine W.toScheme := hW
  have hX0_deg : (MvPolynomial.X 0 : MvPolynomial _ R) ∈ (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R _)
  have hbOι_iso : IsIso (W.toScheme.basicOpen (chartφ π W hW (X 0))).ι := by
    rw [chartφ_X0 π W hW, Scheme.basicOpen_one]
    exact inferInstanceAs (IsIso (Scheme.topIso W.toScheme).hom)
  have hfac : chartJD π W hW
      = inv (W.toScheme.basicOpen (chartφ π W hW (X 0))).ι
        ≫ Proj.toBasicOpenOfGlobalSections (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) (chartφ π W hW) rfl one_pos
          hX0_deg := by
    rw [← cancel_mono (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) (MvPolynomial.X 0)).ι, Category.assoc,
      chartJD_ι π W hW,
      ← Proj.fromOfGlobalSections_resLE (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) (chartφ π W hW)
        (chartφ_irr π W hW) one_pos hX0_deg,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp,
      chartJ]
  rw [hfac]
  have : IsIso W.toScheme.toSpecΓ := IsAffine.affine
  change (@IsClosedImmersion) _
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]
  unfold Proj.toBasicOpenOfGlobalSections
  simp only [Category.assoc]
  let T : (Spec Γ(W.toScheme, ⊤)).Opens :=
    PrimeSpectrum.basicOpen (chartφ π W hW (X 0))
  change IsClosedImmersion
    ((W.toScheme.isoOfEq (W.toScheme.toSpecΓ_preimage_basicOpen
      (chartφ π W hW (X 0)))).inv ≫ (W.toScheme.toSpecΓ ∣_ T) ≫ _)
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)]
  refine IsClosedImmersion.spec_of_surjective _ ?_
  intro z
  obtain ⟨y, hy⟩ : ∃ y, algebraMap Γ(W.toScheme, ⊤) _ y = z := by
    obtain ⟨⟨y, s⟩, hz⟩ := IsLocalization.surj (M := Submonoid.powers
      (chartφ π W hW (X 0))) z
    have hs1 : (s : Γ(W.toScheme, ⊤)) = 1 := by
      obtain ⟨n, hn⟩ := s.2
      simp only [← hn, chartφ_X0, one_pow]
    exact ⟨y, by rw [← hz, hs1, map_one, mul_one]⟩
  obtain ⟨p, rfl⟩ := chartφ_surj π W hW y
  refine ⟨∑ d ∈ Finset.range (p.totalDegree + 1),
    HomogeneousLocalization.mk ⟨d, ⟨MvPolynomial.homogeneousComponent d p,
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (MvPolynomial.homogeneousComponent_mem d p)⟩,
      ⟨(MvPolynomial.X 0)^d, by simpa using SetLike.pow_mem_graded d hX0_deg⟩, d, rfl⟩, ?_⟩
  rw [← hy, map_sum]
  trans ∑ d ∈ Finset.range (p.totalDegree + 1),
    algebraMap Γ(W.toScheme, ⊤) _
      (chartφ π W hW (MvPolynomial.homogeneousComponent d p))
  · refine Finset.sum_congr rfl fun d _ => ?_
    change ((IsLocalization.map _ (chartφ π W hW) _).comp
        (algebraMap (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R) (X 0)) (Localization.Away (X 0))))
        (HomogeneousLocalization.mk _) = _
    rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
    refine Eq.trans ?_ (IsLocalization.mk'_one
      (M := Submonoid.powers (chartφ π W hW (X 0)))
      (Localization.Away (chartφ π W hW (X 0)))
      (chartφ π W hW (MvPolynomial.homogeneousComponent d p)))
    congr 1
    exact Subtype.ext (by simp [chartφ_X0])
  · rw [← map_sum, ← map_sum, MvPolynomial.sum_homogeneousComponent]

end PerChart

section Headline

open AlgebraicGeometry.Proj

variable {R : Type u} [CommRing R]
variable {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π] [IsIntegral V]

theorem exists_integral_chowDatum :
    ∃ D : ChowDatum π, IsIntegral D.V' ∧ Surjective D.p := by
  classical
  obtain ⟨K⟩ := FinAffCover.exists_of_isProper π
  let ι' : Type u := {i : K.ι // (K.U i).1.Nonempty}
  have : Fintype ι' := Subtype.fintype _
  let m := Fintype.card ι'
  let σ : Fin m ≃ ι' := (Fintype.equivFin ι').symm
  have hcov' : ⨆ k : Fin m, K.U (σ k).1 = ⊤ := by
    refine le_antisymm le_top (K.hcov ▸ iSup_le fun i => ?_)
    rcases (K.U i).1.eq_empty_or_nonempty with hemp | hne
    · exact fun x hx => absurd (show x ∈ (K.U i).1 from hx) (hemp ▸ Set.notMem_empty x)
    · exact (le_iSup (fun k : Fin m => K.U (σ k).1) (σ.symm ⟨i, hne⟩)).trans'
        (le_of_eq (congrArg (fun j : ι' => K.U j.1) (σ.apply_symm_apply ⟨i, hne⟩)).symm)
  let e : Fin m → ℕ := fun k => chartN π (K.U (σ k).1) (K.hU (σ k).1)
  let U : V.Opens := ⨅ k : Fin m, K.U (σ k).1
  have hU_le : ∀ k, U ≤ K.U (σ k).1 := fun k => iInf_le _ k
  have hU_ne : (U : Set V).Nonempty := by
    have hirr := isIrreducible_iff_sInter.mp (IrreducibleSpace.isIrreducible_univ (X := V))
      (Finset.univ.image (fun k : Fin m => (K.U (σ k).1 : Set V)))
      (by simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const]
          exact fun k => (K.U (σ k).1).2)
      (by simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, Set.univ_inter]
          exact fun k => (σ k).2)
    simp only [Set.univ_inter, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.sInter_range] at hirr
    have hopen : IsOpen (⋂ k : Fin m, (K.U (σ k).1 : Set V)) :=
      isOpen_iInter_of_finite fun k => (K.U (σ k).1).2
    have hle : (⟨_, hopen⟩ : V.Opens) ≤ U :=
      le_iInf fun k => fun x hx => Set.mem_iInter.mp hx k
    exact hirr.mono hle
  have hU_dense : Dense (U : Set V) := U.2.dense hU_ne
  let gU : ∀ k : Fin m, U.toScheme ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (e k + 1)) R) :=
    fun k => V.homOfLE (hU_le k) ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)
  have hgU : ∀ k, gU k ≫ ProjSpace.π R (e k) = U.ι ≫ π := fun k => by
    change (V.homOfLE (hU_le k) ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1))
        ≫ ProjSpace.π R (e k) = U.ι ≫ π
    rw [Category.assoc, chartJ_over, ← Category.assoc, Scheme.homOfLE_ι]
  let jU : U.toScheme ⟶ ProjSpace.prodOver R e :=
    ProjSpace.prodLift R (U.ι ≫ π) e gU hgU
  have hjU_over : jU ≫ ProjSpace.prodOverπ R e = U.ι ≫ π :=
    ProjSpace.prodLift_comp_prodOverπ R (U.ι ≫ π) e gU hgU
  have : IsSeparated (ProjSpace.prodOverπ R e) :=
    (ProjSpace.isProper_prodOverπ R e).toIsSeparated
  let ψ₀ : U.toScheme ⟶ pullback (jU ≫ ProjSpace.prodOverπ R e)
      (ProjSpace.prodOverπ R e) :=
    pullback.lift (𝟙 _) jU (Category.id_comp _)
  have hψ₀ : IsClosedImmersion ψ₀ := inferInstance
  let θ : pullback (jU ≫ ProjSpace.prodOverπ R e) (ProjSpace.prodOverπ R e)
      ⟶ pullback π (ProjSpace.prodOverπ R e) :=
    pullback.map _ _ _ _ U.ι (𝟙 _) (𝟙 _) (by rw [hjU_over, Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp])
  have hθ : IsOpenImmersion θ := Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _
  have hθ_fst : θ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ U.ι :=
    pullback.lift_fst _ _ _
  have hθ_snd : θ ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  let ψ : U.toScheme ⟶ pullback π (ProjSpace.prodOverπ R e) := ψ₀ ≫ θ
  have hψ_fst : ψ ≫ pullback.fst _ _ = U.ι := by
    rw [show ψ = ψ₀ ≫ θ from rfl, Category.assoc, hθ_fst, ← Category.assoc,
      show ψ₀ ≫ pullback.fst _ _ = 𝟙 _ from pullback.lift_fst _ _ _, Category.id_comp]
  have hψ_snd : ψ ≫ pullback.snd _ _ = jU := by
    rw [show ψ = ψ₀ ≫ θ from rfl, Category.assoc, hθ_snd,
      show ψ₀ ≫ pullback.snd _ _ = jU from pullback.lift_snd _ _ _]
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated π
  have hUcompact : IsCompact (U : Set V) := by
    change IsCompact ((⨅ k : Fin m, K.U (σ k).1 : V.Opens) : Set V)
    rw [Opens.coe_iInf, ← Set.sInter_range]
    apply QuasiSeparatedSpace.isCompact_sInter (Set.finite_range _)
    · rintro _ ⟨k, rfl⟩
      exact Or.inl (K.U (σ k).1).isOpen
    · rintro _ ⟨k, rfl⟩
      exact (K.hU (σ k).1).isCompact
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hUcompact
  have : QuasiSeparatedSpace (pullback π (ProjSpace.prodOverπ R e) : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst π (ProjSpace.prodOverπ R e))
  have : QuasiCompact ψ := inferInstance
  let V' : Scheme := ψ.image
  let α : V' ⟶ pullback π (ProjSpace.prodOverπ R e) := ψ.imageι
  let p : V' ⟶ V := α ≫ pullback.fst _ _
  let ι : V' ⟶ ProjSpace.prodOver R e := α ≫ pullback.snd _ _
  have hover : ι ≫ ProjSpace.prodOverπ R e = p ≫ π := by
    simp only [ι, p, Category.assoc, ← pullback.condition]
  have hψ_toImage_p : ψ.toImage ≫ p = U.ι := by
    rw [show p = ψ.imageι ≫ pullback.fst _ _ from rfl, ← Category.assoc,
      Scheme.Hom.toImage_imageι, hψ_fst]
  have hψ_toImage_ι : ψ.toImage ≫ ι = jU := by
    rw [show ι = ψ.imageι ≫ pullback.snd _ _ from rfl, ← Category.assoc,
      Scheme.Hom.toImage_imageι, hψ_snd]
  have hfst_proper : IsProper (pullback.fst π (ProjSpace.prodOverπ R e)) := inferInstance
  have hp_proper : IsProper p := inferInstanceAs (IsProper (α ≫ pullback.fst _ _))
  have hψ_dom : IsDominant ψ.toImage := inferInstance
  have hp_surj : Function.Surjective p := by
    rw [← Set.range_eq_univ, ← (IsClosedMap.isClosed_range p.isClosedMap).closure_eq,
      ← Set.univ_subset_iff, ← hU_dense.closure_eq]
    refine closure_mono ?_
    have hr : Set.range U.ι ⊆ Set.range p := by
      rw [← hψ_toImage_p]
      exact Set.range_comp_subset_range (⇑(Scheme.Hom.toImage ψ).base) (⇑p.base)
    simpa only [Scheme.Opens.range_ι] using hr
  have hU_red : IsReduced U.toScheme := inferInstance
  have hUV_irr : IsIrreducible (U : Set V) :=
    isIrreducible_iff_closure.mp (hU_dense.closure_eq ▸ IrreducibleSpace.isIrreducible_univ _)
  have hU_irr : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hUV_irr
  have hV'_ne : Nonempty V' := ⟨(ψ.toImage).base hU_ne.to_subtype.some⟩
  have hV'_irr : IrreducibleSpace V' := by
    have hrange : IsIrreducible (Set.range (α : V' → _)) := by
      rw [show (α : V' ⟶ _) = ψ.imageι from rfl,
        show Set.range (ψ.imageι : V' → _) = (ψ.ker.support : Set _) from
          Scheme.IdealSheafData.range_subschemeι _,
        Scheme.Hom.support_ker]
      refine IsIrreducible.closure ?_
      rw [← Set.image_univ]
      exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ _) (⇑ψ.base)
        (Continuous.continuousOn ψ.continuous)
    refine { toNonempty := hV'_ne, isPreirreducible_univ := ?_ }
    have hind := (ψ.imageι).isClosedEmbedding.isEmbedding.isInducing
    intro u v hu hv hune hvne
    obtain ⟨u', hu', rfl⟩ := hind.isOpen_iff.mp hu
    obtain ⟨v', hv', rfl⟩ := hind.isOpen_iff.mp hv
    obtain ⟨xu, -, hxu⟩ := hune
    obtain ⟨xv, -, hxv⟩ := hvne
    have key := hrange.2 u' v' hu' hv'
      ⟨_, ⟨xu, rfl⟩, hxu⟩ ⟨_, ⟨xv, rfl⟩, hxv⟩
    obtain ⟨_, ⟨x, rfl⟩, hx_u', hx_v'⟩ := key
    exact ⟨x, trivial, hx_u', hx_v'⟩
  have : QuasiCompact ψ.toImage := inferInstance
  have : IsSchemeTheoreticallyDominant ψ.toImage := by
    refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := (pullback π (ProjSpace.prodOverπ R e)).affineOpens)
      (fun W'' => ⟨ψ.imageι ⁻¹ᵁ W''.1, W''.2.preimage ψ.imageι⟩) ?_ (fun W'' => ?_)⟩
    · rw [← top_le_iff]
      intro x _
      obtain ⟨_, ⟨W₀, hW₀_aff, rfl⟩, hxW'', -⟩ :=
        (pullback π (ProjSpace.prodOverπ R e)).isBasis_affineOpens
          |>.exists_subset_of_mem_open (Set.mem_univ (ψ.imageι.base x)) isOpen_univ
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W₀, hW₀_aff⟩, hxW''⟩
    · simp only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
      exact (RingHom.injective_iff_ker_eq_bot _).mp
        (Scheme.Hom.toImage_app_injective ψ W'')
  have hV'_red : IsReduced V' := IsSchemeTheoreticallyDominant.isReduced ψ.toImage
  have hV'_int : IsIntegral V' := isIntegral_of_irreducibleSpace_of_isReduced V'
  have : CompactSpace V' := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace V' := quasiSeparatedSpace_of_quasiSeparated p
  have hι_proper : IsProper ι := by
    have : IsProper (ι ≫ ProjSpace.prodOverπ R e) := hover ▸ inferInstance
    exact IsProper.of_comp ι (ProjSpace.prodOverπ R e)
  have hψ_ιpr : ∀ k, ψ.toImage ≫ ι ≫ ProjSpace.prodPr R e k
      = V.homOfLE (hU_le k) ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1) := by
    intro k
    rw [← Category.assoc, hψ_toImage_ι, ProjSpace.prodLift_comp_prodPr]
  have hjₖ_mono : ∀ k : Fin m, Mono (chartJ π (K.U (σ k).1) (K.hU (σ k).1)) := by
    intro k
    rw [← chartJD_ι]
    have := chartJD_closed π (K.U (σ k).1) (K.hU (σ k).1)
    infer_instance
  have h5b : ∀ k : Fin m,
      pullback.fst p (K.U (σ k).1).ι ≫ ι ≫ ProjSpace.prodPr R e k
        = pullback.snd p (K.U (σ k).1).ι
            ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1) := by
    intro k
    let βₖ : U.toScheme ⟶ pullback p (K.U (σ k).1).ι :=
      pullback.lift ψ.toImage (V.homOfLE (hU_le k))
        (by rw [hψ_toImage_p, Scheme.homOfLE_ι])
    have : IsOpenImmersion (pullback.fst p (K.U (σ k).1).ι) := inferInstance
    have : IsReduced (pullback p (K.U (σ k).1).ι) :=
      isReduced_of_isOpenImmersion (pullback.fst p (K.U (σ k).1).ι)
    have hβₖ_fst : βₖ ≫ pullback.fst _ _ = ψ.toImage := pullback.lift_fst _ _ _
    have : IsDominant βₖ := by
      refine ⟨?_⟩
      rw [DenseRange, dense_iff_closure_eq,
        (pullback.fst p (K.U (σ k).1).ι).isOpenEmbedding.isEmbedding.isInducing
          |>.closure_eq_preimage_closure_image,
        ← Set.range_comp,
        show ⇑(pullback.fst p (K.U (σ k).1).ι).base ∘ ⇑βₖ.base
          = ⇑(βₖ ≫ pullback.fst p (K.U (σ k).1).ι).base from rfl,
        hβₖ_fst, hψ_dom.denseRange.closure_eq, Set.preimage_univ]
    refine ext_of_isDominant_of_isSeparated (ProjSpace.π R (e k))
      ?_ βₖ ?_
    · have lhs : (pullback.fst p (K.U (σ k).1).ι ≫ ι ≫ ProjSpace.prodPr R e k)
          ≫ ProjSpace.π R (e k) = pullback.fst p (K.U (σ k).1).ι ≫ p ≫ π := by
        rw [Category.assoc, Category.assoc, ProjSpace.prodPr_comp_π]
        exact (pullback.fst p (K.U (σ k).1).ι) ≫= hover
      have rhs : (pullback.snd p (K.U (σ k).1).ι
            ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1))
          ≫ ProjSpace.π R (e k) = pullback.snd p (K.U (σ k).1).ι ≫ (K.U (σ k).1).ι ≫ π :=
        (Category.assoc _ _ _).trans
          ((pullback.snd p (K.U (σ k).1).ι) ≫= chartJ_over π _ _)
      rw [lhs, rhs]
      exact pullback.condition_assoc π
    · rw [← Category.assoc, hβₖ_fst, hψ_ιpr k, ← Category.assoc,
        show βₖ ≫ pullback.snd _ _ = V.homOfLE (hU_le k) from pullback.lift_snd _ _ _]
  let Wₖ : ∀ k, (ProjSpace.prodOver R e).Opens := fun k =>
    ProjSpace.prodPr R e k ⁻¹ᵁ
      Proj.basicOpen _ (MvPolynomial.X (0 : Fin (e k + 1)))
  have h5c : ∀ k : Fin m, ι ⁻¹ᵁ Wₖ k = p ⁻¹ᵁ K.U (σ k).1 := by
    intro k
    refine le_antisymm ?_ ?_
    · have hrange1 : Set.range ⇑(ι ≫ ProjSpace.prodPr R e k).base
          ⊆ closure (Set.range ⇑(V.homOfLE (hU_le k)
            ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)).base) := by
        have hc : ⇑(ι ≫ ProjSpace.prodPr R e k).base '' Set.range ⇑ψ.toImage.base
            = Set.range ⇑(V.homOfLE (hU_le k)
              ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)).base := by
          rw [← Set.range_comp, ← hψ_ιpr k]; rfl
        calc Set.range ⇑(ι ≫ ProjSpace.prodPr R e k).base
            = ⇑(ι ≫ ProjSpace.prodPr R e k).base '' Set.univ := (Set.image_univ).symm
          _ = ⇑(ι ≫ ProjSpace.prodPr R e k).base
              '' closure (Set.range ⇑ψ.toImage.base) := by rw [hψ_dom.denseRange.closure_eq]
          _ ⊆ closure (⇑(ι ≫ ProjSpace.prodPr R e k).base
              '' Set.range ⇑ψ.toImage.base) :=
            image_closure_subset_closure_image (ι ≫ ProjSpace.prodPr R e k).continuous
          _ = _ := by rw [hc]
      have := chartJD_closed π (K.U (σ k).1) (K.hU (σ k).1)
      let D₀ₖ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e k + 1)) R)).Opens :=
        Proj.basicOpen _ (MvPolynomial.X (0 : Fin (e k + 1)))
      let γₖ : (ι ⁻¹ᵁ Wₖ k).toScheme ⟶ D₀ₖ.toScheme :=
        (ι ≫ ProjSpace.prodPr R e k).resLE D₀ₖ _
          (le_of_eq (Scheme.Hom.comp_preimage _ _ _).symm)
      have hγₖ_ι : γₖ ≫ D₀ₖ.ι = (ι ⁻¹ᵁ Wₖ k).ι ≫ ι ≫ ProjSpace.prodPr R e k :=
        Scheme.Hom.resLE_comp_ι _ _
      have hrange_γₖ : Set.range ⇑γₖ.base
          ⊆ Set.range ⇑(chartJD π (K.U (σ k).1) (K.hU (σ k).1)).base := by
        have hemb := D₀ₖ.ι.isOpenEmbedding
        have hcl : Set.range ⇑(chartJD π (K.U (σ k).1) (K.hU (σ k).1)).base
            = (⇑D₀ₖ.ι.base)⁻¹' closure
              (Set.range ⇑(chartJ π (K.U (σ k).1) (K.hU (σ k).1)).base) := by
          have hjₖ_eq : Set.range ⇑(chartJ π (K.U (σ k).1) (K.hU (σ k).1)).base
              = ⇑D₀ₖ.ι.base
                '' Set.range ⇑(chartJD π (K.U (σ k).1) (K.hU (σ k).1)).base := by
            rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
              chartJD_ι π (K.U (σ k).1) (K.hU (σ k).1)]
          rw [hjₖ_eq, ← hemb.isInducing.closure_eq_preimage_closure_image,
            (chartJD π (K.U (σ k).1)
              (K.hU (σ k).1)).isClosedEmbedding.isClosed_range.closure_eq]
        rw [hcl]
        rintro z ⟨w, rfl⟩
        change D₀ₖ.ι.base (γₖ.base w) ∈ closure _
        have hw : D₀ₖ.ι.base (γₖ.base w)
            = (ι ≫ ProjSpace.prodPr R e k).base ((ι ⁻¹ᵁ Wₖ k).ι.base w) := by
          change (γₖ ≫ D₀ₖ.ι).base w = _
          rw [hγₖ_ι]; rfl
        rw [hw]
        exact closure_mono (Set.range_comp_subset_range _ _) (hrange1 ⟨_, rfl⟩)
      have : IsReduced (ι ⁻¹ᵁ Wₖ k).toScheme :=
        isReduced_of_isOpenImmersion (ι ⁻¹ᵁ Wₖ k).ι
      have hψ_range : Set.range ⇑ψ.toImage.base ⊆ Set.range ⇑(ι ⁻¹ᵁ Wₖ k).ι.base := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨u, rfl⟩
        change (ψ.toImage ≫ ι ≫ ProjSpace.prodPr R e k).base u ∈ D₀ₖ
        rw [hψ_ιpr k]
        change (V.homOfLE (hU_le k)).base u
          ∈ chartJ π (K.U (σ k).1) (K.hU (σ k).1) ⁻¹ᵁ D₀ₖ
        rw [chartJ_preimage_D0]; trivial
      let δ : U.toScheme ⟶ (ι ⁻¹ᵁ Wₖ k).toScheme :=
        IsOpenImmersion.lift (ι ⁻¹ᵁ Wₖ k).ι ψ.toImage hψ_range
      have hδ_ι : δ ≫ (ι ⁻¹ᵁ Wₖ k).ι = ψ.toImage := IsOpenImmersion.lift_fac _ _ _
      have : IsDominant δ := by
        refine ⟨?_⟩
        rw [DenseRange, dense_iff_closure_eq,
          (ι ⁻¹ᵁ Wₖ k).ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
          ← Set.range_comp,
          show ⇑(ι ⁻¹ᵁ Wₖ k).ι.base ∘ ⇑δ.base = ⇑(δ ≫ (ι ⁻¹ᵁ Wₖ k).ι).base from rfl,
          hδ_ι, hψ_dom.denseRange.closure_eq, Set.preimage_univ]
      have hker : (chartJD π (K.U (σ k).1) (K.hU (σ k).1)).ker ≤ γₖ.ker := by
        have hD₀aff : IsAffineOpen D₀ₖ :=
          Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R (e k) 0) one_pos
        have : IsAffine D₀ₖ.toScheme := hD₀aff
        have : IsProper (ι ≫ ProjSpace.prodPr R e k) := by
          have : IsProper ((ι ≫ ProjSpace.prodPr R e k) ≫ ProjSpace.π R (e k)) := by
            rw [Category.assoc, ProjSpace.prodPr_comp_π, hover]
            infer_instance
          exact IsProper.of_comp (ι ≫ ProjSpace.prodPr R e k) (ProjSpace.π R (e k))
        have hCompact : IsCompact ((ι ⁻¹ᵁ Wₖ k : V'.Opens) : Set V') := by
          change IsCompact ((ι ⁻¹ᵁ (ProjSpace.prodPr R e k ⁻¹ᵁ D₀ₖ) : V'.Opens) : Set V')
          rw [← Scheme.Hom.comp_preimage]
          exact (ι ≫ ProjSpace.prodPr R e k).isCompact_preimage hD₀aff.isCompact
        have : CompactSpace (ι ⁻¹ᵁ Wₖ k).toScheme :=
          isCompact_iff_compactSpace.mp hCompact
        have : QuasiCompact γₖ := inferInstance
        have h1 : (chartJD π (K.U (σ k).1) (K.hU (σ k).1)).ker
            ≤ γₖ.ker.radical := by
          rw [← Scheme.IdealSheafData.vanishingIdeal_support,
            ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
          refine SetLike.coe_subset_coe.mp ?_
          rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker]
          exact closure_mono hrange_γₖ
        refine h1.trans ?_
        intro W'
        rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
        intro s hs
        obtain ⟨n, hn⟩ := hs
        rw [RingHom.mem_ker] at hn ⊢
        exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow]; exact hn⟩
      let φₖ : (ι ⁻¹ᵁ Wₖ k).toScheme ⟶ (K.U (σ k).1).toScheme :=
        IsClosedImmersion.lift (chartJD π (K.U (σ k).1) (K.hU (σ k).1)) γₖ hker
      have hφₖ_fac : φₖ ≫ chartJD π (K.U (σ k).1) (K.hU (σ k).1) = γₖ :=
        IsClosedImmersion.lift_fac _ _ _
      have hstep4 : φₖ ≫ (K.U (σ k).1).ι = (ι ⁻¹ᵁ Wₖ k).ι ≫ p := by
        refine ext_of_isDominant_of_isSeparated π ?_ δ ?_
        · simp only [Category.assoc]
          rw [← chartJ_over π (K.U (σ k).1) (K.hU (σ k).1),
            ← chartJD_ι π (K.U (σ k).1) (K.hU (σ k).1)]
          simp only [← Category.assoc]
          rw [hφₖ_fac, hγₖ_ι]
          simp only [Category.assoc]
          rw [ProjSpace.prodPr_comp_π, hover]
        · have hδφ : δ ≫ φₖ = V.homOfLE (hU_le k) := by
            have : Mono (chartJD π (K.U (σ k).1) (K.hU (σ k).1)) := inferInstance
            rw [← cancel_mono (chartJD π (K.U (σ k).1) (K.hU (σ k).1)),
              Category.assoc, hφₖ_fac, ← cancel_mono D₀ₖ.ι, Category.assoc, hγₖ_ι,
              ← Category.assoc, hδ_ι, hψ_ιpr k, Category.assoc,
              chartJD_ι π (K.U (σ k).1) (K.hU (σ k).1)]
          simp only [← Category.assoc]
          rw [hδφ, Scheme.homOfLE_ι, hδ_ι, hψ_toImage_p]
      intro x hx
      change p.base x ∈ K.U (σ k).1
      have hx' : ((ι ⁻¹ᵁ Wₖ k).ι ≫ p).base ⟨x, hx⟩ = p.base x := rfl
      rw [← hx', ← hstep4]
      change (φₖ ≫ (K.U (σ k).1).ι).base ⟨x, hx⟩ ∈ (K.U (σ k).1 : Set V)
      rw [← Scheme.Opens.range_ι]
      exact ⟨φₖ.base ⟨x, hx⟩, rfl⟩
    · intro x hx
      have hx' : x ∈ Set.range ⇑(pullback.fst p (K.U (σ k).1).ι).base := by
        rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
        exact hx
      obtain ⟨y, rfl⟩ := hx'
      change (pullback.fst p (K.U (σ k).1).ι ≫ ι ≫ ProjSpace.prodPr R e k).base y
        ∈ Proj.basicOpen _ (MvPolynomial.X (0 : Fin (e k + 1)))
      rw [h5b k]
      change (pullback.snd p (K.U (σ k).1).ι).base y
        ∈ chartJ π (K.U (σ k).1) (K.hU (σ k).1) ⁻¹ᵁ
          Proj.basicOpen _ (MvPolynomial.X (0 : Fin (e k + 1)))
      rw [chartJ_preimage_D0]; trivial
  have hι_closed : IsClosedImmersion ι := by
    rw [IsClosedImmersion.iff_isProper_and_mono]
    refine ⟨hι_proper, ⟨fun {T} a b hab => ?_⟩⟩
    suffices hp_eq : a ≫ p = b ≫ p by
      have hα_eq : a ≫ α = b ≫ α := by
        refine pullback.hom_ext ?_ ?_
        · simpa only [Category.assoc] using hp_eq
        · simpa only [Category.assoc] using hab
      exact (cancel_mono α).mp hα_eq
    have hTₖ_eq : ∀ k, a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1) = b ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1) := by
      intro k
      calc a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)
          = a ⁻¹ᵁ (ι ⁻¹ᵁ Wₖ k) := by rw [h5c k]
        _ = (a ≫ ι) ⁻¹ᵁ Wₖ k := (Scheme.Hom.comp_preimage _ _ _).symm
        _ = (b ≫ ι) ⁻¹ᵁ Wₖ k := by rw [hab]
        _ = b ⁻¹ᵁ (ι ⁻¹ᵁ Wₖ k) := Scheme.Hom.comp_preimage _ _ _
        _ = b ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1) := by rw [h5c k]
    have hpUcov : ⨆ k : Fin m, p ⁻¹ᵁ K.U (σ k).1 = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hcov']; rfl
    have hTₖ_cov : ⨆ k : Fin m, a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1) = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hpUcov]; rfl
    have hlocal : ∀ k : Fin m,
        (a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)).ι ≫ a ≫ p
          = (a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)).ι ≫ b ≫ p := by
      intro k
      let Tₖ := a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)
      have hTₖa : Tₖ ≤ (a ≫ p) ⁻¹ᵁ K.U (σ k).1 := le_of_eq (Scheme.Hom.comp_preimage _ _ _).symm
      have hTₖb : Tₖ ≤ (b ≫ p) ⁻¹ᵁ K.U (σ k).1 :=
        (hTₖ_eq k).le.trans (le_of_eq (Scheme.Hom.comp_preimage _ _ _).symm)
      let a' : Tₖ.toScheme ⟶ (K.U (σ k).1).toScheme := (a ≫ p).resLE _ Tₖ hTₖa
      let b' : Tₖ.toScheme ⟶ (K.U (σ k).1).toScheme := (b ≫ p).resLE _ Tₖ hTₖb
      have ha'_ι : a' ≫ (K.U (σ k).1).ι = Tₖ.ι ≫ a ≫ p := Scheme.Hom.resLE_comp_ι _ _
      have hb'_ι : b' ≫ (K.U (σ k).1).ι = Tₖ.ι ≫ b ≫ p := Scheme.Hom.resLE_comp_ι _ _
      have ha'_j : a' ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)
          = Tₖ.ι ≫ a ≫ ι ≫ ProjSpace.prodPr R e k := by
        have key := (pullback.lift (Tₖ.ι ≫ a) a'
          (by rw [Category.assoc, ha'_ι])) ≫= h5b k
        rw [pullback.lift_snd_assoc, pullback.lift_fst_assoc, Category.assoc,
          Category.assoc] at key
        exact key.symm
      have hb'_j : b' ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)
          = Tₖ.ι ≫ b ≫ ι ≫ ProjSpace.prodPr R e k := by
        have key := (pullback.lift (Tₖ.ι ≫ b) b'
          (by rw [Category.assoc, hb'_ι])) ≫= h5b k
        rw [pullback.lift_snd_assoc, pullback.lift_fst_assoc, Category.assoc,
          Category.assoc] at key
        exact key.symm
      have ha'b' : a' = b' := by
        have := hjₖ_mono k
        rw [← cancel_mono (chartJ π (K.U (σ k).1) (K.hU (σ k).1)),
          ha'_j, hb'_j]
        exact Tₖ.ι ≫= (hab =≫ ProjSpace.prodPr R e k)
      rw [← ha'_ι, ← hb'_ι, ha'b']
    refine (T.openCoverOfIsOpenCover (fun k => a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)) hTₖ_cov).hom_ext
      _ _ (fun k => ?_)
    exact hlocal k
  have hp_isoU : IsIso (pullback.snd p U.ι) := by
    have : IsSeparated p := hp_proper.toIsSeparated
    let β₀ : U.toScheme ⟶ pullback (ψ.toImage ≫ p) p :=
      pullback.lift (𝟙 _) ψ.toImage (Category.id_comp _)
    have : IsClosedImmersion β₀ := inferInstance
    let β : U.toScheme ⟶ pullback p U.ι :=
      β₀ ≫ (pullback.congrHom hψ_toImage_p rfl).hom ≫ (pullbackSymmetry _ _).hom
    have hβ_closed : IsClosedImmersion β :=
      IsClosedImmersion.comp β₀
        ((pullback.congrHom hψ_toImage_p rfl).hom ≫ (pullbackSymmetry U.ι p).hom)
    have hβ_fst : β ≫ pullback.fst p U.ι = ψ.toImage := by
      simp only [β, β₀, Category.assoc, pullbackSymmetry_hom_comp_fst,
        pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
    have hβ_snd : β ≫ pullback.snd p U.ι = 𝟙 _ := by
      simp only [β, β₀, Category.assoc, pullbackSymmetry_hom_comp_snd,
        pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
    have : IsOpenImmersion (pullback.fst p U.ι) := inferInstance
    have hβ_surj : Function.Surjective β := by
      rw [← Set.range_eq_univ, ← β.isClosedEmbedding.isClosed_range.closure_eq,
        ← Set.univ_subset_iff]
      intro x _
      have hfst_emb := (pullback.fst p U.ι).isOpenEmbedding
      have hdense' : closure (⇑(pullback.fst p U.ι).base '' Set.range ⇑β.base)
          = Set.univ := by
        rw [← Set.range_comp,
          show ⇑(pullback.fst p U.ι).base ∘ ⇑β.base = ⇑(β ≫ pullback.fst p U.ι).base from rfl,
          hβ_fst]
        exact hψ_dom.denseRange.closure_eq
      rw [hfst_emb.isEmbedding.isInducing.closure_eq_preimage_closure_image, hdense']
      exact Set.mem_preimage.mpr trivial
    have : Surjective β := ⟨hβ_surj⟩
    have : IsReduced (pullback p U.ι) := isReduced_of_isOpenImmersion (pullback.fst p U.ι)
    have : IsIso β := isIso_of_isClosedImmersion_of_surjective β
    rw [show pullback.snd p U.ι = inv β from (IsIso.inv_eq_of_hom_inv_id hβ_snd).symm]
    infer_instance
  exact ⟨{
    m := m, e := e, V' := V', p := p, ι := ι,
    hp_proper := hp_proper, hι_closed := hι_closed, hover := hover,
    U := U, hU_dense := hU_dense, hp_isoU := hp_isoU }, hV'_int, ⟨hp_surj⟩⟩

end Headline

end ChowLemma

end AlgebraicGeometry

end
end AlgebraicCurves.Geometry.Schemes.Proofs.ChowDatum_nonempty
end ProofImplementation

universe u
open AlgebraicCurves.Geometry.Schemes.Proofs.ChowDatum_nonempty CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial in
theorem AlgebraicGeometry.ChowDatum.exists_integral {R : Type u} [CommRing R]
    {V : AlgebraicGeometry.Scheme.{u}}
    (π : V ⟶ AlgebraicGeometry.Spec (.of R)) [AlgebraicGeometry.IsProper π]
        [AlgebraicGeometry.IsIntegral V] :
    ∃ D : AlgebraicGeometry.ChowDatum π,
      AlgebraicGeometry.IsIntegral D.V' ∧ AlgebraicGeometry.Surjective D.p :=
  AlgebraicGeometry.ChowLemma.exists_integral_chowDatum π

open AlgebraicCurves.Geometry.Schemes.Proofs.ChowDatum_nonempty CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial in
theorem AlgebraicGeometry.ChowDatum.nonempty {R : Type u} [CommRing R]
    [IsNoetherianRing R] {V : AlgebraicGeometry.Scheme.{u}}
    (π : V ⟶ AlgebraicGeometry.Spec (.of R)) [AlgebraicGeometry.IsProper π]
        [AlgebraicGeometry.IsIntegral V] :
    Nonempty (AlgebraicGeometry.ChowDatum π) := by
  obtain ⟨D, _, _⟩ := AlgebraicGeometry.ChowDatum.exists_integral π
  exact ⟨D⟩

end Src_DotTwoNeronPort240

section Src_DotTwoNeronPort271

section ProofImplementation

namespace AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs
open DoubleComplex
namespace DoubleComplex_boundedSpectralSequence

universe u

noncomputable section

namespace DoubleComplex

def leOfSubsingleton (R : Type u) [CommRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [Subsingleton M]
    [AddCommGroup N] [Module R N] [Subsingleton N] : M ≃ₗ[R] N where
  toFun _ := 0
  invFun _ := 0
  map_add' _ _ := Subsingleton.elim _ _
  map_smul' _ _ := Subsingleton.elim _ _
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

section FilTot

variable {R : Type u} [CommRing R] (D : Bounded R)

def FilTot (p n : ℕ) : Submodule R (Tot D n) :=
  ⨅ (i : Diag n) (_ : i.1.1 < p),
    LinearMap.ker (LinearMap.proj (R := R)
      (φ := fun j : Diag n => D.C j.1.1 j.1.2) i)

theorem mem_FilTot {p n : ℕ} (c : Tot D n) :
    c ∈ FilTot D p n ↔ ∀ i : Diag n, i.1.1 < p → c i = 0 := by
  simp only [FilTot, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]

theorem FilTot_antitone (n : ℕ) : Antitone (fun p => FilTot D p n) := by
  intro p p' hpp'
  simp only [IsConcreteLE.le_iff, mem_FilTot]
  intro c hc i hi
  exact hc i (lt_of_lt_of_le hi hpp')

theorem FilTot_zero (n : ℕ) : FilTot D 0 n = ⊤ := by
  simp only [FilTot, Nat.not_lt_zero, iInf_false, iInf_top]

theorem FilTot_top (n : ℕ) : FilTot D (n + 1) n = ⊥ := by
  refine le_antisymm (fun c hc => ?_) bot_le
  rw [mem_FilTot] at hc
  refine Submodule.mem_bot R |>.mpr (funext fun i => hc i ?_)
  have h := i.2; omega

theorem FilTot_N_subsingleton (n : ℕ) (c : Tot D n)
    (hc : c ∈ FilTot D D.N n) (i : Diag n) : c i = 0 := by
  rcases Nat.lt_or_ge i.1.1 D.N with h | h
  · exact (mem_FilTot D c).mp hc i h
  · exact @Subsingleton.elim _ (D.hBound i.1.1 i.1.2 (Or.inl h)) _ _

theorem FilTot_N (n : ℕ) : FilTot D D.N n = ⊥ := by
  refine le_antisymm (fun c hc => ?_) bot_le
  exact Submodule.mem_bot R |>.mpr (funext fun i => FilTot_N_subsingleton D n c hc i)

theorem dTot_FilTot_le (p n : ℕ) :
    (FilTot D p n).map (dTot D n)
      ≤ FilTot D p (n + 1) := by
  refine Submodule.map_le_iff_le_comap.mpr fun c hc => ?_
  rw [mem_FilTot] at hc
  simp only [Submodule.mem_comap, mem_FilTot]
  intro i hpp
  obtain ⟨⟨pp, q⟩, h⟩ := i
  change pp < p at hpp
  match pp, q, h, hpp with
  | 0, q' + 1, h, hpp =>
    rw [dTot_apply_zero_succ, hc ⟨(0, q'), by omega⟩ hpp, map_zero]
  | p' + 1, 0, h, hpp =>
    have hlt : p' < p := Nat.lt_of_succ_lt hpp
    rw [dTot_apply_succ_zero, hc ⟨(p', 0), by omega⟩ hlt, map_zero]
  | p' + 1, q' + 1, h, hpp =>
    have hlt : p' < p := Nat.lt_of_succ_lt hpp
    rw [dTot_apply_succ_succ, hc ⟨(p', q' + 1), by omega⟩ hlt,
      hc ⟨(p' + 1, q'), by omega⟩ hpp, map_zero, map_zero, smul_zero, add_zero]

end FilTot

section Edge

variable {R : Type u} [CommRing R] (D : Bounded R)

abbrev edgeSlot (p : ℕ) : Diag p := ⟨(p, 0), by omega⟩

theorem ne_edgeSlot_of_lt {p : ℕ} (i : Diag p)
    (hi : i.1.1 < p) : i ≠ edgeSlot p := by
  intro heq; rw [heq] at hi; exact lt_irrefl p hi

theorem Diag_col_lt_of_ne {p : ℕ} (i : Diag p)
    (hi : i ≠ edgeSlot p) : i.1.1 < p := by
  obtain ⟨⟨a, b⟩, h⟩ := i
  rcases Nat.lt_or_ge a p with hlt | hge
  · exact hlt
  · obtain rfl : a = p := by omega
    obtain rfl : b = 0 := by omega
    exact absurd (Subtype.ext rfl) hi

abbrev edgeSingle (p : ℕ) (x : D.C p 0) : Tot D p :=
  Pi.single (M := fun j : Diag p => D.C j.1.1 j.1.2)
    (edgeSlot p) x

theorem edgeSingle_mem_FilTot (p : ℕ) (x : D.C p 0) :
    edgeSingle D p x ∈ FilTot D p p := by
  refine (mem_FilTot D _).mpr fun i hi => ?_
  exact Pi.single_eq_of_ne (M := fun j : Diag p => D.C j.1.1 j.1.2)
    (ne_edgeSlot_of_lt i hi) x

def edgeProj (p : ℕ) : ↥(FilTot D p p) ≃ₗ[R] D.C p 0 where
  toFun c := c.1 (edgeSlot p)
  invFun x := ⟨edgeSingle D p x, edgeSingle_mem_FilTot D p x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv c := by
    refine Subtype.ext (funext fun i => ?_)
    change edgeSingle D p (c.1 (edgeSlot p)) i = c.1 i
    rcases eq_or_ne i (edgeSlot p) with rfl | hi
    · exact Pi.single_eq_same _ _
    · rw [show edgeSingle D p (c.1 (edgeSlot p)) i = 0 from
          Pi.single_eq_of_ne (M := fun j : Diag p => D.C j.1.1 j.1.2) hi _,
        (mem_FilTot D _).mp c.2 i (Diag_col_lt_of_ne i hi)]
  right_inv x := Pi.single_eq_same _ _

theorem neg_one_pow_zsmul_eq_zero {M : Type*} [AddCommGroup M] (n : ℕ) (x : M) :
    ((-1 : ℤ) ^ n) • x = 0 ↔ x = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_smul]
  · rw [ho.neg_one_pow, neg_one_smul, neg_eq_zero]

theorem edge_ker_fwd (p : ℕ) (c : Tot D p)
    (hcF : c ∈ FilTot D p p)
    (hker : c ∈ LinearMap.ker (dTot D p)) :
    c (edgeSlot p) ∈ LinearMap.ker (D.dH p 0) ⊓ LinearMap.ker (D.dV p 0) := by
  have hc := (mem_FilTot D _).mp hcF
  refine ⟨?_, ?_⟩
  · have := congrFun (LinearMap.mem_ker.mp hker) ⟨(p + 1, 0), by omega⟩
    rwa [dTot_apply_succ_zero, Pi.zero_apply] at this
  · rcases p with _ | p'
    · have := congrFun (LinearMap.mem_ker.mp hker) ⟨(0, 1), by omega⟩
      rwa [dTot_apply_zero_succ, Pi.zero_apply] at this
    · have h1 : (p' : ℕ) < p' + 1 := Nat.lt_succ_self p'
      have := congrFun (LinearMap.mem_ker.mp hker) ⟨(p' + 1, 1), by omega⟩
      rw [dTot_apply_succ_succ, hc ⟨(p', 1), by omega⟩ h1, map_zero,
        zero_add, Pi.zero_apply] at this
      exact LinearMap.mem_ker.mpr
        ((neg_one_pow_zsmul_eq_zero (p' + 1) _).mp this)

theorem edge_ker_rev (p : ℕ) (x : D.C p 0)
    (hH : x ∈ LinearMap.ker (D.dH p 0)) (hV : x ∈ LinearMap.ker (D.dV p 0)) :
    edgeSingle D p x ∈ LinearMap.ker (dTot D p) := by
  have hc := (mem_FilTot D _).mp (edgeSingle_mem_FilTot D p x)
  refine LinearMap.mem_ker.mpr (funext fun i => ?_)
  obtain ⟨⟨pp, q⟩, h⟩ := i
  change dTot D p (edgeSingle D p x) ⟨(pp, q), h⟩ = 0
  match pp, q, h with
  | 0, q' + 1, h =>
    rcases p with _ | p'
    · obtain rfl : q' = 0 := by omega
      rw [dTot_apply_zero_succ]
      simpa only [edgeSingle, Pi.single_eq_same] using LinearMap.mem_ker.mp hV
    · have h0 : (0 : ℕ) < p' + 1 := Nat.succ_pos p'
      rw [dTot_apply_zero_succ, hc ⟨(0, q'), by omega⟩ h0, map_zero]
  | pp' + 1, 0, h =>
    obtain rfl : pp' = p := by omega
    rw [dTot_apply_succ_zero]
    simpa only [edgeSingle, Pi.single_eq_same] using LinearMap.mem_ker.mp hH
  | pp' + 1, q' + 1, h =>
    rw [dTot_apply_succ_succ]
    have hlt : (pp' : ℕ) < p := by omega
    rcases Nat.lt_or_eq_of_le (by omega : pp' + 1 ≤ p) with hlt' | heq
    · rw [hc ⟨(pp', q' + 1), by omega⟩ hlt, hc ⟨(pp' + 1, q'), by omega⟩ hlt',
        map_zero, map_zero, smul_zero, add_zero]
    · subst heq
      obtain rfl : q' = 0 := by omega
      have hVx : D.dV (pp' + 1) 0
          (edgeSingle D (pp' + 1) x ⟨(pp' + 1, 0), by omega⟩) = 0 := by
        simpa only [edgeSingle, Pi.single_eq_same] using LinearMap.mem_ker.mp hV
      simp only [hc ⟨(pp', 1), by omega⟩ hlt, map_zero, hVx, smul_zero, add_zero]

end Edge

section KerHV

variable {R : Type u} [CommRing R] (D : Bounded R)

abbrev KerHV (p : ℕ) : Submodule R (D.C p 0) :=
  LinearMap.ker (D.dH p 0) ⊓ LinearMap.ker (D.dV p 0)

def FilH (p n : ℕ) : Submodule R (HTot D n) :=
  Submodule.map (HTotB D n).mkQ
    ((FilTot D p n).comap (LinearMap.ker (dTot D n)).subtype)

theorem FilH_zero (n : ℕ) : FilH D 0 n = ⊤ := by
  rw [FilH, FilTot_zero, Submodule.comap_top, Submodule.map_top,
    Submodule.range_mkQ]

theorem FilH_top (n : ℕ) : FilH D (n + 1) n = ⊥ := by
  rw [FilH, FilTot_top, Submodule.comap_bot,
    Submodule.ker_subtype, Submodule.map_bot]

def colH0_equiv (p : ℕ) :
    colH D p 0 ≃ₗ[R] ↥(LinearMap.ker (D.dV p 0)) :=
  Submodule.quotEquivOfEqBot _ rfl

def toColH (p : ℕ) :
    ↥(KerHV D p) →ₗ[R] colH D p 0 :=
  (colB D p 0).mkQ ∘ₗ
    Submodule.inclusion (inf_le_right : KerHV D p ≤ LinearMap.ker (D.dV p 0))

theorem KerHV_le_ker_colHdH (p : ℕ) (x : ↥(KerHV D p)) :
    toColH D p x ∈ LinearMap.ker (colHdH D p 0) := by
  refine LinearMap.mem_ker.mpr ?_
  change Submodule.mapQ _ _ _ _ (Submodule.Quotient.mk _) = 0
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_bot R |>.mpr (Subtype.ext (LinearMap.mem_ker.mp x.2.1))

def toE₂ (p : ℕ) :
    ↥(KerHV D p) →ₗ[R] E₂I D p 0 :=
  (E₂IB D p 0).mkQ ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (colHdH D p 0))
      (toColH D p) (KerHV_le_ker_colHdH D p)

theorem toE₂_surjective (p : ℕ) :
    Function.Surjective (toE₂ D p) := by
  refine (Submodule.mkQ_surjective _).comp fun z => ?_
  set y := colH0_equiv D p z.1 with hy
  have hz : (colB D p 0).mkQ y = z.1 := by
    rw [show (colB D p 0).mkQ y
        = (colH0_equiv D p).symm y from rfl,
      hy, LinearEquiv.symm_apply_apply]
  have hyH : y.1 ∈ LinearMap.ker (D.dH p 0) := by
    have hker : colHdH D p 0 ((colB D p 0).mkQ y) = 0 :=
      hz ▸ LinearMap.mem_ker.mp z.2
    have hker' := congrArg (colH0_equiv D (p + 1)) hker
    simp only [map_zero] at hker'
    exact LinearMap.mem_ker.mpr (congrArg Subtype.val hker')
  exact ⟨⟨y.1, hyH, y.2⟩, Subtype.ext hz⟩

end KerHV

section ZigZag

variable {R : Type u} [CommRing R] (D : Bounded R)

def zigTarget (p : ℕ) : Submodule R (Tot D p) :=
  (FilTot D (p + 1) (p + 1)).comap (dTot D p)

def A (r p : ℕ) : Submodule R (Tot D p) :=
  FilTot D (p + 1 - r) p ⊓ zigTarget D p

theorem A_mono (p : ℕ) : Monotone fun r => A D r p := by
  intro r r' hrr'
  exact inf_le_inf_right _ (FilTot_antitone D p (by omega))

theorem A_zero (p : ℕ) : A D 0 p = ⊥ := by
  rw [A, Nat.sub_zero, FilTot_top, bot_inf_eq]

theorem A_full (p : ℕ) : A D (p + 1) p = zigTarget D p := by
  rw [A, Nat.sub_self, FilTot_zero, top_inf_eq]

def zigOut (p : ℕ) : Tot D p →ₗ[R] D.C (p + 1) 0 :=
  LinearMap.proj (R := R)
      (φ := fun j : Diag (p + 1) => D.C j.1.1 j.1.2)
      (edgeSlot (p + 1)) ∘ₗ
    dTot D p

theorem zigOut_apply (p : ℕ) (b : Tot D p) :
    zigOut D p b = D.dH p 0 (b (edgeSlot p)) := by
  change dTot D p b ⟨(p + 1, 0), by omega⟩ = _
  rw [dTot_apply_succ_zero]

theorem dTot_eq_edgeSingle_zigOut (p : ℕ) (b : Tot D p)
    (hb : b ∈ zigTarget D p) :
    dTot D p b
      = edgeSingle D (p + 1) (zigOut D p b) := by
  have hbF : dTot D p b ∈ FilTot D (p + 1) (p + 1) := hb
  exact congrArg Subtype.val ((edgeProj D (p + 1)).left_inv ⟨_, hbF⟩).symm

theorem zigOut_mem_KerHV (p : ℕ) (b : Tot D p)
    (hb : b ∈ zigTarget D p) :
    zigOut D p b ∈ KerHV D (p + 1) := by
  have hker : dTot D p b ∈ LinearMap.ker (dTot D (p + 1)) :=
    LinearMap.mem_ker.mpr (LinearMap.congr_fun (dTot_comp_dTot D p) b)
  have := edge_ker_fwd D (p + 1) _ hb hker
  rwa [show (dTot D p b) (edgeSlot (p + 1))
    = zigOut D p b from rfl] at this

def B (r p : ℕ) : Submodule R (E₂I D (p + 1) 0) :=
  Submodule.map
    ((toE₂ D (p + 1)) ∘ₗ
      LinearMap.codRestrict (KerHV D (p + 1))
        ((zigOut D p).comp (zigTarget D p).subtype)
        (fun b => zigOut_mem_KerHV D p b.1 b.2))
    ((A D r p).comap (zigTarget D p).subtype)

theorem B_mono (p : ℕ) : Monotone fun r => B D r p := fun _ _ h =>
  Submodule.map_mono (Submodule.comap_mono (A_mono D p h))

theorem B_zero (p : ℕ) : B D 0 p = ⊥ := by
  rw [B, A_zero, Submodule.comap_bot, Submodule.ker_subtype,
    Submodule.map_bot]

theorem A_inter_FilTot (r p : ℕ) (hr : 1 ≤ r) :
    A D r p ⊓ FilTot D (p + 2 - r) p = A D (r - 1) p := by
  unfold A
  rw [inf_right_comm, inf_eq_right.mpr
      (FilTot_antitone D p (by omega : p + 1 - r ≤ p + 2 - r)),
    show p + 1 - (r - 1) = p + 2 - r from by omega]

theorem θ_mem_ker_dV (p a q : ℕ) (haq : a + q = p) (ha : a ≤ p - q)
    (b : Tot D p) (hbF : b ∈ FilTot D a p)
    (hbT : b ∈ zigTarget D p) :
    D.dV a q (b ⟨(a, q), haq⟩) = 0 := by
  have hF := (mem_FilTot D _).mp hbF
  have hT := (mem_FilTot D _).mp (Submodule.mem_comap.mp hbT)
  match a, haq, hF with
  | 0, haq, hF =>
    have h0 : dTot D p b ⟨(0, q + 1), by omega⟩ = 0 :=
      hT ⟨(0, q + 1), by omega⟩ p.succ_pos
    rwa [dTot_apply_zero_succ] at h0
  | a' + 1, haq, hF =>
    have hlt1 : (a' + 1 : ℕ) < p + 1 := by omega
    have h0 : dTot D p b ⟨(a' + 1, q + 1), by omega⟩ = 0 :=
      hT ⟨(a' + 1, q + 1), by omega⟩ hlt1
    have hFlt : (a' : ℕ) < a' + 1 := Nat.lt_succ_self a'
    rw [dTot_apply_succ_succ, hF ⟨(a', q + 1), by omega⟩ hFlt,
      map_zero, zero_add] at h0
    exact (neg_one_pow_zsmul_eq_zero (a' + 1) _).mp h0

theorem toE₂_dH_kerV (p : ℕ) (y : D.C p 0) (hy : y ∈ LinearMap.ker (D.dV p 0)) :
    toE₂ D (p + 1)
      ⟨D.dH p 0 y, LinearMap.mem_ker.mpr (LinearMap.congr_fun (D.dH_sq p 0) y),
        LinearMap.mem_ker.mpr (by
          rw [← LinearMap.comp_apply, D.dHV_comm, LinearMap.comp_apply,
            LinearMap.mem_ker.mp hy, map_zero])⟩ = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  refine Submodule.mem_comap.mpr ⟨(colB D p 0).mkQ ⟨y, hy⟩, ?_⟩
  simp only [Submodule.coe_subtype, LinearMap.codRestrict_apply]
  exact congrArg (colB D (p + 1) 0).mkQ (Subtype.ext rfl)

theorem B_one (p : ℕ) : B D 1 p = ⊥ := by
  refine le_antisymm (fun z hz => ?_) bot_le
  simp only [B, Submodule.mem_map, Submodule.mem_comap] at hz
  obtain ⟨⟨b, hbT⟩, hbA, rfl⟩ := hz
  have hbV : D.dV p 0 (b (edgeSlot p)) = 0 :=
    θ_mem_ker_dV D p p 0 (by omega) (by omega) b hbA.1 hbA.2
  refine (Submodule.mem_bot R).mpr ?_
  have hgoal := toE₂_dH_kerV D p _ (LinearMap.mem_ker.mpr hbV)
  refine Eq.trans ?_ hgoal
  exact congrArg (toE₂ D (p + 1))
    (Subtype.ext (zigOut_apply D p b))

theorem zigzag_dH (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (b : Tot D p) (hbT : b ∈ zigTarget D p) :
    D.dH a (q' + 1) (b ⟨(a, q' + 1), haq⟩)
      = ((-1 : ℤ) ^ a) • D.dV (a + 1) q' (b ⟨(a + 1, q'), by omega⟩) := by
  have hT := (mem_FilTot D _).mp (Submodule.mem_comap.mp hbT)
  have hlt1 : (a + 1 : ℕ) < p + 1 := by omega
  have h0 : dTot D p b ⟨(a + 1, q' + 1), by omega⟩ = 0 :=
    hT ⟨(a + 1, q' + 1), by omega⟩ hlt1
  rw [dTot_apply_succ_succ] at h0
  have hres := eq_neg_of_add_eq_zero_left h0
  rwa [← neg_one_smul ℤ ((_ : ℤ)^_ • _), smul_smul,
    show (-1 : ℤ) * (-1)^(a+1) = (-1)^a from by ring] at hres

theorem θ_dH_mem_colB (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (b : Tot D p) (hbT : b ∈ zigTarget D p)
    (hbV : D.dV a (q' + 1) (b ⟨(a, q' + 1), haq⟩) = 0) :
    (⟨D.dH a (q' + 1) (b ⟨(a, q' + 1), haq⟩), LinearMap.mem_ker.mpr (by
        rw [← LinearMap.comp_apply, D.dHV_comm, LinearMap.comp_apply, hbV, map_zero])⟩
      : ↥(LinearMap.ker (D.dV (a + 1) (q' + 1))))
        ∈ colB D (a + 1) (q' + 1) := by
  refine Submodule.mem_comap.mpr ?_
  simp only [Submodule.coe_subtype, LinearMap.mem_range]
  exact ⟨((-1 : ℤ) ^ a) • b ⟨(a + 1, q'), by omega⟩, by
    rw [map_zsmul, ← zigzag_dH D p a q' haq b hbT]⟩

abbrev η (p : ℕ) :
    ↥(zigTarget D p) →ₗ[R] E₂I D (p + 1) 0 :=
  (toE₂ D (p + 1)) ∘ₗ
    LinearMap.codRestrict (KerHV D (p + 1))
      ((zigOut D p).comp (zigTarget D p).subtype)
      (fun b => zigOut_mem_KerHV D p b.1 b.2)

abbrev totSingle {n : ℕ} (i : Diag n)
    (v : D.C i.1.1 i.1.2) : Tot D n :=
  Pi.single (M := fun j : Diag n => D.C j.1.1 j.1.2) i v

theorem totSingle_mem_FilTot {n : ℕ} (i : Diag n)
    (v : D.C i.1.1 i.1.2) : totSingle D i v ∈ FilTot D i.1.1 n := by
  refine (mem_FilTot D _).mpr fun j hj => ?_
  refine Pi.single_eq_of_ne (M := fun j : Diag n => D.C j.1.1 j.1.2) ?_ v
  intro heq; rw [heq] at hj; exact lt_irrefl _ hj

theorem dTot_totSingle_col_same {n a q : ℕ} (haq : a + q = n) (v : D.C a q) :
    dTot D n (totSingle D ⟨(a, q), haq⟩ v) ⟨(a, q + 1), by omega⟩
      = ((-1 : ℤ) ^ a) • D.dV a q v := by
  match a, haq with
  | 0, haq =>
    rw [dTot_apply_zero_succ, pow_zero, one_smul]
    exact congrArg _ (Pi.single_eq_same _ _)
  | a' + 1, haq =>
    rw [dTot_apply_succ_succ,
      show totSingle D ⟨(a' + 1, q), haq⟩ v ⟨(a', q + 1), by omega⟩ = 0 from
        Pi.single_eq_of_ne (M := fun j : Diag n => D.C j.1.1 j.1.2)
          (fun h => by injection (congrArg Subtype.val h) with h1; omega) _,
      map_zero, zero_add]
    exact congrArg _ (congrArg _ (Pi.single_eq_same _ _))

theorem dTot_totSingle_col_succ {n a q : ℕ} (haq : a + q = n) (v : D.C a q) :
    dTot D n (totSingle D ⟨(a, q), haq⟩ v) ⟨(a + 1, q), by omega⟩
      = D.dH a q v := by
  match q, haq with
  | 0, haq =>
    rw [dTot_apply_succ_zero]
    exact congrArg _ (Pi.single_eq_same _ _)
  | q'' + 1, haq =>
    rw [dTot_apply_succ_succ,
      show totSingle D ⟨(a, q'' + 1), haq⟩ v ⟨(a + 1, q''), by omega⟩ = 0 from
        Pi.single_eq_of_ne (M := fun j : Diag n => D.C j.1.1 j.1.2)
          (fun h => by injection (congrArg Subtype.val h) with h1; omega) _,
      map_zero, smul_zero, add_zero]
    exact congrArg _ (Pi.single_eq_same _ _)

theorem sub_dTot_mem_zigTarget (p' : ℕ) (b : Tot D (p' + 1))
    (hbT : b ∈ zigTarget D (p' + 1)) (w : Tot D p') :
    b - dTot D p' w ∈ zigTarget D (p' + 1) := by
  refine Submodule.mem_comap.mpr ?_
  rw [map_sub, show dTot D (p' + 1) (dTot D p' w) = 0 from
    LinearMap.congr_fun (dTot_comp_dTot D p') w, sub_zero]
  exact hbT

theorem zigOut_sub_dTot (p' : ℕ) (b : Tot D (p' + 1))
    (w : Tot D p') :
    zigOut D (p' + 1) (b - dTot D p' w)
      = zigOut D (p' + 1) b := by
  rw [map_sub, sub_eq_self]
  change dTot D (p' + 1) (dTot D p' w)
    (edgeSlot (p' + 1 + 1)) = 0
  rw [← LinearMap.comp_apply, dTot_comp_dTot]; rfl

theorem mem_FilTot_succ_iff {p a q : ℕ} (haq : a + q = p)
    (c : Tot D p) :
    c ∈ FilTot D (a + 1) p
      ↔ c ∈ FilTot D a p ∧ c ⟨(a, q), haq⟩ = 0 := by
  simp only [mem_FilTot]
  refine ⟨fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨(a, q), haq⟩ (Nat.lt_succ_self a)⟩,
    fun ⟨hF, h0⟩ i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
  · exact hF i hlt
  · obtain ⟨⟨a', q'⟩, haq'⟩ := i
    obtain rfl : a' = a := heq
    obtain rfl : q' = q := by omega
    exact h0

def ψ₁ (p a q' : ℕ) (haq : a + (q' + 1) = p) :
    ↥(FilTot D a p ⊓ zigTarget D p)
      →ₗ[R] ↥(LinearMap.ker (D.dV a (q' + 1))) :=
  LinearMap.codRestrict _
    ((LinearMap.proj (R := R)
        (φ := fun j : Diag p => D.C j.1.1 j.1.2) ⟨(a, q' + 1), haq⟩).comp
      (FilTot D a p ⊓ zigTarget D p).subtype)
    (fun b => LinearMap.mem_ker.mpr
      (θ_mem_ker_dV D p a (q' + 1) haq
        (le_of_eq (by omega : a = p - (q' + 1))) b.1 b.2.1 b.2.2))

def ψ (p a q' : ℕ) (haq : a + (q' + 1) = p) :
    ↥(FilTot D a p ⊓ zigTarget D p)
      →ₗ[R] E₂I D a (q' + 1) :=
  (E₂IB D a (q' + 1)).mkQ ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (colHdH D a (q' + 1)))
      ((colB D a (q' + 1)).mkQ ∘ₗ ψ₁ D p a q' haq)
      (fun b => by
        refine LinearMap.mem_ker.mpr ?_
        change Submodule.mapQ _ _ _ _ (Submodule.Quotient.mk _) = 0
        rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
        exact θ_dH_mem_colB D p a q' haq b.1 b.2.2
          (LinearMap.mem_ker.mp (ψ₁ D p a q' haq b).2))

theorem ψ_eq_zero_iff (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (b : ↥(FilTot D a p ⊓ zigTarget D p)) :
    ψ D p a q' haq b = 0
      ↔ (⟨(colB D a (q' + 1)).mkQ (ψ₁ D p a q' haq b), by
            refine LinearMap.mem_ker.mpr ?_
            change Submodule.mapQ _ _ _ _ (Submodule.Quotient.mk _) = 0
            rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
            exact θ_dH_mem_colB D p a q' haq b.1 b.2.2
              (LinearMap.mem_ker.mp (ψ₁ D p a q' haq b).2)⟩
          : ↥(LinearMap.ker (colHdH D a (q' + 1))))
        ∈ E₂IB D a (q' + 1) := by
  exact Submodule.Quotient.mk_eq_zero _

theorem η_mem_B_of_zigOut_eq (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (bT : ↥(zigTarget D p)) (c : Tot D p)
    (hcF : c ∈ FilTot D (a + 1) p) (hcT : c ∈ zigTarget D p)
    (hcO : zigOut D p c = zigOut D p bT.1) :
    η D p bT ∈ B D (q' + 1) p := by
  refine ⟨⟨c, hcT⟩, Submodule.mem_comap.mpr ⟨?_, hcT⟩,
    congrArg (toE₂ D (p + 1)) (Subtype.ext hcO)⟩
  exact (show p + 1 - (q' + 1) = a + 1 from by omega) ▸ hcF

theorem core_mem_B_pred (p a q' : ℕ) (haq : a + (q' + 1) = p)
    (b : ↥(FilTot D a p ⊓ zigTarget D p))
    (hψ0 : ψ D p a q' haq b = 0) :
    η D p ⟨b.1, b.2.2⟩ ∈ B D (q' + 1) p := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have haq' : a + q' = p' := by omega
  match a, haq, haq', b, hψ0 with
  | 0, haq, haq', b, hψ0 =>
    have hψ0' := (ψ_eq_zero_iff D (p' + 1) 0 q' haq b).mp hψ0
    have hcolB : ψ₁ D (p' + 1) 0 q' haq b ∈ colB D 0 (q' + 1) :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val ((Submodule.mem_bot R).mp hψ0'))
    obtain ⟨z', hz'⟩ := hcolB
    let w : Tot D p' := totSingle D ⟨(0, q'), haq'⟩ z'
    refine η_mem_B_of_zigOut_eq D (p' + 1) 0 q' haq ⟨b.1, b.2.2⟩
      (b.1 - dTot D p' w) ?_
      (sub_dTot_mem_zigTarget D p' b.1 b.2.2 w)
      (zigOut_sub_dTot D p' b.1 w)
    refine (mem_FilTot_succ_iff D haq _).mpr
      ⟨(mem_FilTot D _).mpr fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    have hdTw : dTot D p' w ⟨(0, q' + 1), by omega⟩
        = b.1 ⟨(0, q' + 1), haq⟩ := by
      rw [dTot_totSingle_col_same D haq' z', pow_zero, one_smul]; exact hz'
    exact sub_eq_zero.mpr hdTw.symm
  | a'' + 1, haq, haq', b, hψ0 =>
    have hψ0' := (ψ_eq_zero_iff D (p' + 1) (a'' + 1) q' haq b).mp hψ0
    obtain ⟨wc, hwc⟩ := hψ0'
    obtain ⟨y', rfl⟩ := (colB D a'' (q' + 1)).mkQ_surjective wc
    have hxdH : ψ₁ D (p' + 1) (a'' + 1) q' haq b
          - (D.dH a'' (q' + 1)).restrict
              (fun v hv => LinearMap.mem_ker.mpr (by
                rw [← LinearMap.comp_apply, D.dHV_comm, LinearMap.comp_apply,
                  LinearMap.mem_ker.mp hv, map_zero])) y'
        ∈ colB D (a'' + 1) (q' + 1) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact hwc.symm
    obtain ⟨z', hz'⟩ := hxdH
    have hz'' : D.dV (a'' + 1) q' z'
        = b.1 ⟨(a'' + 1, q' + 1), haq⟩ - D.dH a'' (q' + 1) y'.1 := hz'
    let w₁ : Tot D p' :=
      totSingle D ⟨(a'' + 1, q'), haq'⟩ (((-1 : ℤ) ^ (a'' + 1)) • z')
    set b' := b.1 - dTot D p' w₁ with hb'_def
    have hb'T : b' ∈ zigTarget D (p' + 1) :=
      sub_dTot_mem_zigTarget D p' b.1 b.2.2 w₁
    have hb'F : b' ∈ FilTot D (a'' + 1) (p' + 1) := by
      refine Submodule.sub_mem _ b.2.1 ?_
      exact dTot_FilTot_le D (a'' + 1) p'
        ⟨w₁, totSingle_mem_FilTot D ⟨(a'' + 1, q'), haq'⟩ _, rfl⟩
    have hb'slot : b' ⟨(a'' + 1, q' + 1), haq⟩ = D.dH a'' (q' + 1) y'.1 := by
      have hdTw₁ : dTot D p' w₁ ⟨(a'' + 1, q' + 1), by omega⟩
          = b.1 ⟨(a'' + 1, q' + 1), haq⟩ - D.dH a'' (q' + 1) y'.1 := by
        rw [dTot_totSingle_col_same D haq' _, map_zsmul, smul_smul, ← pow_add,
          show ((-1 : ℤ) ^ (a'' + 1 + (a'' + 1))) = 1 from
            Even.neg_one_pow ⟨a'' + 1, rfl⟩, one_smul, hz'']
      change b.1 ⟨(a'' + 1, q' + 1), haq⟩
          - dTot D p' w₁ ⟨(a'' + 1, q' + 1), haq⟩ = _
      rw [hdTw₁, sub_sub_cancel]
    have haq2 : a'' + (q' + 1) = p' := by omega
    have haq3 : a'' + (q' + 2) = p' + 1 := by omega
    let w₂ : Tot D p' :=
      totSingle D ⟨(a'', q' + 1), haq2⟩ y'.1
    refine η_mem_B_of_zigOut_eq D (p' + 1) (a'' + 1) q' haq ⟨b.1, b.2.2⟩
      (b' - dTot D p' w₂) ?_
      (sub_dTot_mem_zigTarget D p' b' hb'T w₂)
      ((zigOut_sub_dTot D p' b' w₂).trans
        (zigOut_sub_dTot D p' b.1 w₁))
    refine (mem_FilTot_succ_iff D haq _).mpr ⟨?_, ?_⟩
    · refine (mem_FilTot_succ_iff D haq3 _).mpr ⟨?_, ?_⟩
      · refine Submodule.sub_mem _
          (FilTot_antitone D (p' + 1) (Nat.le_succ a'') hb'F) ?_
        exact dTot_FilTot_le D a'' p'
          ⟨w₂, totSingle_mem_FilTot D ⟨(a'', q' + 1), haq2⟩ _, rfl⟩
      · have hb'0 : b' ⟨(a'', q' + 2), haq3⟩ = 0 :=
          (mem_FilTot D _).mp hb'F ⟨(a'', q' + 2), haq3⟩ (Nat.lt_succ_self a'')
        change b' ⟨(a'', q' + 2), haq3⟩
            - dTot D p' w₂ ⟨(a'', q' + 2), haq3⟩ = 0
        rw [hb'0, dTot_totSingle_col_same D haq2 y'.1,
          LinearMap.mem_ker.mp y'.2, smul_zero, sub_self]
    · change b' ⟨(a'' + 1, q' + 1), haq⟩
          - dTot D p' w₂ ⟨(a'' + 1, q' + 1), haq⟩ = 0
      rw [hb'slot, dTot_totSingle_col_succ D haq2 y'.1, sub_self]

def φ (p a q' : ℕ) (haq : a + (q' + 1) = p) :
    ↥(FilTot D a p ⊓ zigTarget D p) →ₗ[R]
      ↥(B D (q' + 2) p)
        ⧸ (B D (q' + 1) p).comap (B D (q' + 2) p).subtype :=
  Submodule.mkQ _ ∘ₗ
    LinearMap.codRestrict (B D (q' + 2) p)
      ((η D p).comp
        (Submodule.inclusion (inf_le_right :
          FilTot D a p ⊓ zigTarget D p ≤ zigTarget D p)))
      (fun b => ⟨⟨b.1, b.2.2⟩, Submodule.mem_comap.mpr
        ⟨(show p + 1 - (q' + 2) = a from by omega) ▸ b.2.1, b.2.2⟩, rfl⟩)

theorem B_gr_subquot (p a q' : ℕ) (haq : a + (q' + 1) = p) :
    ∃ s : SubQuot R (E₂I D a (q' + 1)),
      Nonempty ((↥(B D (q' + 2) p)
          ⧸ (B D (q' + 1) p).comap (B D (q' + 2) p).subtype)
        ≃ₗ[R] s.carrier) := by
  set f := ψ D p a q' haq
  set g := φ D p a q' haq
  have hker : LinearMap.ker f ≤ LinearMap.ker g := fun b hb =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_comap.mpr
      (core_mem_B_pred D p a q' haq b (LinearMap.mem_ker.mp hb))))
  have hg : Function.Surjective g := (Submodule.mkQ_surjective _).comp fun ⟨z, hz⟩ => by
    obtain ⟨c, hcA, rfl⟩ := hz
    exact ⟨⟨c.1, (show p + 1 - (q' + 2) = a from by omega) ▸ (Submodule.mem_comap.mp hcA).1,
      c.2⟩, Subtype.ext rfl⟩
  let g' : ↥(LinearMap.range f) →ₗ[R] _ :=
    ((LinearMap.ker f).liftQ g hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hg' : Function.Surjective g' := fun y => by
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨f.quotKerEquivRange (Submodule.Quotient.mk x), by
      simp only [g', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Submodule.liftQ_apply]⟩
  exact ⟨⟨LinearMap.range f, (LinearMap.ker g').map (LinearMap.range f).subtype,
    Submodule.map_subtype_le _ _⟩,
    ⟨(LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hg')).symm ≪≫ₗ
      g'.quotKerEquivRange.symm ≪≫ₗ
      (Submodule.quotEquivOfEq _ _
        (Submodule.comap_map_eq_of_injective
          (LinearMap.range f).injective_subtype (LinearMap.ker g'))).symm⟩⟩

end ZigZag

section Bfilt

variable {R : Type u} [CommRing R] (D : Bounded R)

def Bfilt : ∀ p', Fin (D.N + 1) → Submodule R (E₂I D p' 0)
  | 0, _ => ⊥
  | p + 1, i => B D (i.1 + 1) p

theorem Bfilt_gr (p' : ℕ) (i : Fin D.N) :
    ∃ a q, 1 ≤ q ∧ ∃ s : SubQuot R (E₂I D a q),
      Nonempty ((↥(Bfilt D p' i.succ)
          ⧸ (Bfilt D p' i.castSucc).comap (Bfilt D p' i.succ).subtype)
        ≃ₗ[R] s.carrier) := by
  match p' with
  | 0 =>
    have : Subsingleton ↥(Bfilt D 0 i.succ) :=
      show Subsingleton ↥(⊥ : Submodule R _) from inferInstance
    exact ⟨0, 1, le_refl 1, ⟨⊥, ⊥, le_refl ⊥⟩,
      ⟨leOfSubsingleton R _ _⟩⟩
  | p + 1 =>
    rcases le_or_gt (i.1 + 1) p with hip | hip
    · exact ⟨p - i.1 - 1, i.1 + 1, Nat.succ_pos _,
        B_gr_subquot D p (p - i.1 - 1) i.1 (by omega)⟩
    · have hle : B D (i.1 + 2) p ≤ B D (i.1 + 1) p := by
        refine Submodule.map_mono (Submodule.comap_mono ?_)
        change FilTot D (p + 1 - (i.1 + 2)) p ⊓ _
          ≤ FilTot D (p + 1 - (i.1 + 1)) p ⊓ _
        rw [show p + 1 - (i.1 + 2) = 0 from by omega,
          show p + 1 - (i.1 + 1) = 0 from by omega]
      have : Subsingleton (↥(Bfilt D (p + 1) i.succ)
          ⧸ (Bfilt D (p + 1) i.castSucc).comap
              (Bfilt D (p + 1) i.succ).subtype) := by
        refine Subsingleton.intro fun x y => ?_
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [Submodule.Quotient.eq]
        exact Submodule.mem_comap.mpr (hle (Submodule.sub_mem _ x.2 y.2))
      exact ⟨0, 1, le_refl 1, ⟨⊥, ⊥, le_refl ⊥⟩,
        ⟨leOfSubsingleton R _ _⟩⟩

end Bfilt

section Hfilt

variable {R : Type u} [CommRing R] (D : Bounded R)

def Einf : ∀ p q, SubQuot R (E₂I D p q)
  | p, 0 => ⟨⊤, Bfilt D p (Fin.last D.N), le_top⟩
  | _, _ + 1 => ⟨⊤, ⊤, le_refl ⊤⟩

def τ (p : ℕ) : ↥(KerHV D p) →ₗ[R] ↥(FilH D p p) :=
  LinearMap.codRestrict _
    ((HTotB D p).mkQ ∘ₗ
      LinearMap.codRestrict (LinearMap.ker (dTot D p))
        ((LinearMap.single R (fun j : Diag p => D.C j.1.1 j.1.2)
            (edgeSlot p)).comp (KerHV D p).subtype)
        (fun x => edge_ker_rev D p x.1 x.2.1 x.2.2))
    (fun x => ⟨⟨_, edge_ker_rev D p x.1 x.2.1 x.2.2⟩,
      Submodule.mem_comap.mpr (edgeSingle_mem_FilTot D p x.1), rfl⟩)

theorem dTot_edgeSingle_of_ker_dV (p' : ℕ) (y : D.C p' 0)
    (hy : y ∈ LinearMap.ker (D.dV p' 0)) :
    dTot D p' (edgeSingle D p' y)
      = edgeSingle D (p' + 1) (D.dH p' 0 y) := by
  have hdF : dTot D p' (edgeSingle D p' y)
      ∈ FilTot D (p' + 1) (p' + 1) := by
    refine (mem_FilTot_succ_iff D (show p' + 1 = p' + 1 from rfl) _).mpr
      ⟨dTot_FilTot_le D p' p'
        ⟨_, edgeSingle_mem_FilTot D p' y, rfl⟩, ?_⟩
    rw [dTot_totSingle_col_same D (Nat.add_zero p') y,
      LinearMap.mem_ker.mp hy, smul_zero]
  refine funext fun i => ?_
  rcases eq_or_ne i (edgeSlot (p' + 1)) with rfl | hi
  · rw [show edgeSingle D (p' + 1) (D.dH p' 0 y) (edgeSlot (p' + 1))
        = D.dH p' 0 y from Pi.single_eq_same _ _]
    exact dTot_totSingle_col_succ D (Nat.add_zero p') y
  · exact ((mem_FilTot D _).mp hdF i (Diag_col_lt_of_ne i hi)).trans
      (Pi.single_eq_of_ne
        (M := fun j : Diag (p' + 1) => D.C j.1.1 j.1.2) hi _).symm

def σ (p : ℕ) :
    ↥(KerHV D p) →ₗ[R] (Einf D p 0).carrier :=
  (Submodule.mkQ _).comp (LinearMap.codRestrict _ (toE₂ D p) (fun _ => trivial))

def FilH_edge_iso (p : ℕ) :
    ↥(FilH D p p) ≃ₗ[R] (Einf D p 0).carrier := by
  have hτs : Function.Surjective (τ D p) := by
    rintro ⟨_, c, hcS, rfl⟩
    have hcF : c.1 ∈ FilTot D p p := Submodule.mem_comap.mp hcS
    refine ⟨⟨c.1 (edgeSlot p), edge_ker_fwd D p c.1 hcF c.2⟩,
      Subtype.ext (congrArg (HTotB D p).mkQ (Subtype.ext
        (show edgeSingle D p (c.1 (edgeSlot p)) = c.1 from
          congrArg Subtype.val ((edgeProj D p).left_inv ⟨c.1, hcF⟩))))⟩
  have hσs : Function.Surjective (σ D p) :=
    (Submodule.mkQ_surjective _).comp fun z =>
      (toE₂_surjective D p z.1).imp fun x hx => Subtype.ext hx
  have hστ : LinearMap.ker (σ D p) ≤ LinearMap.ker (τ D p) := by
    intro x hx
    have hxσ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hx)
    have hxB : toE₂ D p x ∈ Bfilt D p (Fin.last D.N) :=
      Submodule.mem_comap.mp hxσ
    refine LinearMap.mem_ker.mpr (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr ?_))
    clear hx hxσ
    match p, x, hxB with
    | 0, x, hxB =>
      have hx1 := (Submodule.Quotient.mk_eq_zero _).mp ((Submodule.mem_bot R).mp hxB)
      have hx2 : x.1 = 0 := congrArg Subtype.val ((Submodule.mem_bot R).mp
        ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hx1)))
      refine (Submodule.mem_bot R).mpr (Subtype.ext ?_)
      change edgeSingle D 0 x.1 = 0
      rw [hx2]; exact Pi.single_zero _
    | p' + 1, x, hxB =>
      obtain ⟨⟨w, hwT⟩, _, hwη⟩ := hxB
      have hxw : toE₂ D (p' + 1)
          (x - ⟨zigOut D p' w, zigOut_mem_KerHV D p' w hwT⟩) = 0 := by
        rw [map_sub, sub_eq_zero]; exact hwη.symm
      obtain ⟨yc, hyc⟩ := (Submodule.Quotient.mk_eq_zero _).mp hxw
      obtain ⟨y, rfl⟩ := (colB D p' 0).mkQ_surjective yc
      have hdHy : D.dH p' 0 y.1 = x.1 - zigOut D p' w :=
        congrArg Subtype.val (congrArg (colH0_equiv D (p' + 1)) hyc)
      refine ⟨w + edgeSingle D p' y.1, ?_⟩
      change dTot D p' (w + edgeSingle D p' y.1)
        = edgeSingle D (p' + 1) x.1
      rw [map_add, dTot_eq_edgeSingle_zigOut D p' w hwT,
        dTot_edgeSingle_of_ker_dV D p' y.1 y.2, hdHy,
        ← Pi.single_add, add_sub_cancel]
  have hτσ : LinearMap.ker (τ D p) ≤ LinearMap.ker (σ D p) := by
    intro x hx
    have hxB : (⟨edgeSingle D p x.1, edge_ker_rev D p x.1 x.2.1 x.2.2⟩
        : ↥(LinearMap.ker (dTot D p))) ∈ HTotB D p :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
    refine LinearMap.mem_ker.mpr
      ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_comap.mpr ?_))
    change toE₂ D p x ∈ Bfilt D p (Fin.last D.N)
    clear hx
    match p, x, hxB with
    | 0, x, hxB =>
      have h0 : edgeSingle D 0 x.1 = 0 :=
        congrArg Subtype.val ((Submodule.mem_bot R).mp hxB)
      have hx0 : x.1 = 0 := by
        have := congrFun h0 (edgeSlot 0)
        simpa only [edgeSingle, Pi.single_eq_same, Pi.zero_apply] using this
      exact (Submodule.mem_bot R).mpr (by rw [show x = 0 from Subtype.ext hx0, map_zero])
    | p' + 1, x, hxB =>
      rcases le_or_gt D.N (p' + 1) with hNp | hNp
      · have : Subsingleton (D.C (p' + 1) 0) := D.hBound (p' + 1) 0 (Or.inl hNp)
        rw [show x = 0 from Subsingleton.elim _ _, map_zero]; exact Submodule.zero_mem _
      · obtain ⟨w, hw⟩ := hxB
        have hw' : dTot D p' w = edgeSingle D (p' + 1) x.1 := hw
        have hwT : w ∈ zigTarget D p' :=
          Submodule.mem_comap.mpr (hw' ▸ edgeSingle_mem_FilTot D (p' + 1) x.1)
        have hwx : zigOut D p' w = x.1 := by
          have := congrFun hw' (edgeSlot (p' + 1))
          simp only [edgeSingle, Pi.single_eq_same] at this
          exact this
        refine ⟨⟨w, hwT⟩, Submodule.mem_comap.mpr ⟨?_, hwT⟩,
          congrArg (toE₂ D (p' + 1)) (Subtype.ext hwx)⟩
        change w ∈ FilTot D (p' + 1 - ((Fin.last D.N).1 + 1)) p'
        rw [Fin.val_last, show p' + 1 - (D.N + 1) = 0 from by omega,
          FilTot_zero]
        exact Submodule.mem_top
  exact ((LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hτs)).symm ≪≫ₗ
      (τ D p).quotKerEquivRange.symm) ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ (le_antisymm hτσ hστ)) ≪≫ₗ
    ((σ D p).quotKerEquivRange ≪≫ₗ
      LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hσs))

def Hfilt (n : ℕ) (k : Fin (D.N + 2)) : Submodule R (HTot D n) :=
  if D.N ≤ n then (if (k : ℕ) = 0 then ⊥ else ⊤)
  else (if (k : ℕ) ≤ n then ⊥ else if (k : ℕ) = n + 1 then FilH D n n else ⊤)

theorem Hfilt_gr (p : Fin (D.N + 1)) :
    Nonempty (((Hfilt D (↑p) p.succ)
        ⧸ (Hfilt D (↑p) p.castSucc).comap (Hfilt D (↑p) p.succ).subtype)
      ≃ₗ[R] (Einf D (↑p) 0).carrier) := by
  have hps : ((p.succ : Fin (D.N + 2)) : ℕ) = (↑p : ℕ) + 1 := rfl
  have hpc : ((p.castSucc : Fin (D.N + 2)) : ℕ) = (↑p : ℕ) := rfl
  rcases Nat.lt_or_ge (↑p : ℕ) D.N with hpN | hpN
  · have h1 : Hfilt D (↑p) p.succ = FilH D (↑p) (↑p) := by
      unfold Hfilt
      rw [hps, ite_eq_right (Nat.not_le.mpr hpN), ite_eq_right (by omega : ¬ (↑p : ℕ) + 1 ≤ ↑p),
        ite_eq_left rfl]
    have h0 : Hfilt D (↑p) p.castSucc = ⊥ := by
      unfold Hfilt
      rw [hpc, ite_eq_right (Nat.not_le.mpr hpN), ite_eq_left (le_refl (↑p : ℕ))]
    refine ⟨?_ ≪≫ₗ FilH_edge_iso D (↑p)⟩
    exact (Submodule.quotEquivOfEqBot _ (by rw [h0, Submodule.comap_bot, Submodule.ker_subtype]))
      ≪≫ₗ LinearEquiv.ofEq _ _ h1
  · have : Subsingleton (E₂I D (↑p) 0) :=
      have : Subsingleton (D.C (↑p) 0) := D.hBound (↑p) 0 (Or.inl hpN)
      inferInstance
    have : Subsingleton (↥(Hfilt D (↑p) p.succ)
        ⧸ (Hfilt D (↑p) p.castSucc).comap
            (Hfilt D (↑p) p.succ).subtype) := by
      rcases Nat.eq_zero_or_pos D.N with hN0 | hN0
      · have : Subsingleton (HTot D (↑p)) := by
          have : Subsingleton (Tot D (↑p)) :=
            ⟨fun f g => funext fun i =>
              @Subsingleton.elim _ (D.hBound i.1.1 i.1.2 (Or.inl (hN0.le.trans (Nat.zero_le
                _)))) _ _⟩
          infer_instance
        infer_instance
      · have hpN' : (↑p : ℕ) = D.N := le_antisymm (Nat.lt_succ_iff.mp p.2) hpN
        have h0 : Hfilt D (↑p) p.castSucc = ⊤ := by
          unfold Hfilt
          rw [hpc, ite_eq_left hpN, ite_eq_right (by omega : ¬ (↑p : ℕ) = 0)]
        rw [h0, Submodule.comap_top]; exact inferInstance
    exact ⟨leOfSubsingleton R _ _⟩

end Hfilt

theorem boundedSpectralSequence : BoundedSpectralSequence.{u} := by
  intro R _ D
  exact ⟨{
    Einf := Einf D
    hZ0 := fun _ => rfl
    Bfilt := Bfilt D
    Bfilt_mono := fun p' => match p' with
      | 0 => monotone_const
      | p + 1 => fun i j hij => B_mono D p (by omega : i.1 + 1 ≤ j.1 + 1)
    Bfilt_bot := fun p' => match p' with
      | 0 => rfl
      | p + 1 => B_one D p
    Bfilt_top := fun _ => rfl
    Bfilt_gr := Bfilt_gr D
    Hfilt := Hfilt D
    Hfilt_mono := fun n i j hij => by
      have hij' : (i : ℕ) ≤ (j : ℕ) := hij
      unfold Hfilt
      split_ifs <;> first | rfl | exact bot_le | exact le_top | omega
    Hfilt_bot := fun n => by
      have h0 : ((0 : Fin (D.N + 2)) : ℕ) = 0 := rfl
      change (if D.N ≤ n then _ else _) = ⊥
      rw [h0]; split_ifs with h1 h2 h3 <;> first | rfl | omega
    Hfilt_top := fun n => by
      have hl : ((Fin.last (D.N + 1) : Fin (D.N + 2)) : ℕ) = D.N + 1 := rfl
      change (if D.N ≤ n then _ else _) = ⊤
      rw [hl]
      by_cases h : D.N ≤ n
      · rw [ite_eq_left h, ite_eq_right (Nat.succ_ne_zero D.N)]
      · rw [ite_eq_right h, ite_eq_right (by omega : ¬ D.N + 1 ≤ n), ite_eq_right (by omega : ¬
        D.N + 1 = n + 1)]
    Hfilt_gr := Hfilt_gr D }⟩

end DoubleComplex

end
end DoubleComplex_boundedSpectralSequence
end Proofs
end HomologicalAlgebra
end Foundations
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.HomologicalAlgebra AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs.DoubleComplex_boundedSpectralSequence
universe u
theorem DoubleComplex.boundedSpectralSequence : DoubleComplex.BoundedSpectralSequence.{u} :=
  DoubleComplex_boundedSpectralSequence.DoubleComplex.boundedSpectralSequence
end
end ProofImplementation

end Src_DotTwoNeronPort271
