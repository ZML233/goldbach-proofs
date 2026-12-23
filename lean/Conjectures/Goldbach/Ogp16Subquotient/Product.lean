import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M003

noncomputable section
namespace Subq
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj
open MonoidalCategory CartesianMonoidalCategory
open scoped Classical

variable {K : Type} [Field K] (A B : AbelianVariety K)

open Limits in
theorem prod_integral : GeometricallyIntegral (pullback.fst A.toOver.hom B.toOver.hom ≫
    A.toOver.hom) := by
  constructor
  intro E _ y Z u v h
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.toOver.hom y)
  have t := h.of_bot' (IsPullback.of_hasPullback A.toOver.hom y)
  have : IsIntegral (pullback A.toOver.hom y) :=
    GeometricallyIntegral.geometrically_isIntegral y _ _ (.of_hasPullback _ _)
  exact AlgebraicGeometry.IsIntegral.of_isIso t.isoPullback.inv

abbrev abProd : AbelianVariety K where
  toOver := A.toOver ⊗ B.toOver
  grp := inferInstance
  proper := by dsimp; infer_instance
  integral := prod_integral A B

def leftIn : A.toOver ⟶ (abProd A B).toOver := lift (𝟙 _) 1
def rightIn : B.toOver ⟶ (abProd A B).toOver := lift 1 (𝟙 _)
def leftOut : (abProd A B).toOver ⟶ A.toOver := fst _ _
def rightOut : (abProd A B).toOver ⟶ B.toOver := snd _ _

theorem left_id : leftIn A B ≫ leftOut A B = 𝟙 _ := lift_fst .. 
theorem right_id : rightIn A B ≫ rightOut A B = 𝟙 _ := lift_snd ..

set_option maxHeartbeats 1200000 in
theorem leftIn_mul {T : Over (Spec (.of K))} (x y : T ⟶ A.toOver) :
    (x * y) ≫ leftIn A B = (x ≫ leftIn A B) * (y ≫ leftIn A B) := by
  change _ ≫ (lift (𝟙 A.toOver) (1 : A.toOver ⟶ B.toOver)) =
    (x ≫ lift (𝟙 _) 1) * (y ≫ lift (𝟙 _) 1)
  apply CartesianMonoidalCategory.hom_ext
  · refine Eq.trans ?_ (MonObj.mul_comp _ _ (fst A.toOver B.toOver)).symm
    simp [comp_one]
  · refine Eq.trans ?_ (MonObj.mul_comp _ _ (snd A.toOver B.toOver)).symm
    simp [comp_one]

set_option maxHeartbeats 1200000 in
theorem rightIn_mul {T : Over (Spec (.of K))} (x y : T ⟶ B.toOver) :
    (x * y) ≫ rightIn A B = (x ≫ rightIn A B) * (y ≫ rightIn A B) := by
  change _ ≫ (lift (1 : B.toOver ⟶ A.toOver) (𝟙 B.toOver)) =
    (x ≫ lift 1 (𝟙 _)) * (y ≫ lift 1 (𝟙 _))
  apply CartesianMonoidalCategory.hom_ext
  · refine Eq.trans ?_ (MonObj.mul_comp _ _ (fst A.toOver B.toOver)).symm
    simp [comp_one]
  · refine Eq.trans ?_ (MonObj.mul_comp _ _ (snd A.toOver B.toOver)).symm
    simp [comp_one]

theorem leftOut_mul {T : Over (Spec (.of K))} (x y : T ⟶ (abProd A B).toOver) :
    (x * y) ≫ leftOut A B = (x ≫ leftOut A B) * (y ≫ leftOut A B) :=
  mul_comp (M := A.toOver ⊗ B.toOver) x y (fst _ _)

theorem rightOut_mul {T : Over (Spec (.of K))} (x y : T ⟶ (abProd A B).toOver) :
    (x * y) ≫ rightOut A B = (x ≫ rightOut A B) * (y ≫ rightOut A B) :=
  mul_comp (M := A.toOver ⊗ B.toOver) x y (snd _ _)

def Pres {A B : AbelianVariety K} (w : A.toOver ⟶ B.toOver) : Prop :=
  ∀ (T : Over (Spec (.of K))) (x y : T ⟶ A.toOver),
    (x*y) ≫ w = (x ≫ w) * (y ≫ w)

variable {A B}

def induced {R : Type} [CommRing R] {i : K →+* R}
    {w : A.toOver ⟶ B.toOver} (h : Pres (A := A) (B := B) w) :
    A.points i →+ B.points i :=
  AddMonoidHom.mk' (fun x ↦ Additive.ofMul (Additive.toMul x ≫ w))
    (fun x y ↦ congrArg Additive.ofMul (h _ x.toMul y.toMul))

end Subq
end
