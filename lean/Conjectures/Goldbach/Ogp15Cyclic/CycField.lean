import Conjectures.Goldbach.Ogp15Cyclic.CycGeom

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj Limits
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F]

abbrev proj (K F : Type) [Field K] [Field F] [Algebra K F] :=
  Spec.map (CommRingCat.ofHom (algebraMap K F))

def changeField (A : AbelianVariety K) (F : Type) [Field F] [Algebra K F] :
    AbelianVariety F where
  toOver := (Over.pullback (proj K F)).obj A.toOver
  grp := Functor.grpObjObj
  proper := by dsimp; infer_instance
  integral := by dsimp; infer_instance

variable (A : AbelianVariety K)
variable {Y Z : Over (Spec (.of K))}

abbrev view (h : Y ⟶ specOver (algebraMap K F)) : Over (Spec (.of F)) :=
  Over.mk h.left

def unitMap (h : Y ⟶ specOver (algebraMap K F)) :
    view h ⟶ (Over.pullback (proj K F)).obj Y :=
  Over.homMk (pullback.lift (𝟙 _) h.left ((Category.id_comp _).trans (Over.w h).symm))
    (pullback.lift_snd ..)

def up (h : Y ⟶ specOver (algebraMap K F)) (x : Y ⟶ A.toOver) :
    view h ⟶ (changeField A F).toOver :=
  unitMap h ≫ (Over.pullback (proj K F)).map x

def down (h : Y ⟶ specOver (algebraMap K F)) (x : view h ⟶ (changeField A F).toOver) :
    Y ⟶ A.toOver :=
  Over.homMk (x.left ≫ pullback.fst A.toOver.hom (proj K F)) (by
    erw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ proj K F) (Over.w x)).trans (Over.w h))

theorem down_up (h : Y ⟶ specOver (algebraMap K F)) (x : Y ⟶ A.toOver) :
    down A h (up A h x) = x := by
  apply Over.OverMorphism.ext
  change (unitMap h ≫ (Over.pullback (proj K F)).map x).left ≫
    pullback.fst A.toOver.hom (proj K F) = x.left
  rw [Over.comp_left, Category.assoc]
  have eq : ((Over.pullback (proj K F)).map x).left ≫
      pullback.fst A.toOver.hom (proj K F) =
        pullback.fst Y.hom (proj K F) ≫ x.left :=
    pullback.lift_fst _ _ _
  have eq' : (unitMap h).left ≫ pullback.fst Y.hom (proj K F) = 𝟙 Y.left :=
    pullback.lift_fst _ _ _
  erw [eq, ← Category.assoc, eq', Category.id_comp]

theorem down_inj (h : Y ⟶ specOver (algebraMap K F)) : Function.Injective (down A h) := by
  intro x y he
  exact Over.OverMorphism.ext (pullback.hom_ext (congrArg Over.Hom.left he)
    ((Over.w x).trans (Over.w y).symm))

theorem up_down (h : Y ⟶ specOver (algebraMap K F)) (x : view h ⟶ (changeField A F).toOver) :
    up A h (down A h x) = x :=
  down_inj A h (down_up A h _)

theorem up_mul (h : Y ⟶ specOver (algebraMap K F)) (x y : Y ⟶ A.toOver) :
    up A h (x*y) = up A h x * up A h y := by
  unfold up
  erw [Functor.map_mul, MonObj.comp_mul]
  rfl

def baseEquiv (h : Y ⟶ specOver (algebraMap K F)) :
    Additive (Y ⟶ A.toOver) ≃+ Additive (view h ⟶ (changeField A F).toOver) where
  toFun x := Additive.ofMul (up A h x.toMul)
  invFun x := Additive.ofMul (down A h x.toMul)
  left_inv x := congrArg Additive.ofMul (down_up A h x.toMul)
  right_inv x := congrArg Additive.ofMul (up_down A h x.toMul)
  map_add' x y := congrArg Additive.ofMul (up_mul A h x.toMul y.toMul)

theorem up_comp (h : Z ⟶ specOver (algebraMap K F)) (k : Y ⟶ specOver (algebraMap K F))
    (f : Y ⟶ Z) (f' : view k ⟶ view h) (hf : f'.left = f.left) (x : Z ⟶ A.toOver) :
    up A k (f ≫ x) = f' ≫ up A h x := by
  apply down_inj A k
  erw [down_up]
  apply Over.OverMorphism.ext
  have eq := congrArg Over.Hom.left (down_up A h x)
  change (up A h x).left ≫ pullback.fst A.toOver.hom (proj K F) = x.left at eq
  change (f ≫ x).left = (f' ≫ up A h x).left ≫ pullback.fst A.toOver.hom (proj K F)
  erw [Over.comp_left, Over.comp_left, Category.assoc, eq, hf]

end Cyc
end
