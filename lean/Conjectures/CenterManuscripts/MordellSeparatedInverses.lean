import Mathlib

open CategoryTheory AlgebraicGeometry
theorem Conjectures.CenterManuscripts.MordellSeparatedInverses : (by
  classical
  exact ∀ (X Y S U V : AlgebraicGeometry.Scheme) [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced Y] (p : Quiver.Hom X S) (q : Quiver.Hom Y S) [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q] (f : Quiver.Hom X Y) (g : Quiver.Hom Y X) (i : Quiver.Hom U X) (j : Quiver.Hom V Y) [AlgebraicGeometry.IsDominant i] [AlgebraicGeometry.IsDominant j], CategoryTheory.CategoryStruct.comp f q = p → CategoryTheory.CategoryStruct.comp g p = q → CategoryTheory.CategoryStruct.comp i (CategoryTheory.CategoryStruct.comp f g) = i → CategoryTheory.CategoryStruct.comp j (CategoryTheory.CategoryStruct.comp g f) = j → ∃ e : CategoryTheory.Iso X Y, e.hom = f ∧ e.inv = g) := by
  classical
  intro X Y S U V _ _ p q _ _ f g i j _ _ hf hg hi hj
  change f ≫ q = p at hf
  change g ≫ p = q at hg
  change i ≫ (f ≫ g) = i at hi
  change j ≫ (g ≫ f) = j at hj
  refine ⟨⟨f,g,?_,?_⟩,rfl,rfl⟩
  · exact ext_of_isDominant_of_isSeparated p (by rw [Category.assoc,hg,hf,Category.id_comp]) i
      (by rw [hi,Category.comp_id])
  · exact ext_of_isDominant_of_isSeparated q (by rw [Category.assoc,hf,hg,Category.id_comp]) j
      (by rw [hj,Category.comp_id])
