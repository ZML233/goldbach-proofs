import Mathlib
import Conjectures.Erdos.MerelAllDimensions

/-
Specialize at dimension two and bound the order of a point by the size of the torsion subgroup.
The imported all-dimensional result adapts the proof of Alpöge et al. from
lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
The source and license notices are in the imported entry module.
-/

theorem Conjectures.Goldbach.Ogp15MerelOrder : (by
  classical
  exact
    ∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = 2 →
    letI : AddCommGroup (H pt X) := G pt
    ∀ x : H pt X, IsOfFinAddOrder x → addOrderOf x ≤ B) := by
  exact DirectTransfer.merel_order_of_count (DirectTransfer.merel_of_all Conjectures.Erdos.MerelAllDimensions)
