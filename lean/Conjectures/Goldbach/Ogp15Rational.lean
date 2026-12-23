import Mathlib
import Conjectures.Erdos.MerelAllDimensions

/-
Drop the unused extra geometric data after applying the uniform rational torsion bound.
The imported all-dimensional result adapts the proof of Alpöge et al. from
lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
The source and license notices are in the imported entry module.
-/

theorem Conjectures.Goldbach.Ogp15Rational : (by
  classical
  exact
    ∀ g d : ℕ, 2 ≤ g → 1 ≤ d → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    let Sbar := AlgebraicGeometry.Spec (CommRingCat.of (AlgebraicClosure K))
    let π := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    let geom : O := CategoryTheory.Over.mk π
    let aut := H geom geom
    let action := fun (σ : aut) (X : O) (x : H geom X) => m σ x
    let Scalar := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      ∀ e : ∀ (Y : O), H Y geom → H Y X → H Y X,
        (∀ (Y : O) (h : H Y geom) (u v : H Y X), e Y h (@Add.add _ (G Y).toAdd u v) = @Add.add _ (G Y).toAdd (e Y h u) (e Y h v)) →
        (∀ (Y Z : O) (f : H Y Z) (h : H Z geom) (u : H Z X), m f (e Z h u) = e Y (m f h) (m f u)) →
        ∃ n : ℤ, ∀ (Y : O) (h : H Y geom) (u : H Y X), letI := G Y; e Y h u = n • u
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = (g : WithBot ENat) → Scalar X G →
    letI := G pt
    Set.encard {x : H pt X | IsOfFinAddOrder x} ≤ (B : ENat)) := by
  exact DirectTransfer.rational_of_all Conjectures.Erdos.MerelAllDimensions
