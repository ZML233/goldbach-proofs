import Mathlib
import Conjectures.Erdos.MerelSimpleStableCyclic.SimpleAnswer

/-
Stable cyclic subgroups on geometrically simple abelian varieties

Use the period-lattice dichotomy of Conjectures.Goldbach.Ogp15Cyclic.
This case replaces scalar endomorphisms by simplicity and the rank condition.
A proper nonzero image would give a forbidden subgroup. Thus nonzero integral
endomorphisms have nonzero determinant. The characteristic-polynomial argument
in LowTrace bounds the order using a power of the trace denominator. The final
factorial supplies a single positive multiple of every possible order.

The base library and the cyclic-subgroup method are provided by
Conjectures.Erdos.MerelAllDimensions and Conjectures.Goldbach.Ogp15Cyclic.
For the upstream work by Alpöge et al. and its simplification by Luke Sernau
with Claude see https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
The same Apache License, Version 2.0 applies. See LICENSE and the attribution
in the two preceding entries.
-/

theorem Conjectures.Erdos.MerelSimpleStableCyclic : (by
  classical
  exact
    ∀ g d : ℕ, 1 ≤ g → 1 ≤ d → ∃ M : ℕ, 1 ≤ M ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    let sub := ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
      ∃ (Y : O) (p : H Y q) (i : H Y X),
        AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
        AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
        (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
        ∀ (T : O) (t : H T q),
          letI := G T
          ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
    ¬ sub →
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (f T p x) (f T p y)
    let independent := fun r : ℕ =>
      ∃ F : Fin r → E q, (∀ i, lin q (F i)) ∧
        ∀ c : Fin r → ℤ, (∀ (T : O) (p : H T q) (x : H T X),
          letI := G T
          (∑ i, c i • F i T p x) = 0) → ∀ i, c i = 0
    (∀ r : ℕ, independent r → r < 2*g) →
    ∀ x : H q X, IsOfFinAddOrder x →
    (∀ h : H q q, ∃ z : ℤ, m h x = z • x) → addOrderOf x ∣ M) := by
  exact Cyc.simple_target
