import Mathlib
import Conjectures.Goldbach.Ogp16DarmonIndex.IndexAnswer

/-
Uniform control of the endomorphism order in the real multiplication case

The period lattice has dimension two over the totally real field. In the
moving case, two noncommuting monodromy operators still fail to commute on
the original summand. Over that field their joint centralizer is scalar.
A trace-dual basis projects onto field-linear maps without changing the
trace against the complex structure, and total reality forces this trace
to vanish. The nondegenerate trace pairing then shows that the compressed
averaging ring consists of genuine endomorphisms. In both cases the same
bounded denominator argument clears the full order.

This proof uses the verified Ogp15Cyclic and MerelAllDimensions libraries.
The underlying period arguments are from Alpöge et al. with Claude,
as rewritten by Luke Sernau with Claude in lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16. See the two library entries
for the full notices. The Apache License, Version 2.0 is in LICENSE.
-/

theorem Conjectures.Goldbach.Ogp16DarmonIndex : (by
  classical
  exact
    ∀ (L : Type) [Field L] [NumberField L] [NumberField.IsTotallyReal L] (d : ℕ), 1 ≤ d →
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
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
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = (Module.finrank ℚ L : WithBot ENat) →
    let A := NumberField.RingOfIntegers L
    ∀ (R : Subring A) (e : R → H X X),
    (∃ n : ℕ, 0 < n ∧ ∀ a : A, n • a ∈ R) → Function.Injective e →
    e 1 = CategoryTheory.CategoryStruct.id X → (∀ a b, e (a*b) = m (e a) (e b)) →
    (∀ a b (Y : O) (x : H Y X), letI := G Y; m x (e (a+b)) = m x (e a) + m x (e b)) →
    (∀ a (Y : O) (x y : H Y X), letI := G Y; m (x+y) (e a) = m x (e a) + m y (e a)) →
    (∀ u : ∀ Y : O, H Y geom → H Y X → H Y X,
     (∀ (Y : O) (t : H Y geom) (x y : H Y X), letI := G Y; u Y t (x+y) = u Y t x + u Y t y) →
     (∀ (Y Z : O) (f : H Y Z) (t : H Z geom) (x : H Z X), m f (u Z t x) = u Y (m f t) (m f x)) →
     ∃ a, ∀ (Y : O) (t : H Y geom) (x : H Y X), u Y t x = m x (e a)) →
    ∀ p : ℕ, Nat.Prime p → N < p →
    ∃ n : ℕ, Nat.Coprime p n ∧ ∀ a : A, n • a ∈ R) := by
  exact RM.darmon_index
