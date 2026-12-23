import Mathlib
import Conjectures.Goldbach.Ogp16DarmonImage.ImageAnswer

/-
Uniform large residual image with real multiplication

The threshold depends only on the totally real field and the ground field
degree bound. The endomorphism ring is the given full order. Every quotient
of the ring of integers onto a finite field of sufficiently large characteristic
gives a plane. On this plane the image contains the special linear group.

The proof tests an arbitrary stable additive relation on two copies of the
plane. Its inverse image in the integral lattice retains a column of actual
endomorphisms by the trace projection in the auxiliary period model.
The scalar graphs thereby obtained give irreducibility over the prime field
and control of the commutant, also after restriction to small index.
A balanced alternating form, saturated on the specified residue factor,
recovers the cyclotomic determinant even when the initial polarization
degenerates modulo the prime. The finite group argument uses projective
orbit counts, unipotent subgroups and descent to a subfield.

We use the verified Ogp16DarmonIndex, Ogp15Cyclic and MerelAllDimensions
libraries. See their entries for the work of Alpöge et al. with Claude and
the simplification by Luke Sernau with Claude. Adaptations of the period
construction and the small orbit argument retain source notices.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
The same Apache License, Version 2.0 applies. See LICENSE.
-/

theorem Conjectures.Goldbach.Ogp16DarmonImage : (by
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
    ∀ (k : Type) [Field k] [Finite k] [CharP k p] (π₀ : A →+* k), Function.Surjective π₀ →
    letI := G geom
    let W := fun x : H geom X => ∀ a : R, π₀ a.val = 0 → m x (e a) = 0
    ∃ v : H geom X → (Fin 2 → k),
    (∀ x y, W x → W y → v (x+y) = v x + v y) ∧
    (∀ x y, W x → W y → v x = v y → x = y) ∧
    (∀ u, ∃ x, W x ∧ v x = u) ∧
    (∀ x, W x → ∀ a : R, v (m x (e a)) = π₀ a.val • v x) ∧
    ∀ M : Matrix (Fin 2) (Fin 2) k, M.det = 1 → ∃ σ : aut, ∀ x, W x → v (action σ X x) = M.mulVec (v x)) := by
  exact Large.darmon_image
