import Mathlib
import Conjectures.Goldbach.Ogp16Subquotient.Assembly
import Conjectures.Goldbach.Ogp16Subquotient.Transfer

/-
Includes adaptations of the Apache-2.0 library by Alpöge et al., Copyright
2026 Anthropic, PBC, as simplified by Luke Sernau in lsernau/abc-lean,
revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16. See the headers of the
individual files for the selected sections and changes.
-/

theorem Conjectures.Goldbach.Ogp16Subquotient : (by
  classical
  exact
    ∀ g h d : ℕ, 0 < g → 0 < h → 0 < d → ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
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
    ∀ (p : ℕ) (X Y : O) (G : ∀ Z, AddCommGroup (H Z X)) (J : ∀ Z, AddCommGroup (H Z Y)),
    Nat.Prime p → N < p → AV X G → AV Y J →
    topologicalKrullDim X.left ≤ (g : WithBot ENat) → topologicalKrullDim Y.left ≤ (h : WithBot ENat) →
    ∀ (V : Type) [AddCommGroup V] [Finite V] [Nontrivial V] (ρ : aut → V → V),
    let Q := fun (A : O) (L : ∀ Z, AddCommGroup (H Z A)) =>
      letI := L geom
      ∃ (W : AddSubgroup (H geom A)) (f : H geom A → V),
        (∀ x ∈ W, p • x = 0) ∧ (∀ v, ∃ x ∈ W, f x = v) ∧
        (∀ x ∈ W, ∀ y ∈ W, f (x+y) = f x + f y) ∧
        ∀ σ x, x ∈ W → action σ A x ∈ W ∧ f (action σ A x) = ρ σ (f x)
    Q X G → Q Y J →
    ∃ f : H X Y, (∀ (Z : O) (x y : H Z X), m (@Add.add _ (G Z).toAdd x y) f = @Add.add _ (J Z).toAdd (m x f) (m y f)) ∧
    ∃ (Z : O) (x y : H Z X), m x f ≠ m y f) := by
  intro g h d _ _ _
  obtain ⟨n, bound⟩ := Subq.enough_exists g h d
  refine ⟨n, ?_⟩
  intro K _ _ degree
  dsimp only
  intro p X Y G J hp lt hx hy dx dy V _ _ _ ρ qx qy
  let _ : Algebra K ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toAlgebra
  let j : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) ℂ := j.toAlgebra
  let _ : IsScalarTower K (AlgebraicClosure K) ℂ :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  have ax : Cyc.FunctorTransfer.Suitable X G := hx
  have ay : Cyc.FunctorTransfer.Suitable Y J := hy
  obtain ⟨L⟩ := Subq.link (ρ := ρ) (p := p) ax ay qx qy
  have bx := Cyc.FunctorTransfer.variety_dim_le X G ax dx
  have by' := Cyc.FunctorTransfer.variety_dim_le Y J ay dy
  obtain ⟨e, he, ne⟩ := L.hom hp degree (bound _ bx _ by') lt
  exact Subq.finish ax ay he ne
