import Conjectures.Goldbach.Ogp16DarmonIndex.RMPeriods

/- The group object conversion and its compatibility on test schemes
   are those of MerelBridge and Cyc.FunctorTransfer in Ogp15Cyclic.
   Uses abc-lean, Copyright 2026 Anthropic, PBC, Apache-2.0. -/
noncomputable section
namespace RM
open CategoryTheory AlgebraicGeometry MonObj Cyc Cyc.FunctorTransfer
open scoped Classical

theorem order_action {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {R : Type} [CommRing R] (X : Over (Spec (.of K)))
    (G : ∀ Y, AddCommGroup (Y ⟶ X)) (v : Suitable X G) (e : R → (X ⟶ X))
    (hinj : Function.Injective e)
    (hmul : ∀ a b, e (a*b) = e a ≫ e b)
    (hadd : ∀ a b (Y : Over (Spec (.of K))) (x : Y ⟶ X), letI := G Y
      x ≫ e (a+b) = x ≫ e a + x ≫ e b)
    (hact : ∀ a (Y : Over (Spec (.of K))) (x y : Y ⟶ X), letI := G Y
      (x+y) ≫ e a = x ≫ e a + y ≫ e a)
    (hall : ∀ u : ∀ Y, (Y ⟶ geom K) → (Y ⟶ X) → (Y ⟶ X),
      (∀ Y (t : Y ⟶ geom K) (x y : Y ⟶ X), letI := G Y
        u Y t (x+y) = u Y t x + u Y t y) →
      (∀ Y Z (f : Y ⟶ Z) (t : Z ⟶ geom K) (x : Z ⟶ X),
        f ≫ u Z t x = u Y (f ≫ t) (f ≫ x)) →
      ∃ a, ∀ Y (t : Y ⟶ geom K) (x : Y ⟶ X), u Y t x = x ≫ e a) :
    Nonempty (R ≃+* RM.End (variety X G v).periodMap.complexStructure) := by
  let B := variety X G v
  let φ : R → (B.toOver ⟶ B.toOver) := e
  have add (Y : Over (Spec (.of K))) (x y : Y ⟶ B.toOver) :
      x * y = @Add.add _ (G Y).toAdd x y :=
    MerelBridge.toGrp_mul X G v.2.2.2 Y x y
  refine ring_iso B φ hinj hmul ?_ ?_ ?_
  · intro a b
    rw [add]
    have h := hadd a b X (𝟙 X)
    simp only [Category.id_comp] at h
    exact h
  · intro a Y x y
    rw [add, add]
    exact hact a Y x y
  · intro u hu
    let q := geom K
    let t (Y : Over (Spec (.of K))) (p : Y ⟶ q) (x : Y ⟶ X) : Y ⟶ X :=
      (u Y p (Additive.ofMul x)).toMul
    have ht (Y : Over (Spec (.of K))) (p : Y ⟶ q) (x y : Y ⟶ X) :
        t Y p (@Add.add _ (G Y).toAdd x y) = @Add.add _ (G Y).toAdd (t Y p x) (t Y p y) := by
      let _ := G Y
      let b := naturalEquiv X G v Y
      apply b.injective
      change b (t Y p (x+y)) = b (t Y p x + t Y p y)
      rw [map_add]
      change u Y p (b (x+y)) = u Y p (b x) + u Y p (b y)
      rw [map_add, map_add]
    obtain ⟨a, ha⟩ := hall t ht (fun Y Z f p x ↦ congrArg Additive.toMul (hu Y Z f p x))
    exact ⟨a, fun Y p x ↦ congrArg Additive.ofMul (ha Y p x.toMul)⟩

def DarmonIndex : Prop := by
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
    ∃ n : ℕ, Nat.Coprime p n ∧ ∀ a : A, n • a ∈ R

theorem index_of_input
    (h : ∀ (L : Type) [Field L] [NumberField L] [NumberField.IsTotallyReal L], IndexInput L) :
    DarmonIndex := by
  intro L _ _ _ d _
  obtain ⟨N,hN⟩ := h L d
  refine ⟨N, ?_⟩
  intro K _ _ hd S O H m pt AV Sbar π q aut action X G v hdim A R e hR hi _ hm ha hl hu
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra K ℂ := j.toAlgebra
  let v' : Suitable X G := v
  let B := variety X G v'
  have he : B.dim = Module.finrank ℚ L := by
    have hz : (B.dim : WithBot ENat) = Module.finrank ℚ L :=
      (B.isModel_functionField.topologicalKrullDim_eq B.trdeg_functionField).symm.trans hdim
    exact_mod_cast hz
  exact hN K hd B he R hR (order_action X G v' e hi hm ha hl hu)

end RM
end
