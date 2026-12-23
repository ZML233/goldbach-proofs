import Conjectures.Goldbach.Ogp15Cyclic.CycBase

/-!
Transfer of a bound for geometric points to the additive point functor.
The construction uses MerelBridge and the point action of lsernau/abc-lean,
commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16 (Apache-2.0).
-/

noncomputable section

namespace Cyc

open CategoryTheory AlgebraicGeometry MerelBridge

def FullGeometricBound : Prop :=
  ∀ g d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ d →
    ∀ A : AbelianVariety K, A.dim ≤ g → GeoScalar A →
    ∀ P : A.points (algebraMap K (AlgebraicClosure K)), IsOfFinAddOrder P →
    (∀ σ : Gal(AlgebraicClosure K/K), ∃ n : ℤ, σ • P = n • P) → addOrderOf P ≤ B

def Target : Prop := by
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
    letI := G geom
    ∀ x : H geom X, IsOfFinAddOrder x → (∀ σ : aut, ∃ n : ℤ, action σ X x = n • x) → addOrderOf x ≤ B

def StrongTarget : Prop := by
  classical
  exact
    ∀ g d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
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
    topologicalKrullDim X.left ≤ (g : WithBot ENat) → Scalar X G →
    letI := G geom
    ∀ x : H geom X, IsOfFinAddOrder x → (∀ σ : aut, ∃ n : ℤ, action σ X x = n • x) → addOrderOf x ≤ B

namespace FunctorTransfer

open MonObj

variable {K : Type} [Field K]

abbrev geom (K : Type) [Field K] :=
  AbelianVariety.specOver (algebraMap K (AlgebraicClosure K))

def geomEnd (σ : Gal(AlgebraicClosure K/K)) : geom K ⟶ geom K :=
  let f : AlgebraicClosure K →ₐ[K] AlgebraicClosure K := σ.restrictScalars K
  Over.homMk (Spec.map (CommRingCat.ofHom (f : AlgebraicClosure K →+* AlgebraicClosure K))) (by
    simp only [geom, AbelianVariety.specOver, Over.mk_hom, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, f.comp_algebraMap])

variable (X : Over (Spec (.of K))) (G : ∀ Y, AddCommGroup (Y ⟶ X))

abbrev Suitable : Prop :=
  IsProper X.hom ∧ Smooth X.hom ∧ GeometricallyConnected X.hom ∧ Natural X G

variable (v : Suitable X G)

def variety : AbelianVariety K := by
  have hs : Smooth X.hom := v.2.1
  have hc : GeometricallyConnected X.hom := v.2.2.1
  exact ⟨(toGrp X G v.2.2.2).X, inferInstance, v.1, geom_integral X.hom⟩

theorem variety_dim_le {g : ℕ} (hd : topologicalKrullDim X.left ≤ (g : WithBot ENat)) :
    (variety X G v).dim ≤ g := by
  apply ENat.toNat_le_of_le_natCast
  apply (WithBot.unbotD_le_iff (by intro; exact zero_le)).2
  exact hd

def naturalEquiv (Y : Over (Spec (.of K))) :
    letI := G Y
    (Y ⟶ X) ≃+ Additive (Y ⟶ (variety X G v).toOver) := by
  letI := G Y
  exact {
    toFun := fun x => Additive.ofMul x
    invFun := fun P => Additive.toMul P
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun x y => (toGrp_mul X G v.2.2.2 Y x y).symm
  }

def pointEquiv :
    letI := G (geom K)
    (geom K ⟶ X) ≃+ (variety X G v).points (algebraMap K (AlgebraicClosure K)) :=
  naturalEquiv X G v (geom K)

abbrev ScalarFunctor : Prop :=
  ∀ e : ∀ Y : Over (Spec (.of K)), (Y ⟶ geom K) → (Y ⟶ X) → (Y ⟶ X),
    (∀ (Y : Over (Spec (.of K))) (p : Y ⟶ geom K) (u w : Y ⟶ X),
      e Y p (@Add.add _ (G Y).toAdd u w) = @Add.add _ (G Y).toAdd (e Y p u) (e Y p w)) →
    (∀ (Y Z : Over (Spec (.of K))) (f : Y ⟶ Z) (p : Z ⟶ geom K) (u : Z ⟶ X),
      f ≫ e Z p u = e Y (f ≫ p) (f ≫ u)) →
    ∃ n : ℤ, ∀ (Y : Over (Spec (.of K))) (p : Y ⟶ geom K) (u : Y ⟶ X),
      letI := G Y
      e Y p u = n • u

theorem geoScalar_of_scalar (hs : ScalarFunctor X G) : GeoScalar (variety X G v) := by
  intro e nat
  let t (Y : Over (Spec (.of K))) (p : Y ⟶ geom K) (u : Y ⟶ X) : Y ⟶ X :=
    (e Y p (.ofMul u)).toMul
  have add (Y : Over (Spec (.of K))) (p : Y ⟶ geom K) (u w : Y ⟶ X) :
      t Y p (@Add.add _ (G Y).toAdd u w) = @Add.add _ (G Y).toAdd (t Y p u) (t Y p w) := by
    let _ := G Y
    let c := naturalEquiv X G v Y
    apply c.injective
    change c (t Y p (u + w)) = c (t Y p u + t Y p w)
    rw [map_add]
    change e Y p (c (u + w)) = e Y p (c u) + e Y p (c w)
    rw [map_add, map_add]
  obtain ⟨m, hm⟩ := hs t add (fun Y Z f p u => congrArg Additive.toMul (nat Y Z f p u))
  refine ⟨m, fun Y p u => ?_⟩
  let _ := G Y
  let c := naturalEquiv X G v Y
  let w : Y ⟶ X := u.toMul
  exact (congrArg c (hm Y p w)).trans (map_zsmul c m w)

theorem pointEquiv_action (σ : Gal(AlgebraicClosure K/K)) (x : geom K ⟶ X) :
    letI := G (geom K)
    σ • (pointEquiv X G v x) = pointEquiv X G v (geomEnd σ ≫ x) := by
  rfl

end FunctorTransfer

open FunctorTransfer

theorem strong_of_bound (h : FullGeometricBound) : StrongTarget := by
  intro g d
  obtain ⟨B, hB⟩ := h g d
  refine ⟨B, ?_⟩
  intro K _ _ hd
  dsimp only
  intro X G hv hg hs x hx hstable
  let _ := G (geom K)
  let e := pointEquiv X G hv
  rw [← e.addOrderOf_eq x]
  refine hB K hd (variety X G hv) (variety_dim_le X G hv hg)
    (geoScalar_of_scalar X G hv hs) (e x) ?_ ?_
  · rw [← addOrderOf_pos_iff, e.addOrderOf_eq, addOrderOf_pos_iff]
    exact hx
  · intro σ
    obtain ⟨n, hn⟩ := hstable (geomEnd σ)
    refine ⟨n, ?_⟩
    exact (pointEquiv_action X G hv σ x).trans ((congrArg e hn).trans (map_zsmul e n x))

theorem target_of_bound (h : FullGeometricBound) : Target := by
  intro g d _ _
  obtain ⟨B, hB⟩ := strong_of_bound h g d
  refine ⟨B, ?_⟩
  intro K _ _ hd
  dsimp only
  intro X G hv hg
  exact hB K hd X G hv hg.le

end Cyc

end
