import Conjectures.Erdos.MerelSimpleStableCyclic.MoreDefs
import Conjectures.Goldbach.Ogp15Cyclic.FullTransfer

/-!
Transfer the bound through the natural additive equivalence of point functors.
This uses the MerelBridge conversion from lsernau/abc-lean,
commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16 (Apache-2.0).
-/

noncomputable section

namespace Cyc

open CategoryTheory AlgebraicGeometry FunctorTransfer

def SimpleGeometricBound : Prop :=
  ∀ g d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ d →
    ∀ A : AbelianVariety K, A.dim ≤ g → GeoSimple A → GeoSmall A →
    ∀ P : A.points (algebraMap K (AlgebraicClosure K)), IsOfFinAddOrder P →
    (∀ σ : Gal(AlgebraicClosure K/K), ∃ n : ℤ, σ • P = n • P) → addOrderOf P ≤ B

def SimpleTarget : Prop := by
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
    (∀ h : H q q, ∃ z : ℤ, m h x = z • x) → addOrderOf x ∣ M

namespace FunctorTransfer

open MonObj

variable {K : Type} [Field K]
variable (X : Over (Spec (.of K))) (G : ∀ Y, AddCommGroup (Y ⟶ X))
variable (v : Suitable X G)

abbrev SmallSubobject (g : ℕ) : Prop :=
  ∃ h : ℕ, 1 ≤ h ∧ h < g ∧
    ∃ (Y : Over (Spec (.of K))) (p : Y ⟶ geom K) (i : Y ⟶ X),
      IsProper p.left ∧ Smooth p.left ∧ GeometricallyConnected p.left ∧
      topologicalKrullDim Y.left = h ∧
      (∀ T : Over (Spec (.of K)), Function.Injective (fun y : T ⟶ Y => (y ≫ p, y ≫ i))) ∧
      ∀ (T : Over (Spec (.of K))) (t : T ⟶ geom K),
        letI := G T
        ∃ D : AddSubgroup (T ⟶ X), ∀ x, x ∈ D ↔ ∃ y : T ⟶ Y, y ≫ p = t ∧ y ≫ i = x

theorem geoSimple_of_no_sub {g : ℕ} (hd : (variety X G v).dim ≤ g)
    (hs : ¬ SmallSubobject X G g) : GeoSimple (variety X G v) := by
  rintro ⟨r, hr, ht, Y, p, i, hp, hm, hc, hdim, hi, hD⟩
  apply hs
  refine ⟨r, hr, ht.trans_le hd, Y, p, i, hp, hm, hc, hdim, hi, ?_⟩
  intro T t
  let _ := G T
  obtain ⟨D, hmem⟩ := hD T t
  exact ⟨D.toAddSubgroup.comap (naturalEquiv X G v T).toAddMonoidHom, fun x => hmem x⟩

abbrev EndIndependent (r : ℕ) : Prop :=
  ∃ e : Fin r → ∀ T : Over (Spec (.of K)), (T ⟶ geom K) → (T ⟶ X) → (T ⟶ X),
    (∀ i, (∀ (T U : Over (Spec (.of K))) (u : T ⟶ U) (p : U ⟶ geom K) (x : U ⟶ X),
      u ≫ e i U p x = e i T (u ≫ p) (u ≫ x)) ∧
      ∀ (T : Over (Spec (.of K))) (p : T ⟶ geom K) (x y : T ⟶ X),
        e i T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (e i T p x) (e i T p y)) ∧
    ∀ c : Fin r → ℤ, (∀ (T : Over (Spec (.of K))) (p : T ⟶ geom K) (x : T ⟶ X),
      letI := G T
      (∑ i, c i • e i T p x) = 0) → ∀ i, c i = 0

theorem geoSmall_of_rank {g : ℕ} (hd : (variety X G v).dim = g)
    (hr : ∀ r : ℕ, EndIndependent X G r → r < 2 * g) : GeoSmall (variety X G v) := by
  intro e hnat hind
  let r := 2 * (variety X G v).dim
  let a (i : Fin r) (T : Over (Spec (.of K))) (p : T ⟶ geom K) (x : T ⟶ X) : T ⟶ X :=
    (e i T p (.ofMul x)).toMul
  have hge : 2 * g ≤ r := le_of_eq (congrArg (2 * ·) hd.symm)
  apply (not_lt_of_ge hge)
  apply hr r
  refine ⟨a, ?_, ?_⟩
  · intro i
    refine ⟨fun T U u p x => congrArg Additive.toMul (hnat i T U u p x), ?_⟩
    intro T p x y
    let _ := G T
    let b := naturalEquiv X G v T
    apply b.injective
    change b (a i T p (x + y)) = b (a i T p x + a i T p y)
    rw [map_add]
    change e i T p (b (x + y)) = e i T p (b x) + e i T p (b y)
    rw [map_add, map_add]
  · intro c hc
    apply hind c
    intro T p x
    let _ := G T
    let b := naturalEquiv X G v T
    let y : T ⟶ X := x.toMul
    have h := congrArg b (hc T p y)
    rw [map_sum, map_zero] at h
    simp only [map_zsmul] at h
    exact h

end FunctorTransfer

theorem simple_of_bound (h : SimpleGeometricBound) : SimpleTarget := by
  intro g d _ _
  obtain ⟨B, hB⟩ := h g d
  refine ⟨B.factorial, Nat.factorial_pos B, ?_⟩
  intro K _ _ hd
  dsimp only
  intro X G hv hg hs hr x hx hstable
  let _ := G (geom K)
  let e := pointEquiv X G hv
  have he : (variety X G hv).dim = g := by
    change ((topologicalKrullDim X.left).unbotD 0).toNat = g
    rw [hg]
    rfl
  apply Nat.dvd_factorial (addOrderOf_pos_iff.mpr hx)
  rw [← e.addOrderOf_eq x]
  refine hB K hd (variety X G hv) he.le (geoSimple_of_no_sub X G hv he.le hs)
    (geoSmall_of_rank X G hv he hr) (e x) ?_ ?_
  · rw [← addOrderOf_pos_iff, e.addOrderOf_eq, addOrderOf_pos_iff]
    exact hx
  · intro σ
    obtain ⟨n, hn⟩ := hstable (geomEnd σ)
    exact ⟨n, (pointEquiv_action X G hv σ x).trans ((congrArg e hn).trans (map_zsmul e n x))⟩

end Cyc

end
