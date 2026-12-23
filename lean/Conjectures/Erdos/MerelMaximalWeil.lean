import Conjectures.Erdos.MerelToricAction
import Conjectures.Erdos.MerelTwoReductions
import Conjectures.Erdos.MerelMaximalWeil.M112
import Conjectures.Erdos.MerelMaximalWeil.M115

namespace Conjectures.Erdos

theorem MerelMaximalWeil : (
by
  classical
  exact
    ∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
    let C := fun p : ℕ => ∏ j : Fin (2*g), (p^(2*g) - p^j.val)
    let D := d * C 3 * C 5
    let W := ⌈(1 + Real.sqrt ((2 : ℝ)^D))^(2*g) *
      (1 + Real.sqrt ((3 : ℝ)^D))^(2*g)⌉₊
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
    (∀ j : ℕ, (independent j ↔ j ≤ 2*g)) →
    letI := G pt
    Set.encard {x : H pt X | IsOfFinAddOrder x} ≤ (W : ENat)
) := MerelMaximalWeilProof.maximalWeil_of_engineA DotTwoMerel.EngineAFinalDraft.engineA

end Conjectures.Erdos
