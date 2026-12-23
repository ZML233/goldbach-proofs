import Conjectures.Erdos.MerelSimpleStableCyclic.NoCommonDiv

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry MonObj
open Matrix Module

variable {K : Type} [Field K] [NumberField K]

def GeoSimple (A : AbelianVariety K) : Prop :=
  let q : Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  ¬ ∃ (h : ℕ), 1 ≤ h ∧ h < A.dim ∧
    ∃ (Y : Over (Spec (.of K))) (p : Y ⟶ q) (i : Y ⟶ A.toOver),
      IsProper p.left ∧ Smooth p.left ∧
      GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
      (∀ T : Over (Spec (.of K)), Function.Injective (fun y : T ⟶ Y => (y ≫ p, y ≫ i))) ∧
      ∀ (T : Over (Spec (.of K))) (t : T ⟶ q),
        ∃ D : Subgroup (T ⟶ A.toOver), ∀ x, (x ∈ D ↔ ∃ y : T ⟶ Y, y ≫ p = t ∧ y ≫ i = x)

def GeoSmall (A : AbelianVariety K) : Prop :=
  let q : Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  ∀ e : Fin (2 * A.dim) → ∀ Y : Over (Spec (.of K)), (Y ⟶ q) →
      (Additive (Y ⟶ A.toOver) →+ Additive (Y ⟶ A.toOver)),
    (∀ i (Y Z : Over (Spec (.of K))) (f : Y ⟶ Z) (h : Z ⟶ q) (u : Z ⟶ A.toOver),
      Additive.ofMul (f ≫ (e i Z h (.ofMul u)).toMul) =
        e i Y (f ≫ h) (.ofMul (f ≫ u))) →
    ¬ (∀ c : Fin (2 * A.dim) → ℤ, (∀ (Y : Over (Spec (.of K))) (h : Y ⟶ q)
      (u : Additive (Y ⟶ A.toOver)), (∑ i, c i • e i Y h u) = 0) → ∀ i, c i = 0)

def PointDiv [Algebra K ℂ] (A : AbelianVariety K) : Prop :=
  ∀ e : A.points (algebraMap K ℂ) →+ A.points (algebraMap K ℂ),
    (∀ σ : Gal(ℂ/K), (∀ x : ℂ, IsAlgebraic K x → σ x = x) →
      ∀ x, σ • e x = e (σ • x)) →
    e ≠ 0 → Function.Surjective e

def PointSmall [Algebra K ℂ] (A : AbelianVariety K) : Prop :=
  ∀ e : Fin (2 * A.dim) → A.points (algebraMap K ℂ) →+ A.points (algebraMap K ℂ),
    (∀ i (σ : Gal(ℂ/K)), (∀ x : ℂ, IsAlgebraic K x → σ x = x) →
      ∀ x, σ • e i x = e i (σ • x)) →
    ¬ (∀ c : Fin (2 * A.dim) → ℤ, (∀ x, (∑ i, c i • e i x) = 0) → ∀ i, c i = 0)

def MatSmall {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) : Prop :=
  ∀ f : κ → Matrix κ κ ℤ, (∀ i, IsComplexTorusHom j j (f i)) → ¬ LinearIndependent ℤ f

end Cyc
end
