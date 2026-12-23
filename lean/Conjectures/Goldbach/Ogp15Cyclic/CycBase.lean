import Mathlib
import Conjectures.Erdos.MerelAllDimensions

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry MonObj
open Matrix Module

variable {K : Type} [Field K] [NumberField K]

def GeoScalar (A : AbelianVariety K) : Prop :=
  let q : Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  ∀ e : ∀ Y : Over (Spec (.of K)), (Y ⟶ q) → (Additive (Y ⟶ A.toOver) →+ Additive (Y ⟶ A.toOver)),
    (∀ (Y Z : Over (Spec (.of K))) (f : Y ⟶ Z) (h : Z ⟶ q) (u : Z ⟶ A.toOver),
      Additive.ofMul (f ≫ (e Z h (.ofMul u)).toMul) =
        e Y (f ≫ h) (.ofMul (f ≫ u))) →
    ∃ m : ℤ, ∀ (Y : Over (Spec (.of K))) (h : Y ⟶ q) (u : Additive (Y ⟶ A.toOver)), e Y h u = m • u

def PointScalar [Algebra K ℂ] (A : AbelianVariety K) : Prop :=
  ∀ e : A.points (algebraMap K ℂ) →+ A.points (algebraMap K ℂ),
    (∀ σ : Gal(ℂ/K), (∀ x : ℂ, IsAlgebraic K x → σ x = x) →
      ∀ x, σ • e x = e (σ • x)) →
    ∃ m : ℤ, ∀ x, e x = m • x

def MatScalar {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) : Prop :=
  ∀ z : Matrix κ κ ℤ, IsComplexTorusHom j j z → ∃ m : ℤ, z = m • (1 : Matrix κ κ ℤ)

def Copies {κ I : Type} [Fintype κ] [Fintype I] (j : Matrix κ κ ℝ) (J : Matrix I I ℝ) : Prop :=
  ∀ z : Matrix I I ℤ, (∀ (a : Matrix I κ ℤ) (b : Matrix κ I ℤ),
    IsComplexTorusHom j J a → IsComplexTorusHom J j b → b * z * a = 0) → z = 0

end Cyc
