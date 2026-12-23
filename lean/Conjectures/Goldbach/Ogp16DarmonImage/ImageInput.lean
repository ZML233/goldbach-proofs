import Mathlib
import Conjectures.Goldbach.Ogp16DarmonIndex

noncomputable section
namespace Large
open CategoryTheory AlgebraicGeometry

def ImageInput : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [NumberField.IsTotallyReal L] (d : ℕ),
  ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ], Module.finrank ℚ K ≤ d →
  ∀ A : AbelianVariety K, A.dim = Module.finrank ℚ L →
  ∀ R : Subring (NumberField.RingOfIntegers L), RM.Full R →
  ∀ (f : R → (A.toOver ⟶ A.toOver)) (e : R ≃+* RM.End A.periodMap.complexStructure),
  (∀ r, RM.Acts A (f r) (e r)) →
  ∀ p : ℕ, Nat.Prime p → N < p →
  ∀ (k : Type) [Field k] [Finite k] [CharP k p]
    (π : NumberField.RingOfIntegers L →+* k), Function.Surjective π →
  let W := fun x : A.points (algebraMap K ℂ) => ∀ a : R, π a.val = 0 →
    Additive.ofMul (Additive.toMul x ≫ f a) = (0 : A.points (algebraMap K ℂ))
  ∃ v : A.points (algebraMap K ℂ) → (Fin 2 → k),
    (∀ x y, W x → W y → v (x+y) = v x + v y) ∧
    (∀ x y, W x → W y → v x = v y → x = y) ∧
    (∀ u, ∃ x, W x ∧ v x = u) ∧
    (∀ x, W x → ∀ a : R, v (Additive.ofMul (Additive.toMul x ≫ f a)) = π a.val • v x) ∧
    ∀ M : Matrix (Fin 2) (Fin 2) k, M.det = 1 → ∃ σ : Gal(ℂ/K),
      ∀ x, W x → v (σ • x) = M.mulVec (v x)

end Large
end
