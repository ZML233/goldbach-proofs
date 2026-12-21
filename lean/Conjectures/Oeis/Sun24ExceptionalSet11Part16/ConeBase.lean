import Mathlib

/-!
The homogeneous cone and the local estimates needed for completion.
-/

section KBasePart

/-! Definitions for the cone and the estimates at prime moduli. -/
open Finset
open scoped Classical
noncomputable section
namespace S24Cone

abbrev Vec (R : Type) := Fin 4 → R

def form {R : Type} [CommRing R] (a b : R) : R :=
  577 * a ^ 4 - 2 * a ^ 2 * b ^ 2 + b ^ 4

def hit {R : Type} [CommRing R] (x : Vec R) : Prop :=
  form (x 0) (x 1) = form (x 2) (x 3)

def kernel (n : ℕ) [NeZero n] (h : Vec (ZMod n)) : ℂ :=
  ∑ x : Vec (ZMod n), if hit x then ZMod.stdAddChar (∑ i, h i * x i) else 0

def Sparse (p D : ℕ) [NeZero p] (B : Vec (ZMod p) → Prop) (i : Fin 4) : Prop :=
  ∀ w : Vec (ZMod p),
    (((univ : Finset (Vec (ZMod p))).filter (fun v =>
      B v ∧ ∀ j, j < i → v j = w j)).image (fun v => v i)).card ≤ D

def Local : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∀ (p : ℕ) [Fact p.Prime],
    (∀ h : Vec (ZMod p), ‖kernel p h‖ ≤ (D : ℝ) * (p : ℝ) ^ 3) ∧
    (∀ h : Vec (ZMod p), h ≠ 0 → ‖kernel p h‖ ≤ (D : ℝ) * (p : ℝ) ^ 2) ∧
    ∃ B : Fin 4 → Fin 4 → Vec (ZMod p) → Prop,
      (∀ i j, i < j → Sparse p D (B i j) i ∧ Sparse p D (B i j) j) ∧
      ∀ h : Vec (ZMod p), h ≠ 0 → (∀ i j, i < j → ¬ B i j h) →
        ‖kernel p h‖ ≤ (D : ℝ) * p * Real.sqrt p
end S24Cone
end

end KBasePart
