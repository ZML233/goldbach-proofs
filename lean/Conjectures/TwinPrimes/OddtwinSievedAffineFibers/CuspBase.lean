import Conjectures.TwinPrimes.OddtwinCuspGeometricUnfolding
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Dispersion

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure CGU
open FruitG1Affine.Dispersion

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F]

def lastDigit (g : ℕ) (s : F) (i : Fin (g+1)) : F :=
  if i.val = g then s else 0

abbrev RightIndex (h : F[X]) (k : ℕ) :=
  (F × (Fin k → F)) × Rt h

def rightMatrix (h : F[X]) (g k : ℕ) (a : RightIndex h k) :
    Matrix (Fin 2) (Fin 2) (RatFunc F) :=
  Bt h a.2 * (test (g+1) 1 (lastDigit g a.1.1) * WW k h.leadingCoeff a.1.2)

def rightGram (ψ : AddChar F ℂ) (L h : F[X]) (g k : ℕ) : ℂ :=
  ∑ a : RightIndex h k, ∑ b : RightIndex h k,
    (Nat.card (Sg L (rightMatrix h g k a) (rightMatrix h g k b)) : ℂ) *
      ψ a.1.1 * ψ (-b.1.1)

def leftGram (L : F[X]) {f : ℕ} (w : (Fin f → F) → ℂ) : ℂ :=
  ∑ y : Fin f → F, ∑ y' : Fin f → F,
    (Nat.card (Sg L (test f (-1) y) (test f (-1) y')) : ℂ) *
      conj (w y) * w y'

def evalHead (ψ : AddChar F ℂ) {f : ℕ} (A : F[X]) (y : Fin f → F) : ℂ :=
  ψ (∑ i : Fin f, A.coeff (i:ℕ) * y i)

def weight (ψ : AddChar F ℂ) (P R D : F[X]) (H b f : ℕ) (y : Fin f → F) : ℂ :=
  ∑ a ∈ frequencies F (b-D.natDegree),
    ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
      if D ∣ delta P R t.val t'.val then
        signs ψ t t' * evalHead ψ (a.val * (delta P R t.val t'.val / D)) y
      else 0

end FruitG1Affine.Cusp
end
end
