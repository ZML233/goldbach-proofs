import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Box
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge01
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Model

section
open scoped Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid OddTwin
open Conjectures.Goldbach.DswProp26Bridge OddtwinFourMarginCellProof

noncomputable section
namespace FruitG1Affine.Average

def parityCut (r : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if Even m.card ∧ ∀ k ∈ m, r*n ≤ (k:ℝ) then 1 else 0

def evenMark (r : ℝ) (n : ℕ) (l e : ℝ) (m : Multiset ℕ) : ℝ :=
  mMark m fun d c =>
    let t := (d.sum:ℝ)/n
    if t ∈ Set.Ico l e then (t-1/3) * parityCut r n c else 0

variable {F : Type} [Field F]

def evenWeight (r : ℝ) (n : ℕ) (A : F[X]) : ℂ :=
  (parityCut r n ((normalizedFactors A).map Polynomial.natDegree) : ℂ)

lemma norm_evenWeight_le (r : ℝ) (n : ℕ) (A : F[X]) : ‖evenWeight r n A‖ ≤ 1 := by
  unfold evenWeight parityCut
  split <;> simp

variable [Fintype F]

def weightedProduct (r : ℝ) (n y R d c : ℕ) (W T h : F[X]) : ℂ :=
  ∑ A ∈ A0Good F R y h, evenWeight r n A.val *
    Reduction.productSum d c (A.val * W) T h

def MeanReady (F : Type) [Field F] [Fintype F] (r a b l e : ℝ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Fˣ) (h : F[X]), Reduction.Good n s h →
    ∀ d₁ d₂ : ℕ, (d₁:ℝ)/n ∈ Set.Ico l e → (d₂:ℝ)/n ∈ Set.Ico a b →
      ∀ y d c : ℕ, (y:ℝ) ≤ θ*n → d ≤ d₂ → (d₂:ℝ) ≤ d + θ*n →
        ∀ W T : F[X], W.Monic → T.Monic → W.natDegree ≤ n →
          (W.natDegree:ℝ) ≤ θ*n → (T.natDegree:ℝ) ≤ θ*n →
          T.natDegree + d + c = n → Squarefree W → IsCoprime h W → IsCoprime T W →
          (∀ A ∈ A0Good F (n-d₁) y h, IsCoprime T A.val ∧ IsCoprime W A.val) →
          ‖weightedProduct r n y (n-d₁) d c W T h‖ ≤
            (Fintype.card F:ℝ)^(-θ*(n:ℝ)) * (Fintype.card F:ℝ)^(d+c)

end FruitG1Affine.Average
end
end
