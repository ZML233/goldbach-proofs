import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Core

section
open scoped Classical Polynomial
open OddTwin Filter

namespace FruitG1Affine.Reduction

def Ready (F : Type) [Field F] [Fintype F] (τ δ a b l e : ℝ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Fˣ) (h : Polynomial F),
    Good n s h → Small τ δ n h →
    ∀ d₁ d₂ : ℕ, (d₁:ℝ)/n ∈ Set.Ico l e → (d₂:ℝ)/n ∈ Set.Ico a b →
      ∀ N d m : ℕ, N ≤ n → (n:ℝ) ≤ N + θ*n →
        d ≤ d₂ → (d₂:ℝ) ≤ d + θ*n →
        n-d₁ ≤ m → (m:ℝ) ≤ ((n-d₁:ℕ):ℝ) + θ*n →
        ∀ Q T L : Polynomial F, Q.Monic → Squarefree Q → Q.natDegree = m →
          IsCoprime (T * L) Q → IsCoprime h Q →
            ‖productSum d (N-d) Q (T * L) h‖ ≤
              (Fintype.card F:ℝ)^(-θ*(n:ℝ)) * (Fintype.card F:ℝ)^(N-m)

def Uniform (F : Type) [Field F] [Fintype F] (τ δ : ℝ)
    (H : ℝ → ℕ → Fˣ → Polynomial F → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n in atTop, ∀ (s : Fˣ) (h : Polynomial F), Good n s h → Small τ δ n h → |H κ n s h| ≤ ε

end FruitG1Affine.Reduction
end
