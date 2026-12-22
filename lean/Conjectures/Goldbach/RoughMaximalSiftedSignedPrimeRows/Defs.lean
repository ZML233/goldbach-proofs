import Conjectures.Goldbach.RoughLowRankConvolutionLevel

open Finset
open scoped Classical
noncomputable section
namespace QSgn

-- PrimeVariation by carl-joseph-lee, via the verified level of distribution.
def P (N : ℕ) (ξ : ℝ) := (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (N:ℝ)^ξ ≤ (p:ℝ))
def rows (N : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  (∀ p ∈ P N ξ, ∀ m ∈ Icc 1 N, |w p m| ≤ 4 ∧
    (w p m ≠ 0 → p*m < N ∧ (p*m).Coprime N ∧
      ∀ q : ℕ, q.Prime → q ∣ m → (N:ℝ)^ξ ≤ (q:ℝ))) ∧
  (∀ m ∈ Icc 1 N, ∃ V : ℕ → ℝ,
    (∀ p ∈ P N ξ, V p ∈ Set.Icc (0:ℝ) (32 * Real.log N)) ∧
    ∀ p ∈ P N ξ, ∀ r ∈ P N ξ, p ≤ r → |w p m - w r m| ≤ V r - V p)
def Z (N : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ P N ξ, if p ∣ n then w p (n/p) else 0
def wt (N : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  Real.log N / N * ∑ p ∈ P N ξ, ∑ m ∈ Icc 1 N, |w p m|
def mods (N : ℕ) (σ : ℝ) := (Icc 1 ⌊(N:ℝ)^σ⌋₊).filter fun q => q.Coprime N
def dev (N q : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  PrimeVariation.deviation N q (P N ξ) w
def cost (N : ℕ) (σ ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  ∑ q ∈ mods N σ, (q.divisors.card:ℝ)^3 * dev N q ξ w
def rowPart (t : ℕ) (w : ℕ → ℕ → ℝ) (p m : ℕ) :=
  if 2 ≤ m ∧ p*m < t then w p m else 0
def primePart (t : ℕ) (w : ℕ → ℕ → ℝ) (p m : ℕ) :=
  if m = 1 ∧ p < t then w p m else 0

end QSgn
