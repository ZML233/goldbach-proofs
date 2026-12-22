import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace PEx
def D (N : ℕ) (z : ℝ) := (Finset.Ico 2 N).filter (fun d : ℕ =>
      Squarefree d ∧ ∀ p ∈ d.primeFactors, z ≤ (p:ℝ))
def Q (N d : ℕ) := (Finset.range N).filter (fun q : ℕ =>
      q.Prime ∧ d*q < N ∧ ∀ p ∈ d.primeFactors, p < q)
def I (N : ℕ) (l h : ℕ → ℕ) (d : ℕ) := (Q N d).filter (fun q => l d ≤ q ∧ q ≤ h d)
end PEx
