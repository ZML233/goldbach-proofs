import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace CapRow
def cut (b x:ℝ) := max 0 (1-b-x)
def inner (b x:ℝ) :=
  ∫ y in Set.Icc (max x (cut b x)) (min ((1-x)/2) 1), (1:ℝ) / (y*(1-x-y))
def vol (b:ℝ) := ∫ x in Set.Icc (1/10:ℝ) (1/2), inner b x / x
def base (N:ℕ) (b:ℝ) := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ (n.primeFactors.card = 2 ∨ n.primeFactors.card = 3) ∧
      ∀ p ∈ n.primeFactors, (p:ℝ) ≤ (N:ℝ)^b)
def bad (N:ℕ) := (Finset.Ico 2 N).filter (fun n : ℕ =>
    (n:ℝ) * (Real.log N)^3 < N ∨ ((N-n:ℕ):ℝ) * (Real.log N)^3 < N ∨
      ∃ p ∈ N.primeFactors, (N:ℝ)^(1/10:ℝ) ≤ p ∧ p ∣ n)
def coef (j : ℕ) := ∑ k ∈ Finset.Icc 1 j, (1:ℝ)/(2^(j-k+1)*(k:ℝ))
def poly (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.Icc 1 m, coef j * t^(j+1)/((j:ℝ)+1)
end CapRow
