import Mathlib

noncomputable section
open Finset Filter
open scoped Classical
namespace Lay

def L (N : ℕ) := Real.log N
def X (N d : ℕ) := Real.log d / L N
def I := Set.Icc (0:ℝ) 1
def P (N : ℕ) (η : ℝ) := (Ico 2 N).filter (fun p : ℕ =>
  p.Prime ∧ ¬ p ∣ N ∧ (N:ℝ)^η ≤ p ∧ p^2 ≤ N)
def A (N p : ℕ) := (Ico 1 N).filter (fun n : ℕ =>
  n.minFac = p ∧ n.Coprime N ∧ Squarefree n ∧
  (N:ℝ) ≤ n * L N^3 ∧ (N:ℝ) ≤ (N-n:ℕ) * L N^3 ∧
  (n.primeFactors.card = 2 ∨ n.primeFactors.card = 3))
def V (N : ℕ) (W a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (x : ℝ) (n p : ℕ) :=
  let y := X N (n/p).minFac
  if n.primeFactors.card = 2 then W x
  else if a x ≤ y ∧ y ≤ b x then R x y else 0
def B (N : ℕ) (W a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (p : ℕ) (t : ℝ) :=
  L N / N * ∑ n ∈ (A N p).filter (fun n : ℕ => (n:ℝ) ≤ t*N), V N W a b R (X N p) n p
def J (a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (x : ℝ) :=
  ∫ y in Set.Icc (max x (a x)) (min ((1-x)/2) (b x)), R x y / (y*(1-x-y))
def lip (K : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ I, ∀ u ∈ I, |f x - f u| ≤ K * |x-u|
def Good (K : ℝ) (W a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ) :=
  ∀ x ∈ I, |W x| ≤ 1 ∧ a x ∈ I ∧ b x ∈ I ∧
    (∀ y ∈ I, |R x y| ≤ 1) ∧
    ∀ y ∈ I, ∀ v ∈ I, |R x y - R x v| ≤ K * |y-v|
def cnt (x : ℝ) := ((Nat.primesLE ⌊x⌋₊).card:ℝ)
def box (N : ℕ) (a b : ℝ) :=
  (Nat.primesLE N).filter fun p => a ≤ X N p ∧ X N p ≤ b
def ls (a b : ℝ) (f : ℝ → ℝ) (K : ℝ) :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x-y|
def peak (a b : ℝ) (f : ℝ → ℝ) (M : ℝ) :=
  ∀ x ∈ Set.Icc a b, |f x| ≤ M

end Lay
