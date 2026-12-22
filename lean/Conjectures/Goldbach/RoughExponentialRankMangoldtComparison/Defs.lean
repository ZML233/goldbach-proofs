import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace QRank

def twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
def fac (N : ℕ) := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
    ((p:ℝ)-1)/((p:ℝ)-2)
def L (N : ℕ) := Real.log N
def Y (N : ℕ) := fac N * N / (L N)^2
def I (N : ℕ) := Finset.Ico 2 (N-1)
def J (N : ℕ) := Finset.Icc 1 N
def ok (N : ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ j ∈ J N, (j:ℝ) * |f j 0| ≤ 1 ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |f j x - f j y| ≤ |x-y|
def R (N : ℕ) (f : ℕ → ℝ → ℝ) (j n : ℕ) :=
  (∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * f j (Real.log d / L N) *
    (ArithmeticFunction.vonMangoldt ^ (j-1)) (n/d)) / (((j-1).factorial:ℝ) * L N^j)
def U (f : ℕ → ℝ → ℝ) (j n : ℕ) :=
  if n.primeFactors.card = j then
    (∏ p ∈ n.primeFactors, Real.log p / Real.log n) *
    ∑ p ∈ n.primeFactors, f j (Real.log p / Real.log n)
  else 0
def w (N p : ℕ) := min 1 (4 * Real.log p / L N)
def H (N n : ℕ) := ∏ p ∈ n.primeFactors, w N p
def row (N : ℕ) (F : ℕ → ℝ) := ∑ j ∈ J N, (2:ℝ)^j * |F j|
def W (N n : ℕ) := H N n * H N (N-n)
def good (N : ℕ) (η : ℝ) (n : ℕ) :=
  (N:ℝ) ≤ (n:ℝ)*L N^3 ∧ (N:ℝ) ≤ ((N-n:ℕ):ℝ)*L N^3 ∧
  Squarefree (n*(N-n)) ∧
  ∀ p ∈ (n*(N-n)).primeFactors, (N:ℝ)^η ≤ (p:ℝ)
def rate (N : ℕ) (η : ℝ) := η + Real.log (L N) / L N

end QRank
