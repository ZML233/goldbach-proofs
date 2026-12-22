import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Base

noncomputable section
open Finset Filter
open scoped Classical
namespace QMix


variable {k : ℕ}

def E (N : ℕ) := A N^2 / Real.sqrt (L N)
def F (N p : ℕ) (s c : Fin k → ℝ) (n : ℕ) := ∑ i, c i * U N (s i) (n/p)
def V (N p : ℕ) (s c : Fin k → ℝ) (n : ℕ) := ∑ i, c i * G N p (s i) n
def D (s c : Fin k → ℝ) := ∑ i, ∑ j, c i * c j * min (s i) (s j)
def Fit (N p : ℕ) (s c : Fin k → ℝ) :=
    (∑ i, |c i|) ≤ 1 ∧ ∀ i, adm N p (s i)
def Uok (N : ℕ) (C : ℝ) := ∀ (p n : ℕ) (t : ℝ), p ∈ P N → n ∈ I N p → adm N p t →
    |U N t (n/p) - G N p t n| ≤ ((n/p).divisors.card:ℝ) * (C * A N^3 / L N)
def Actual (N p : ℕ) (s c : Fin k → ℝ) :=
    ∑ n ∈ I N p, (F N p s c n)^2 / W N (n/p)
def Model (N p : ℕ) (s c : Fin k → ℝ) :=
    ∑ r ∈ range (N+1), ArithmeticFunction.vonMangoldt r * (V N p s c (N-r))^2
def short (N p : ℕ) := (I N p).filter fun n => ((N-n:ℕ):ℝ) ≤ (N:ℝ) / L N^8
end QMix
