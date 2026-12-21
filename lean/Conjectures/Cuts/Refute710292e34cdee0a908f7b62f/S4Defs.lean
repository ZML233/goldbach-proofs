import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Base
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

def y (K n : ℕ) := Real.log n / h K
def a (K : ℕ) (x : X K) (n : ℕ) := mult K x n / (Real.sqrt n : ℂ)
def pre (K : ℕ) (x : X K) (v : ℝ) :=
  ∑ n ∈ Icc 1 K with y K n ≤ v, a K x n
def sumF (K : ℕ) (x : X K) := ∑ n ∈ Icc 1 K, a K x n
def H (K : ℕ) (x : X K) (z : ℂ) :=
  ∑ n ∈ Icc 1 K, a K x n * Complex.exp (Complex.I*z*(1-(y K n:ℂ)))
def speed (K : ℕ) (x : X K) := |(deriv (H K x) 0 / sumF K x).im|
def big (K : ℕ) := (Nat.primesLE K).filter (fun p => 3/4 < y K p)
def varS (K : ℕ) (x : X K) :=
  ∑ p ∈ big K, ‖pre K x (1-y K p)‖^2 / (p:ℝ)
def S (K : ℕ) (x : X K) := Real.sqrt (varS K x)
def fac (K p : ℕ) (s : ℂ) :=
  Complex.exp (-s*(y K p:ℂ)) / (Real.sqrt p : ℂ)
def prodL (K : ℕ) (x : X K) (s : ℂ) :=
  ∏ p ∈ Nat.primesLE K, (1 - mult K x p * fac K p s)⁻¹
def D (K : ℕ) (x : X K) := prodL K x 1
def Z (K : ℕ) (x : X K) (s : ℂ) := Real.log ‖prodL K x s / D K x‖
def test (K : ℕ) (x : X K) (s : ℂ) :=
  ∫ v in Set.Icc (0:ℝ) (1/4), Complex.exp (-s*(v:ℂ))*pre K x v
def lin (K : ℕ) (x : X K) (s : ℂ) :=
  ∑ p ∈ Nat.primesLE K, (mult K x p * (fac K p s - fac K p 1)).re
def cov (K : ℕ) (s r : ℂ) :=
  (∑ p ∈ Nat.primesLE K, ((fac K p s - fac K p 1) * star (fac K p r - fac K p 1)).re) / 2
def target : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ K : ℕ, N ≤ K ∧
    Integrable (speed K) (μ K) ∧ (∫ x, speed K x ∂μ K) ≤ δ
end SM4
end
