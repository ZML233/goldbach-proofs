import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Goal
namespace V16
open V17 Finset
noncomputable section

def Q (K : ℕ) : ℕ := ⌊h K ^ (1/4 : ℝ)⌋₊
def d (K : ℕ) := (Q K : ℝ)⁻¹
def rad (K : ℕ) := h K * d K
def xg (K : ℕ) (x : X K) (g : ℕ → ℝ) : X K :=
  fun i => arg K x i.val + g i.val / (2*Real.pi)
def f (G : ℂ → ℂ) (K : ℕ) (g : ℕ → ℝ) (x : X K) :=
  F G K (xg K x g)
def interval (K : ℕ) (b : ℝ) := t K - 150 ≤ b ∧ b ≤ t K + 7*K + 150
def slow (K : ℕ) (g : ℕ → ℝ) (b : ℝ) (x : X K) :=
  positiveSum K (Icc 1 K) (xg K x g) ((b:ℂ) - Complex.I * d K)
def twist (K : ℕ) (ε : ℝ) (y : X K) (n : ℕ) :=
  2*Real.pi * (if n ∈ mid K ε then y (Fin.ofNat (K+1) n)/(h K)^2 else y (Fin.ofNat (K+1) n))
def rotate (K : ℕ) (ε : ℝ) (x y : X K) : X K :=
  fun i => if i.val ∈ mid K ε then y i else Int.fract (arg K x i.val + y i)
def shift (K : ℕ) (ε : ℝ) (y : Ω K) : Ω K := (y.1, rotate K ε y.1 y.2)
end
end V16
