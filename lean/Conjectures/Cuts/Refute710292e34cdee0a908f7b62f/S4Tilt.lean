import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Defs
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4
def N (l : ℕ) := ⌈Real.exp ((l:ℝ)^4)⌉₊
def A (l : ℕ) : ℝ := (l:ℝ)^8
def tau (k : ℤ) : ℝ := 8*Real.pi*k
def zetaPt (l : ℕ) (k : ℤ) := ((A l:ℂ) + Complex.I * (tau k:ℂ))
def modes (l : ℕ) := Icc (-(N l:ℤ)) (N l:ℤ)
def band (K l : ℕ) := (Nat.primesLE K).filter fun p =>
  1/(N l:ℝ) ≤ y K p ∧ y K p ≤ 1/(l:ℝ)^4
def q (K l p : ℕ) := Real.exp (-(A l)*y K p) / Real.sqrt p
def ph (K : ℕ) (x : X K) (p : ℕ) := e (2*Real.pi*x (Fin.ofNat (K+1) p))
def mob (q : ℝ) (u : ℂ) : ℂ := (u+q)/(1+q*u)
def mask (K _l p : ℕ) (k : ℤ) := e (-(tau k)*y K p)
def Rband (K l : ℕ) (x : X K) (k : ℤ) :=
  ∏ p ∈ band K l, (1 - (q K l p:ℂ) * ph K x p * mask K l p k)⁻¹
def Rtilt (K l : ℕ) (x : X K) (k : ℤ) :=
  ∏ p ∈ band K l, (1 - (q K l p:ℂ) * mob (q K l p) (ph K x p) * mask K l p k)⁻¹
def centerMass (K l : ℕ) := ∏ p ∈ band K l, (1 - (q K l p)^2)⁻¹
def cosCost (K l : ℕ) (k : ℤ) :=
  ∑ p ∈ band K l, (q K l p)^2 * ((mask K l p k).re - 1)
def noise (K l : ℕ) (x : X K) (k : ℤ) :=
  ∑ p ∈ band K l, (q K l p)^2 * ((ph K x p)^2 * (mask K l p k - 1)).re
def rootSum (K l : ℕ) (x : X K) :=
  ∑ p ∈ band K l, Real.log ‖1 + (q K l p:ℂ) * ph K x p‖
def tailLog (K l : ℕ) (x : X K) (k : ℤ) :=
  Real.log ‖prodL K x (zetaPt l k) / D K x‖ -
    Real.log ‖Rband K l x k / Rband K l x 0‖
def besselValue (K l : ℕ) (x : X K) :=
  ∑ k ∈ modes l, ‖prodL K x (zetaPt l k) / (zetaPt l k * D K x)‖^2
end SM4
end
