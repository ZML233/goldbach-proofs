import Mathlib

noncomputable section
open Finset
namespace Hybrid

def n (q t a h : ℕ) := (a*q+h*t) % (q*t)
def K (q t s : ℕ) : ℝ := ((t:ℝ)+s)⁻¹ + ((t:ℝ)+((q*t-s:ℕ):ℝ))⁻¹
def W (q t a h : ℕ) := K q t (n q t a h)
def V (L : ℕ) (w : ℕ → ℂ) := ‖w 0‖ + ∑ i ∈ range (L-1), ‖w (i+1) - w i‖
def e (q : ℕ) [NeZero q] (s j : ℕ) := ZMod.stdAddChar ((s:ZMod q)*(j:ZMod q))
end Hybrid
