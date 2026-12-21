import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Defs
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Prior

noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace V17

def pairs (K : ℕ) (ε : ℝ) := range (M K ε) ×ˢ range (M K ε)
def cut (v : ℝ) := if |v| ≤ 1 then (1:ℝ) else
    if |v| < 2 then Real.cos (Real.pi * (|v|-1)/2)^2 else 0
def damp (v : ℝ) := cut v * Real.exp (-v)
def bump (K j : ℕ) (z : ℂ) :=
  let s := (z.re - center K j) / lam K
  if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
def roots (G : ℂ → ℂ) (K : ℕ) (x : X K) (l : ℝ) :=
  {z : ℂ | t K < z.re ∧ z.re < t K + len K ∧ |l * z.im| ≤ 2 ∧ F G K x z = 0}
def baseL (K : ℕ) := 2*h K + 10
def covers (G : ℂ → ℂ) (K : ℕ) (x : X K) (s : Finset ℂ) :=
  ∀ z, z ∈ s ↔ z ∈ roots G K x (baseL K)
def ordZ (G : ℂ → ℂ) (K : ℕ) (x : X K) (z : ℂ) := analyticOrderNatAt (F G K x) z
def hw (K : ℕ) (b : ℝ) (z : ℂ) := hat (h K*(z.re-b))
def cell (s : Finset ℂ) (K : ℕ) (b : ℝ) :=
  s.filter fun z => |h K * (z.re-b)| ≤ Real.pi
def countZ (G : ℂ → ℂ) (K : ℕ) (x : X K) (s : Finset ℂ) (b : ℝ) : ℝ :=
  ∑ z ∈ cell s K b, (ordZ G K x z : ℝ)
def wave (G : ℂ → ℂ) (K j : ℕ) (x : X K) (s : Finset ℂ) (b : ℝ) : ℂ :=
  ∑ z ∈ cell s K b, ((ordZ G K x z : ℝ) * hw K b z * bump K j z *
    damp (2*h K*z.im) : ℝ) * e (2*h K*z.re)
def central (K : ℕ) (ε : ℝ) (r : ℤ) := |(r:ℝ)| ≤ R K ε * P K / M K ε
def post (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (j : ℕ) (x : X K) :=
  (∑ l ∈ pairs K ε, e (-(u K ε l.1 l.2 * center K j)) *
    Am17.window G K (L K ε l.1 l.2) j x) / ((M K ε:ℂ) * P K)
def ideal (G : ℂ → ℂ) (K : ℕ) (c : ℝ) (v : ℂ) :=
  -e (2*h K*c - 2*(theta G c).re) * (star v / v)
def amp (K : ℕ) (ε : ℝ) (A D : ℂ) : Prop :=
  Real.sqrt (B K ε)/2 ≤ ‖A‖ ∧ ‖A‖ ≤ 8*Real.sqrt (B K ε) ∧
  Real.sqrt (B K ε)/200 ≤ ‖D‖ ∧ ‖D‖ ≤ 8*Real.sqrt (B K ε)/100
end V17
