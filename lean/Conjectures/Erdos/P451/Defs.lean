import Mathlib

/-!
Erdős 451. Notation for the prime bands, the product of finite Fourier
expansions and the integer labels of their frequencies.

The height and frequency strategy is motivated by Adam Henriksson,
Short intervals for the prime avoidance problem of Erdős (2026),
https://zenodo.org/records/25166155, Sections 2–4.
We use only the support of a smoothed distribution and split off the
primes near the left endpoint before constructing it.
-/
noncomputable section
namespace Erdos451
open Finset Real

def band (k : ℕ) : Finset ℕ := (Ioo k (2*k)).filter Nat.Prime

def smallBand (k : ℕ) (δ : ℝ) : Finset ℕ :=
  (band k).filter fun p => (p : ℝ) - k < δ * k

def largeBand (k : ℕ) (δ : ℝ) : Finset ℕ :=
  (band k).filter fun p => δ * k ≤ (p : ℝ) - k

def pp (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

def scale (k : ℕ) : ℝ := (k : ℝ) / Real.log (2 * (k : ℝ))

def wave (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I)

def width (δ : ℝ) (p : ℕ) : ℕ := ⌊δ * p / 16⌋₊

def coeff {p : ℕ} (b : ℕ) (h : ZMod p) : ℂ :=
  ((∑ j ∈ range b, wave (-((h.valMinAbs : ℝ) * j / p))) / (b : ℂ)) ^ 4

def weight {p : ℕ} (h : ZMod p) : ℝ := 1 + ‖h.valMinAbs‖

def localSum {p : ℕ} [NeZero p] (c : ZMod p → ℂ) (t : ℕ) : ℂ :=
  ∑ h : ZMod p, c h * wave ((h.valMinAbs : ℝ) * t / p)

abbrev Freq (P : Finset ℕ) := (p : ↥P) → ZMod p.val

def theta {P : Finset ℕ} (R : ℕ) (h : Freq P) : ℝ :=
  (R : ℝ) * ∑ p : ↥P, ((h p).valMinAbs : ℝ) / (p.val : ℝ)

def gap (x : ℝ) : ℝ := |x - (round x : ℝ)|

def heightW {P : Finset ℕ} (h : Freq P) : ℝ := ∏ p : ↥P, weight (h p)

def prodCoeff {P : Finset ℕ} (c : (p : ↥P) → ZMod p.val → ℂ) (h : Freq P) : ℂ :=
  ∏ p : ↥P, c p (h p)

def waveSum (M N : ℕ) (x : ℝ) : ℂ := ∑ t ∈ Ico M (M+N), wave (x * t)

def supportSize {P : Finset ℕ} (h : Freq P) : ℕ :=
  (univ.filter fun p : ↥P => h p ≠ 0).card

end Erdos451
