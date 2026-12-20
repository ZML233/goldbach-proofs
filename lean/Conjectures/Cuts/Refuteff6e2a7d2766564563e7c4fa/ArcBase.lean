import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Concrete

/-! Common definitions for summation by parts, thinning and the prime sum.
The sign and order of factors in phase agree with Goldbach.e. -/

namespace GN06.Arc
open Finset GN06.ColumnGraph GN06.ColumnGraph.Concrete
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

@[simp] theorem phase_int (a : ℤ) : phase (a : ℝ) = 1 := by
  unfold phase
  rw [Complex.ofReal_intCast]
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  ring

def series (J M r : ℕ) (F : ℤ → ℝ) (ξ : ℝ) : ℂ :=
  ∑ t ∈ range J, (F ((r:ℤ)+(M:ℤ)*t) : ℂ) * phase (t*ξ)

def common (M K d : ℕ) : Finset ℕ :=
  (primes M K).filter fun p => p ∣ d

def unitWeight (q n : ℕ) : ℝ :=
  if n.Coprime q then (q:ℝ) / q.totient else 0

def logPrime (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def unitMean (q : ℕ) [NeZero q] (A : ℕ → ℂ) : ℂ :=
  (∑ u : (ZMod q)ˣ, A (u : ZMod q).val) / (q.totient:ℂ)

def mean (q : ℕ) (A : ℕ → ℂ) : ℂ :=
  (∑ n ∈ range q, A n) / (q:ℂ)

end
end GN06.Arc
