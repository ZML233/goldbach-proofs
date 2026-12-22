import Mathlib

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical ComplexConjugate
namespace LWin

def e (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
def K (b s : ℝ) := if s = 0 then b^2 else (Real.sin (Real.pi*b*s)/(Real.pi*s))^2
def tent (a b x : ℝ) := max 0 (1 - |x-a| / b)
def amp {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ) (s : ℝ) :=
  ∑ i, c i * e (s*x i)
def mass {k : ℕ} (c : Fin k → ℂ) := ∑ i, ‖c i‖^2
def wt {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ) (b s : ℝ) :=
  ‖amp x c s‖^2*K b s
def phase (t : ℝ) (n : ℕ) :=
  Complex.exp (((-t * Real.log n : ℝ) : ℂ) * Complex.I)
def level (q : ℕ) (t b : ℝ) := Real.log ((q:ℝ) * (3 + |t| + 1/b))
def shift (t s : ℝ) := t + 2 * Real.pi * s
def height (q : ℕ) (y : ℝ) := Real.log ((q:ℝ) * (2 + |y|))

theorem K_nn (b s : ℝ) : 0 ≤ K b s := by unfold K; split <;> positivity
theorem wt_nn {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ) (b s : ℝ) :
    0 ≤ wt x c b s := mul_nonneg (sq_nonneg _) (K_nn ..)

theorem e_norm (t : ℝ) : ‖e t‖ = 1 := by simp [e,Complex.norm_exp]
theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem e_neg (x : ℝ) : e (-x) = conj (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, Complex.ofReal_neg, neg_mul]
