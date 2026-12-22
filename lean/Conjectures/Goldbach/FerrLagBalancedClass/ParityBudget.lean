import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Spectral estimates for the two exponent parities. A single parity
   need not obey the cutoff, which constrains only their mean square.
   These two inequalities combine the different admissible sign patterns. -/
namespace LagBalanced

lemma parity_one {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u^2+v^2 ≤ 2) :
    4*u^2*v+u+v^5 ≤ 6 := by
  have hh : (2-u^2)*(4+u^4)^2 ≤ (6-u)^2 := by
    have he : (6-u)^2 - (2-u^2)*(4+u^4)^2 =
        (u-1)^2 * ((u-2)^2 + 4*u^2 + 14*u^3 + 7*u^4 + u^6 + 2*u^7 + u^8) := by ring
    rw [← sub_nonneg,he]
    positivity
  have he : v*(4+u^4) ≤ 6-u := by
    apply le_of_sq_le_sq _ (by nlinarith only [h,sq_nonneg v,sq_nonneg (u-1)])
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (show v^2 ≤ 2-u^2 by linarith) (sq_nonneg _)).trans hh
  have hf := pow_le_pow_left₀ (sq_nonneg v) (show v^2 ≤ 2-u^2 by linarith) 2
  linarith only [he,mul_le_mul_of_nonneg_left hf hv]

lemma parity_two {u v : ℝ} (hu : 0 ≤ u) (h : u^2+v^2 ≤ 2) :
    2*u*v^2 + (u^2*v)^2 ≤ 3 := by
  have ht : (2*u+u^4)*(2-u^2) ≤ 3 := by
    have he : 3 - (2*u+u^4)*(2-u^2) =
        (u-1)^2 * (3+2*u+u^2+2*u^3+u^4) := by ring
    rw [← sub_nonneg,he]
    positivity
  linarith only [ht,mul_le_mul_of_nonneg_left (show v^2 ≤ 2-u^2 by linarith)
    (show 0 ≤ 2*u+u^4 by positivity)]

/-- The residue zero uses four equal signs and one opposite sign. -/
theorem zero_budget {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u^2+v^2 ≤ 2)
    (x y : ℝ) :
    2*u^2*v*x^2 + 2*v^2*u*y^2 + (u^3+v^3)*x*y ≤ 3*(x^2+y^2) := by
  have h' : v^2+u^2 ≤ 2 := by linarith
  have hx := mul_le_mul_of_nonneg_right (parity_one hu hv h) (sq_nonneg x)
  have hy := mul_le_mul_of_nonneg_right (parity_one hv hu h') (sq_nonneg y)
  have hx' := mul_nonneg hu (sq_nonneg (x-u^2*y))
  have hy' := mul_nonneg hv (sq_nonneg (y-v^2*x))
  linarith only [hx,hy,hx',hy']

/-- Three signs of one parity and two of the other suffice for the other two residues. -/
theorem other_budget {u v : ℝ} (hu : 0 ≤ u) (h : u^2+v^2 ≤ 2) (x y : ℝ) :
    2*u*v^2*x^2 + 2*u^2*v*x*y ≤ 3*x^2+y^2 := by
  have hx := mul_le_mul_of_nonneg_right (parity_two hu h) (sq_nonneg x)
  linarith only [hx,sq_nonneg (u^2*v*x-y)]

end LagBalanced
