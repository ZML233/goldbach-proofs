import Conjectures.Erdos.P114.M0056
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialLinearKernel (c x : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  r^(x-1) * (c/r)^(2*(k+1))
theorem radialLinearKernel_nonneg (c x : ℝ) (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ radialLinearKernel c x k r := by
  unfold radialLinearKernel
  exact mul_nonneg (Real.rpow_nonneg hr _) (even_two.mul_right (k+1) |>.pow_nonneg _)
theorem radialLinearKernel_eq (c x : ℝ) (k : ℕ) (r : ℝ) (hr : 0 < r) :
    radialLinearKernel c x k r = c^(2*(k+1)) * r^(x-1-(2*(k+1) : ℕ)) := by
  unfold radialLinearKernel
  rw [div_pow, ← Real.rpow_natCast r, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  calc
    _ = c^(2*(k+1)) * (r^(x-1) * r^(-((2*(k+1) : ℕ) : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; congr 2
theorem radialLinearKernel_integral (c x R : ℝ) (k : ℕ) (hR : 0 < R) (hx : x < 2) :
    IntegrableOn (radialLinearKernel c x k) (Ioi R) ∧
      (∫ r in Ioi R, radialLinearKernel c x k r) =
        R^x * linearTailWeight ((c/R)^2) x k := by
  have hk : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hp : x-1-((2*(k+1) : ℕ) : ℝ) < -1 := by push_cast; linarith
  have he : radialLinearKernel c x k =ᵐ[volume.restrict (Ioi R)]
      (fun r => c^(2*(k+1)) * r^(x-1-((2*(k+1) : ℕ) : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialLinearKernel_eq c x k r (hR.trans hr)
  have hi := (integrableOn_Ioi_rpow_of_lt hp hR).const_mul (c^(2*(k+1)))
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, integral_Ioi_rpow_of_lt hp hR]
  rw [show x-1-((2*(k+1) : ℕ) : ℝ)+1 = x-((2*(k+1) : ℕ) : ℝ) by ring]
  rw [Real.rpow_sub hR, Real.rpow_natCast]
  unfold linearTailWeight
  rw [← pow_mul, div_pow]
  have hd : (x - ((2*(k+1) : ℕ) : ℝ)) = -(2*(k+1 : ℕ)-x) := by push_cast; ring
  rw [hd, div_neg, neg_div, neg_neg]
  ring
theorem radialLinearKernel_le (c x R r : ℝ) (k : ℕ)
    (hc : 0 ≤ c) (hR : 0 < R) (hr : R ≤ r) :
    radialLinearKernel c x k r ≤ c^2 * ((c/R)^2)^k * r^(x-3) := by
  have hr0 : 0 < r := hR.trans_le hr
  have hcr : 0 ≤ c/r := div_nonneg hc hr0.le
  have hratio : c/r ≤ c/R := div_le_div_of_nonneg_left hc hR hr
  have hp : (c/r)^(2*(k+1)) = (c/r)^2 * ((c/r)^2)^k := by
    rw [Nat.mul_add, pow_add, Nat.mul_one, pow_mul]
    ring
  have hprod : r^(x-1) * (c/r)^2 = c^2 * r^(x-3) := by
    rw [div_pow, ← Real.rpow_natCast r 2, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
    calc
      _ = c^2 * (r^(x-1) * r^(-(2 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hr0]; congr 2; ring
  unfold radialLinearKernel
  rw [hp, ← mul_assoc, hprod]
  calc
    _ ≤ (c^2 * r^(x-3)) * ((c/R)^2)^k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hcr hratio 2) k) (by positivity)
    _ = _ := by ring
end EHP
