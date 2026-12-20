import Conjectures.Erdos.P114.M0104
noncomputable section
open Polynomial
namespace EHP
theorem norm_eval_le_of_coeff_bound (q : ℂ[X]) (d : ℕ) (hd : q.natDegree ≤ d)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j ≤ d, ‖q.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖q.eval z‖ ≤ (d + 1 : ℝ) * C₀ * ‖z‖ ^ d := by
  rw [eval_eq_sum_range' (hd.trans_lt (Nat.lt_succ_self d))]
  calc
    _ ≤ ∑ j ∈ Finset.range (d + 1), ‖q.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (d + 1), C₀ * ‖z‖ ^ d := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, norm_pow]
      apply mul_le_mul (hc j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj))
        (pow_le_pow_right₀ hz (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj))
        (by positivity) hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]; ring
theorem centered_remainder_natDegree_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) :
    (p - X ^ p.natDegree).natDegree ≤ p.natDegree - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub, coeff_X_pow]
  by_cases he : j = p.natDegree
  · rw [he, hp.coeff_natDegree]
    simp
  · rw [ite_eq_right he]
    by_cases hnext : j = p.natDegree - 1
    · simpa only [hnext, sub_zero, IsCentered] using hc
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
def eulerResidual (p : ℂ[X]) : ℂ[X] :=
  X * p.derivative - C (p.natDegree : ℂ) * p
theorem eulerResidual_coeff (p : ℂ[X]) (j : ℕ) :
    (eulerResidual p).coeff j = ((j : ℂ) - p.natDegree) * p.coeff j := by
  cases j with
  | zero => simp [eulerResidual]
  | succ j =>
    simp only [eulerResidual, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul,
      Nat.cast_add, Nat.cast_one]
    ring
theorem eulerResidual_natDegree_le (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hc : IsCentered p) : (eulerResidual p).natDegree ≤ p.natDegree - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [eulerResidual_coeff]
  by_cases he : j = p.natDegree
  · simp [he]
  · by_cases hnext : j = p.natDegree - 1
    · rw [hnext, show p.coeff (p.natDegree - 1) = 0 from hc, mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
theorem centered_polynomial_tail_bounds (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖p.eval z - z ^ p.natDegree‖ ≤
        (p.natDegree - 1 : ℝ) * C₀ * ‖z‖ ^ (p.natDegree - 2) ∧
    ‖z * p.derivative.eval z - (p.natDegree : ℂ) * p.eval z‖ ≤
        (p.natDegree : ℝ) * ((p.natDegree - 1 : ℝ) * C₀) * ‖z‖ ^ (p.natDegree - 2) := by
  have hncast : ((p.natDegree - 2 : ℕ) : ℝ) + 1 = p.natDegree - 1 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  constructor
  · have H := norm_eval_le_of_coeff_bound (p - X ^ p.natDegree) (p.natDegree - 2)
      (centered_remainder_natDegree_le p hp hn hcenter) C₀ hC (fun j hj => by
        have hjn : j < p.natDegree := by omega
        simpa only [coeff_sub, coeff_X_pow, ite_eq_right hjn.ne, sub_zero] using hc j hjn) z hz
    simpa only [eval_sub, eval_pow, eval_X, hncast] using H
  · have H := norm_eval_le_of_coeff_bound (eulerResidual p) (p.natDegree - 2)
      (eulerResidual_natDegree_le p hn hcenter) ((p.natDegree : ℝ) * C₀) (by positivity)
      (fun j hj => by
        have hjn : j < p.natDegree := by omega
        rw [eulerResidual_coeff, norm_mul]
        have hjr : (j : ℝ) ≤ p.natDegree := by exact_mod_cast hjn.le
        have hnorm : ‖(j : ℂ) - p.natDegree‖ ≤ (p.natDegree : ℝ) := by
          rw [← Complex.ofReal_natCast j, ← Complex.ofReal_natCast p.natDegree,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr hjr)]
          linarith [Nat.cast_nonneg (α := ℝ) j]
        exact mul_le_mul hnorm (hc j hjn) (norm_nonneg _) (by positivity)) z hz
    simp only [eulerResidual, eval_sub, eval_mul, eval_X, eval_C, hncast] at H
    convert H using 1; ring
end EHP
