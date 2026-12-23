import Conjectures.TriangleLogSaving.Fb05.Model
import Conjectures.TriangleLogSaving.Pf17.MajorArcs

noncomputable section
namespace Band
open Finset Filter
open Real (log)
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

-- On primes the two logarithmic weights cancel.
private lemma kernel_discrepancy (n : ℕ) :
    |M n - ((n:ℝ) - Chebyshev.theta n)| ≤ Chebyshev.psi n - Chebyshev.theta n := by
  have hsum : M n = (n:ℝ) + ∑ i ∈ Ioc 0 n, lam i * vonMangoldt i := by
    have hI : Icc 1 n = Ioc 0 n := Icc_succ_left_eq_Ioc 0 n
    simp [M, acc, kernel, hI, sum_add_distrib, Nat.card_Ioc]
  rw [hsum, add_sub_sub_cancel, Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.theta,
    Nat.floor_natCast, sum_filter, sum_filter, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hi : i.Prime
  · simp [hi, lam, Nat.primeFactorsList_prime hi, vonMangoldt_apply_prime hi]
  · simp [hi, abs_mul, lam_abs, abs_of_nonneg vonMangoldt_nonneg]

private lemma higher_powers (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Chebyshev.psi n - Chebyshev.theta n ≤ (n:ℝ)/(log n)^k := by
  have h := (isLittleO_log_rpow_rpow_atTop ((k+1:ℕ):ℝ)
    (show (0:ℝ) < 1/2 by norm_num)).bound (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually h] with n hn ho
  have hx : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hx
  have hu : (log n)^(k+1) ≤ 1/2 * √(n:ℝ) := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (pow_nonneg hl.le (k+1)), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      using ho
  refine (Chebyshev.psi_sub_theta_le hx.le).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  calc
    _ = 2 * √(n:ℝ) * (log n)^(k+1) := by rw [pow_succ]; ring
    _ ≤ 2 * √(n:ℝ) * (1/2 * √(n:ℝ)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (n:ℝ) := by nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

private lemma strong_of_theta
    (hpnt : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, |Chebyshev.theta n - n| ≤ (n:ℝ)/(log n)^k) :
    Strong M := by
  intro k
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hpnt (k+1), higher_powers (k+1),
    hl.eventually (eventually_ge_atTop 2)] with n hθ hψ hn
  have hlog : 0 < log n := by linarith only [hn]
  have h := abs_sub_le (M n) ((n:ℝ) - Chebyshev.theta n) 0
  rw [sub_zero, sub_zero, abs_sub_comm (n:ℝ)] at h
  refine (h.trans (add_le_add ((kernel_discrepancy n).trans hψ) hθ)).trans ?_
  rw [← add_div, pow_succ, div_mul_eq_div_div]
  apply (div_le_iff₀ hlog).mpr
  rw [div_mul_eq_mul_div]
  rw [← mul_two]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)

-- Use the modulus one estimate of PF17 at the endpoint.
theorem kernel_strong : Strong M := by
  apply strong_of_theta
  intro k
  filter_upwards [PF.arc_sw 0 k] with n hn
  have hcut : PF.cut n - 1 ≤ n := by
    rw [PF.cut, Nat.add_sub_cancel]
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.pow_nthRoot_le (.inl (by decide)))
  have hs := hn n 1 1 hcut le_rfl le_rfl (by simp) (Nat.coprime_one_right _)
  simpa only [Nat.modEq_one, ite_true, Nat.totient_one, Nat.cast_one, div_one, PF.theta,
    Chebyshev.theta, Nat.floor_natCast, sum_filter] using hs

end Band
end
