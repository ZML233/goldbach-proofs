import Conjectures.TriangleLogSaving.B05bV2.Remainder
import Conjectures.TriangleLogSaving.B05bV2.GridIntegral

/-! Absolute integral of the centered density. -/

noncomputable section
namespace TLSJoin
open Finset Real MeasureTheory

theorem totalGrid_int {n : ℕ} (h : Active n) :
    (∫ u in cutoff..L n, totalGrid n u) ≤ 12*budget n := by
  have hc : 0 ≤ cutoff := by linarith [cutoff_ge]
  have hl : cutoff ≤ L n := by linarith [h.past]
  refine (intervalIntegral.integral_mono_interval hc hl le_rfl
    (Filter.Eventually.of_forall (totalGrid_nonneg n))
    ((totalGrid_cont n).intervalIntegrable _ _)).trans ?_
  unfold totalGrid
  rw [intervalIntegral.integral_finsetSum (fun i _ => grid_int i _ _)]
  refine (sum_le_sum (fun i hi => grid_interval (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,budget]
  push_cast
  have hp : (n:ℝ)+1 ≤ (n+1:ℝ)^3 :=
    le_self_pow₀ (by simp) (by decide : (3:ℕ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (L n))]

theorem exp_change (F : ℝ → ℝ) (a b : ℝ) :
    (∫ x in exp a..exp b, F x) = ∫ u in a..b, F (exp u)*exp u :=
  (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := exp) (f' := exp)
    (g := F) continuous_exp.continuousOn (fun u _ => hasDerivAt_exp u)
    (fun u _ => (exp_pos u).le)).symm

theorem sqrt_exp_integral (n : ℕ) :
    (∫ u in cutoff..L n, exp (u/2)) ≤ 2*T n := by
  have he (u : ℝ) : HasDerivAt (fun v : ℝ => 2 * exp (v/2)) (exp (u/2)) u := by
    convert (((hasDerivAt_id' u).div_const 2).exp.const_mul 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold T
  linarith [exp_pos (cutoff/2)]

theorem g_exp_bound {n : ℕ} (h : Active n) {u : ℝ} (hu : cutoff ≤ u) (hu' : u ≤ L n) :
    |g (exp u)| *exp u ≤ 2*T n*totalGrid n u + 42*budget n * exp (u/2) := by
  have hx₀ : x₀ ≤ exp u := exp_le_exp.mpr hu
  have he := congrArg abs (g_scaled hx₀)
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    log_exp,← exp_half] at he
  have hb := (Complex.abs_re_le_norm _).trans
    (W_total h (u := u) (by linarith [cutoff_ge]) (by linarith))
  have ht : exp (u/2) ≤ T n := exp_le_exp.mpr (by linarith)
  calc
    _ = exp (u/2)*(exp (u/2)*|g (exp u)|) := by
      rw [← mul_assoc,← exp_add,add_halves,mul_comm]
    _ ≤ exp (u/2)*(2*(totalGrid n u + 21*budget n)) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = 2*exp (u/2)*totalGrid n u + 42*budget n * exp (u/2) := by ring
    _ ≤ _ := by have := totalGrid_nonneg n u; gcongr

theorem mass_tail {n : ℕ} (h : Active n) :
    (∫ x in x₀..halfX n, |g x|) ≤ 108*T n*budget n := by
  have hl : cutoff ≤ L n := by linarith [h.past]
  have hi : IntervalIntegrable (fun u => |g (exp u)| *exp u) volume cutoff (L n) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hl]
    exact (g_cont.abs.comp (s := Set.Icc cutoff (L n)) continuous_exp.continuousOn
      (fun _ hu => exp_le_exp.mpr hu.1)).mul continuous_exp.continuousOn
  have h₁ := ((totalGrid_cont n).intervalIntegrable (μ := volume) cutoff (L n)).const_mul (2*T n)
  have h₂ : IntervalIntegrable (fun u => 42*budget n * exp (u/2)) volume cutoff (L n) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [x₀,halfX,exp_change]
  refine (intervalIntegral.integral_mono_on hl hi (h₁.add h₂)
    (fun u hu => g_exp_bound h hu.1 hu.2)).trans ?_
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have ht := T_pos n
  have hb := budget_pos n
  refine (add_le_add (mul_le_mul_of_nonneg_left (totalGrid_int h) (by positivity))
    (mul_le_mul_of_nonneg_left (sqrt_exp_integral n) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem mass_bound {n : ℕ} (h : Active n) :
    (∫ x in (1:ℝ)..halfX n, |g x|) ≤ 110*T n*budget n := by
  have hi : (∫ x in (1:ℝ)..x₀, |g x|) ≤ T n := by
    have hx : 1 ≤ x₀ := by linarith [x₀_ge]
    refine (intervalIntegral.integral_mono_on hx (g_int 1 x₀).abs
      intervalIntegrable_const (fun x _ => g_abs x)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    linarith [h.start]
  rw [← intervalIntegral.integral_add_adjacent_intervals (g_int 1 x₀).abs (g_int _ _).abs]
  linarith [mass_tail h,le_mul_of_one_le_right (T_pos n).le (budget_one n),T_pos n]

end TLSJoin
