import Conjectures.TriangleLogSaving.Fb05.Model

namespace Band
open Finset Filter
open Real (log exp)

private theorem log_small_d {n d : ℕ} (hd : 1 ≤ d) (h : d ≤ D n) :
    log d ≤ √(√(log n)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have h' : (d:ℝ) ≤ exp (√(√(log n))) :=
    (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.exp_pos _).le)
  simpa only [Real.log_exp] using Real.log_le_log hd' h'

private theorem log_large_q {n d : ℕ} (hn : 0 < n) (hl : 16 ≤ log n)
    (hd : 1 ≤ d) (hlog : log d ≤ √(√(log n))) :
    0 < n / d ∧ log n ≤ 3 * log (n / d : ℕ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have h₁ : √(log n) ≤ log n / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    nlinarith
  have h₂ : √(√(log n)) ≤ log n / 2 :=
    (Real.sqrt_le_sqrt (show √(log n) ≤ log n by linarith)).trans h₁
  have hdn : d ≤ n := by
    have hdn' := (Real.log_le_log_iff hd' (by positivity : 0 < (n:ℝ))).mp
      (show log d ≤ log n by linarith)
    exact_mod_cast hdn'
  have hq : 0 < n / d := Nat.div_pos hdn hd
  refine ⟨hq, ?_⟩
  have hh : (n:ℝ) ≤ (d:ℝ) * (2 * ((n / d : ℕ):ℝ)) := by
    have ha : n ≤ d * (2 * (n / d)) :=
      (Nat.lt_mul_div_succ n hd).le.trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast ha
  have hh' := Real.log_le_log (by positivity) hh
  rw [Real.log_mul hd'.ne' (by positivity), Real.log_mul (by norm_num) (by positivity)] at hh'
  linarith [Real.log_two_lt_d9]

private theorem kernel_mass (n : ℕ) (hl : 16 ≤ log n) :
    (∑ d ∈ Icc 1 (D n), |kernel d| * (d:ℝ)⁻¹) ≤ 4 * √(log n) := by
  let t := √(√(log n))
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
  have hh : (∑ d ∈ Icc 1 (D n), (d:ℝ)⁻¹) ≤ 1+t := by
    have hh' := harmonic_floor_le_one_add_log (exp t)
      (Real.one_le_exp_iff.mpr (by linarith))
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      Real.log_exp, D, t] using hh'
  calc
    _ ≤ ∑ d ∈ Icc 1 (D n), (1+t) * (d:ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (by positivity)
      obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
      unfold kernel
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, lam_abs, one_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact add_le_add le_rfl (ArithmeticFunction.vonMangoldt_le_log.trans
        (log_small_d hd₁ hd₂))
    _ = (1+t) * ∑ d ∈ Icc 1 (D n), (d:ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ (1+t) * (1+t) := mul_le_mul_of_nonneg_left hh (by linarith)
    _ ≤ 4 * √(log n) := by
      have ht' : t^2 = √(log n) := Real.sq_sqrt (Real.sqrt_nonneg _)
      nlinarith

private theorem L_quotient {n N k d : ℕ} {c : ℝ} (hc : 0 < c)
    (hreg : ∀ q : ℕ, N ≤ q → |L q| ≤ c * (q:ℝ) / (√(log q))^k)
    (hn : 0 < n) (hl : 16 ≤ log n) (hN : 3 * log (N+1:ℕ) ≤ log n)
    (hd : d ∈ Icc 1 (D n)) :
    |L (n/d)| ≤ (d:ℝ)⁻¹ * (c * (n:ℝ) * 2^k / (√(log n))^k) := by
  obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
  obtain ⟨hq, hq'⟩ := log_large_q hn hl hd₁ (log_small_d hd₁ hd₂)
  have hNq : N+1 ≤ n/d := by
    have hNq' : ((N+1:ℕ):ℝ) ≤ ((n/d:ℕ):ℝ) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      linarith
    exact_mod_cast hNq'
  have hqlog : 0 < log (n/d:ℕ) := by linarith
  have hnlog : 0 < log n := by linarith
  have hs : √(log n) ≤ 2 * √(log (n/d:ℕ)) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hqlog.le]⟩
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd₁)
  have hqn : ((n/d:ℕ):ℝ) ≤ (n:ℝ) / d := by
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self n d
  refine (hreg _ (Nat.le_of_succ_le hNq)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ c * ((n:ℝ) / d) * (2 * √(log (n/d:ℕ)))^k := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem bound_part1 (k : ℕ) (hr : Reg L k) : Soft part1 k := by
  obtain ⟨c,hc,hr⟩ := hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 hr
  refine ⟨4 * c * 2^k, by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_ge_atTop 16),
    hlog.eventually (eventually_ge_atTop (3 * log (N+1:ℕ)))] with n hn hl hN'
  let b := c * (n:ℝ) * 2^k / (√(log n))^k
  have hb : 0 ≤ b := by unfold b; positivity
  unfold part1
  calc
    _ ≤ ∑ d ∈ Icc 1 (D n), |kernel d * L (n/d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 (D n), |kernel d| * (d:ℝ)⁻¹ * b := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (L_quotient hc hN hn hl hN' hd) (abs_nonneg _)
    _ = (∑ d ∈ Icc 1 (D n), |kernel d| * (d:ℝ)⁻¹) * b := (sum_mul _ _ _).symm
    _ ≤ 4 * √(log n) * b := mul_le_mul_of_nonneg_right (kernel_mass n hl) hb
    _ = _ := by unfold b; ring

end Band
