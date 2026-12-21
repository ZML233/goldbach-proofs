import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Defs
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Sums

noncomputable section
open MeasureTheory Finset V17
open scoped Classical ComplexConjugate
namespace V16

theorem e_xg {K n : ℕ} (hn : n ≤ K) (x : X K) (g : ℕ → ℝ) :
    e (2 * Real.pi * xg K x g (Fin.ofNat (K+1) n)) = mult K x n * e (g n) := by
  have hv : (Fin.ofNat (K+1) n).val = n := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hn)
  have hp : 2 * Real.pi ≠ 0 := by positivity
  simp only [xg, hv, mul_add, mul_div_cancel₀ _ hp, mult, e, Complex.ofReal_add,
    Complex.exp_add]

theorem positiveSum_xg_moment {K : ℕ} (hk : 2 ≤ K) (g : ℕ → ℝ) (z : ℂ) :
    Integrable (fun x => ‖positiveSum K (Icc 1 K) (xg K x g) z‖ ^ 2) (μ K) ∧
    (∫ x, ‖positiveSum K (Icc 1 K) (xg K x g) z‖ ^ 2 ∂μ K) ≤
      (1 + h K) * Real.exp (2 * h K * max 0 z.im) := by
  let c := fun n : ℕ =>
    e (g n) * Complex.exp (-Complex.I * z * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)
  have he (x : X K) : positiveSum K (Icc 1 K) (xg K x g) z =
      ∑ n ∈ Icc 1 K, c n * mult K x n := by
    refine sum_congr rfl fun n hn => ?_
    rw [e_xg (mem_Icc.mp hn).2]
    unfold c
    ring
  simp_rw [he]
  refine ⟨integrable_mult_sum_norm_sq K _ c, ?_⟩
  rw [mult_parseval_of_subset K _ c (Subset.rfl)]
  have hc (n : ℕ) (hn : n ∈ Icc 1 K) :
      ‖c n‖ ≤ Real.exp (h K * max 0 z.im) / Real.sqrt n := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hnK : (n:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hn).2
    have hl := Real.log_nonneg hn1
    have hu : Real.log n ≤ h K := Real.log_le_log (by linarith) hnK
    have hg : ‖e (g n)‖ = 1 := by simp [e, Complex.norm_exp]
    unfold c
    rw [norm_div, norm_mul, hg, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.I_re, Complex.I_im, zero_mul, zero_add, mul_zero, sub_zero,
      neg_mul, one_mul, zero_sub, neg_neg]
    have hh : 0 ≤ h K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
    rw [mul_comm z.im]
    rcases le_total 0 z.im with hi | hi
    · exact mul_le_mul hu (le_max_right _ _) hi hh
    · exact (mul_nonpos_of_nonneg_of_nonpos hl hi).trans (mul_nonneg hh (le_max_left _ _))
  refine (mult_coeff_sq_le K _ c _ (Subset.rfl) hc).trans_eq ?_
  rw [sq, ← Real.exp_add, mul_comm _ (1 + h K)]
  congr 2
  ring


private lemma weighted_moment_le {H a y m : ℝ} (hh : 1 ≤ H) (ha : |a - H * y| ≤ 1)
    (hm : m ≤ (1 + H) * Real.exp (2 * H * max 0 y)) :
    Real.exp (-a) ^ 2 * m ≤ 2 * Real.exp 2 * H * Real.exp (2 * H * |y|) := by
  have hh0 : 0 ≤ H := by linarith
  have he : -a + -a + 2 * H * max 0 y ≤ 2 + 2 * H * |y| := by
    have hlo := (abs_le.mp ha).1
    rcases le_total 0 y with hy | hy
    · rw [max_eq_right hy, abs_of_nonneg hy]
      linarith [mul_nonneg hh0 hy]
    · rw [max_eq_left hy, abs_of_nonpos hy]
      linarith
  calc
    _ ≤ Real.exp (-a) ^ 2 * ((1 + H) * Real.exp (2 * H * max 0 y)) :=
      mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = (1 + H) * Real.exp (-a + -a + 2 * H * max 0 y) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ (2 * H) * Real.exp (2 + 2 * H * |y|) :=
      mul_le_mul (by linarith) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

private lemma norm_three_sq_le (r p q x y : ℂ) {C : ℝ} (hr : ‖r‖ ≤ C) :
    ‖r + p * x + q * star y‖ ^ 2 ≤
      3 * (C ^ 2 + (‖p‖ ^ 2 * ‖x‖ ^ 2 + ‖q‖ ^ 2 * ‖y‖ ^ 2)) := by
  have h1 := (norm_add_le (r + p * x) (q * star y)).trans
    (add_le_add ((norm_add_le r (p * x)).trans (add_le_add hr le_rfl)) le_rfl)
  rw [norm_mul, norm_mul, norm_star] at h1
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  nlinarith only [sq_nonneg (C - ‖p‖ * ‖x‖), sq_nonneg (C - ‖q‖ * ‖y‖),
    sq_nonneg (‖p‖ * ‖x‖ - ‖q‖ * ‖y‖)]

theorem continuous_f_x (G : ℂ → ℂ) (K : ℕ) (g : ℕ → ℝ) (z : ℂ) :
    Continuous (fun x => f G K g x z) := by
  have hc : Continuous (fun x : X K => F G K x z) := by
    unfold F
    fun_prop
  have hg : Continuous (fun x : X K => xg K x g) := by
    unfold xg arg
    fun_prop
  exact hc.comp hg

theorem f_moment {G : ℂ → ℂ} {K : ℕ} {C : ℝ} (hk : 3 ≤ K)
    (g : ℕ → ℝ) (z : ℂ) (ht : |(theta G z).im - h K * z.im| ≤ 1)
    (hr : ‖rr K z‖ ≤ C) :
    Integrable (fun x => ‖f G K g x z‖ ^ 2) (μ K) ∧
    (∫ x, ‖f G K g x z‖ ^ 2 ∂μ K) ≤
      3 * (C ^ 2 + 4 * Real.exp 2) * h K * Real.exp (2 * h K * |z.im|) := by
  have hh : 1 ≤ h K := by
    have hk' : (3 : ℝ) ≤ K := by exact_mod_cast hk
    exact (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < K)).mpr
      (Real.exp_one_lt_three.le.trans hk')
  have hk' : 2 ≤ K := by omega
  obtain ⟨hi, hm⟩ := positiveSum_xg_moment hk' g z
  obtain ⟨hj, hn⟩ := positiveSum_xg_moment hk' g (conj z)
  let p := Complex.exp (Complex.I * theta G z)
  let q := Complex.exp (-Complex.I * theta G z)
  let U := fun (w : ℂ) (x : X K) => ‖positiveSum K (Icc 1 K) (xg K x g) w‖ ^ 2
  let A := fun x => ‖p‖ ^ 2 * U z x
  let B := fun x => ‖q‖ ^ 2 * U (conj z) x
  have hiA : Integrable A (μ K) := hi.const_mul _
  have hiB : Integrable B (μ K) := hj.const_mul _
  have hA : (∫ x, A x ∂μ K) ≤ 2 * Real.exp 2 * h K * Real.exp (2 * h K * |z.im|) := by
    have hp : ‖p‖ = Real.exp (-(theta G z).im) := by simp [p, Complex.norm_exp]
    unfold A
    rw [integral_const_mul, hp]
    exact weighted_moment_le hh ht hm
  have hB : (∫ x, B x ∂μ K) ≤ 2 * Real.exp 2 * h K * Real.exp (2 * h K * |z.im|) := by
    have hq : ‖q‖ = Real.exp (-(-(theta G z).im)) := by simp [q, Complex.norm_exp]
    have ht' : |-(theta G z).im - h K * (conj z).im| ≤ 1 := by
      rw [Complex.conj_im, mul_neg, neg_sub_neg, abs_sub_comm]
      exact ht
    unfold B
    rw [integral_const_mul, hq]
    simpa only [Complex.conj_im, abs_neg] using weighted_moment_le hh ht' hn
  let D := fun x => 3 * (C ^ 2 + (A x + B x))
  have hiD : Integrable D (μ K) :=
    ((integrable_const (C ^ 2)).add (hiA.add hiB)).const_mul 3
  have hb (x : X K) : ‖f G K g x z‖ ^ 2 ≤ D x := by
    rw [f, F_eq_T]
    exact norm_three_sq_le _ _ _ _ _ hr
  have hiF : Integrable (fun x => ‖f G K g x z‖ ^ 2) (μ K) :=
    ((continuous_f_x G K g z).norm.pow 2).integrableOn_Icc
  refine ⟨hiF, (integral_mono hiF hiD hb).trans ?_⟩
  have hiAB : Integrable (fun x => A x + B x) (μ K) := hiA.add hiB
  unfold D
  rw [integral_const_mul, integral_add (integrable_const (C ^ 2)) hiAB,
    integral_const, probReal_univ, one_smul, integral_add hiA hiB]
  have hh0 : 0 ≤ h K := by linarith
  have he : 1 ≤ Real.exp (2 * h K * |z.im|) := Real.one_le_exp_iff.mpr (by positivity)
  have hc := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hh he) (sq_nonneg C)
  linarith only [hc, hA, hB]

end V16
end
