import Mathlib

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatBasic -/
section
noncomputable section
namespace ChenLoghat
open Real
def a : ℝ := log 3 / 2
def xi : ℝ := √3 / 4
def scale : ℝ := a / (24 * √xi * (exp (a/2) + exp (-(a/2)) - 2))
def hat (x : ℝ) : ℝ := max 0 (1 - |x|/a)
def shape (x : ℝ) : ℝ := scale / √x * hat (log x - log xi)
def weight (N p : ℕ) : ℝ := log p * shape ((p:ℝ)/N)
lemma a_pos : 0 < a := half_pos (Real.log_pos (by norm_num))
lemma a_lt_log_two : a < log 2 := by
  have he := Real.log_lt_log (show (0:ℝ) < 3 by norm_num) (show (3:ℝ) < 2^2 by norm_num)
  rw [Real.log_pow] at he
  norm_num at he
  unfold a
  linarith
lemma a_lt : a < 1 := a_lt_log_two.trans (by linarith only [Real.log_two_lt_d9])
lemma xi_pos : 0 < xi := by unfold xi; positivity
lemma scale_pos : 0 < scale := by
  have he := Real.one_lt_exp_iff.mpr (half_pos a_pos)
  have hu : 0 < exp (a/2) + exp (-(a/2)) - 2 := by
    rw [exp_neg, ← one_div]
    field_simp
    nlinarith only [sq_pos_of_pos (sub_pos.mpr he)]
  have := xi_pos
  exact div_pos a_pos (by positivity)
@[simp] lemma hat_zero : hat 0 = 1 := by simp [hat]
lemma hat_nonneg (x : ℝ) : 0 ≤ hat x := le_max_left _ _
lemma hat_le_one (x : ℝ) : hat x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) a_pos.le))
lemma hat_eq_zero {x : ℝ} (hx : a ≤ |x|) : hat x = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div a_pos).mpr hx))
lemma hat_pos_iff (x : ℝ) : 0 < hat x ↔ |x| < a := by
  rw [hat, lt_max_iff, lt_self_iff_false, false_or, sub_pos, div_lt_one a_pos]
lemma hat_continuous : Continuous hat := by unfold hat; fun_prop
lemma hat_pos_of_ne {x : ℝ} (hx : hat x ≠ 0) : |x| < a :=
  (hat_pos_iff x).mp (lt_of_le_of_ne (hat_nonneg _) (Ne.symm hx))
lemma shape_nonneg (x : ℝ) : 0 ≤ shape x :=
  mul_nonneg (div_nonneg scale_pos.le (sqrt_nonneg _)) (hat_nonneg _)
lemma weight_nonneg (N p : ℕ) : 0 ≤ weight N p :=
  mul_nonneg (log_natCast_nonneg p) (shape_nonneg _)
lemma log_xi : log xi = a - log 4 := by
  unfold xi a
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt (by norm_num)]
lemma shape_support {x : ℝ} (hx : shape x ≠ 0) : 1/4 < x ∧ x < 3/4 := by
  have h0 : 0 < x := by
    by_contra! hf
    exact hx (by simp [shape,Real.sqrt_eq_zero_of_nonpos hf])
  have ht : |log x - log xi| < a :=
    hat_pos_of_ne (fun hh => hx (by simp [shape, hh]))
  rw [log_xi, abs_lt] at ht
  rw [← log_lt_log_iff (by norm_num) h0, ← log_lt_log_iff h0 (by norm_num)]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
    Real.log_div (by norm_num) (by norm_num)]
  unfold a at *
  constructor <;> linarith
lemma weight_support {N p : ℕ} (h : weight N p ≠ 0) : N < 4*p ∧ 4*p < 3*N := by
  have hp : shape ((p:ℝ)/N) ≠ 0 := fun ht => h (by simp [weight,ht])
  have hn : 0 < (N:ℝ) := by
    have hv : N ≠ 0 := fun hz => hp (by simp [shape,hz])
    positivity
  have hg := shape_support hp
  rw [lt_div_iff₀ hn,div_lt_iff₀ hn] at hg
  constructor
  · exact_mod_cast (show (N:ℝ) < 4*p by linarith)
  · exact_mod_cast (show (4:ℝ)*p < 3*N by linarith)
lemma xi_bounds : 0.43301 ≤ xi ∧ xi ≤ 0.43302 := by
  unfold xi
  rw [le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num),
    le_sqrt (by norm_num) (by norm_num),sqrt_le_left (by norm_num)]
  norm_num
lemma exp_a : exp a = √3 := by
  have ep : 0 < exp a := exp_pos _
  have eq : (exp a)^2 = 3 := by
    rw [sq, ← Real.exp_add, show a + a = log 3 by unfold a; ring, exp_log (by norm_num)]
  rw [← eq, Real.sqrt_sq ep.le]
lemma exp_half_a : exp (a/2) = 2*√xi := by
  have he : (exp (a/2))^2 = √3 := by
    rw [sq, ← exp_add, add_halves, exp_a]
  have hp : 0 < 2*√xi := by have := xi_pos; positivity
  apply (sq_eq_sq₀ (exp_pos _).le hp.le).mp
  rw [he,mul_pow,sq_sqrt xi_pos.le,xi]
  ring
lemma scale_eq : scale = a / (12*(2*√xi-1)^2) := by
  rw [scale,exp_neg,exp_half_a]
  congr 1
  have hp : 0 < √xi := by have := xi_pos; positivity
  field_simp
  ring
lemma xi_sqrt_bounds : 0.658037 ≤ √xi ∧ √xi ≤ 0.658038 := by
  rw [le_sqrt (by norm_num) xi_pos.le,sqrt_le_left (by norm_num)]
  unfold xi
  rw [le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num),
    le_sqrt (by norm_num) (by norm_num),sqrt_le_left (by norm_num)]
  norm_num
lemma ratio_le : scale / a ≤ 0.8342 := by
  have hf : 0 < 2*√xi-1 := by linarith only [xi_sqrt_bounds.1]
  rw [scale_eq,div_right_comm,div_self a_pos.ne',div_le_iff₀ (by positivity)]
  nlinarith only [xi_sqrt_bounds.1, sq_nonneg (√xi-0.658037)]
end ChenLoghat
end
end
