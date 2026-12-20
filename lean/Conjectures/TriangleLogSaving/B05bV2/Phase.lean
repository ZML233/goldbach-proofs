import Mathlib

/-! Elementary estimates for finite exponential sums. -/

noncomputable section
namespace TLSJoin
open Real Finset

def wave (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

@[simp] theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal x

@[simp] theorem wave_re (x : ℝ) : (wave x).re = cos x := by
  rw [wave, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

@[simp] theorem wave_im (x : ℝ) : (wave x).im = sin x := by
  rw [wave, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem wave_neg (x : ℝ) : wave (-x) = star (wave x) := by
  apply Complex.ext <;> simp

@[simp] theorem wave_two_pi : wave (2*π) = 1 := by
  apply Complex.ext <;> simp

@[simp] theorem wave_period (t : ℝ) (k : ℕ) :
    wave (t + k * (2*π)) = wave t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, wave_add, ih, wave_two_pi, mul_one]

theorem continuous_wave : Continuous wave := by unfold wave; fun_prop

theorem norm_wave_sub_one_le (x : ℝ) : ‖wave x - 1‖ ≤ |x| := by
  rw [wave, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h : |sin (x/2)| ≤ |x/2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
  linarith

theorem wave_dist_le (x y : ℝ) : ‖wave x - wave y‖ ≤ |x-y| := by
  rw [show wave x - wave y = (wave (x-y) - 1) * wave y by
    rw [sub_mul, ← wave_add, sub_add_cancel, one_mul], norm_mul, norm_wave, mul_one]
  exact norm_wave_sub_one_le _

theorem chord {x d : ℝ} (hd : 0 ≤ d) (hx : d ≤ x) (hx' : x ≤ 2*π-d) :
    d/2 ≤ ‖1 - wave x‖ := by
  have hlo : 0 ≤ x / 2 := by linarith
  have hhi : x/2 ≤ π := by linarith
  have hsin (a : ℝ) (ha : d/2 ≤ a) (ha' : a ≤ π/2) : d/4 ≤ sin a := by
    refine le_trans ?_ (Real.mul_le_sin (by linarith : 0 ≤ a) ha')
    have hm : (1:ℝ)/2 ≤ 2 / π := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_four]
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ a by linarith)]
  rw [norm_sub_rev, wave, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi))]
  rcases le_total (x/2) (π/2) with h|h
  · linarith [hsin (x/2) (by linarith) h]
  · rw [← Real.sin_pi_sub (x/2)]
    linarith [hsin (π-x/2) (by linarith) (by linarith)]

theorem chord_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3*π/2) :
    x/6 ≤ ‖1 - wave x‖ := by
  have h := chord (d := x/3) (by linarith) (by linarith : x/3 ≤ x) (by linarith)
  linarith

theorem telescoping_bound (V h : ℕ → ℂ) (m : ℕ) (H D : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hv : ∀ i : ℕ, ‖V i‖ ≤ 1)
    (hh : ∀ i < m, ‖h i‖ ≤ H)
    (hd : ∀ i : ℕ, i + 1 < m → ‖h (i+1) - h i‖ ≤ D) :
    ‖∑ i ∈ range m, (V i - V (i+1)) * h i‖ ≤ 2 * H + m * D := by
  cases m with
  | zero => simp; linarith
  | succ n =>
    have hsum : (∑ i ∈ range (n+1), (V i - V (i+1)) * h i) =
        V 0 * h 0 - V (n+1) * h n + ∑ i ∈ range n, V (i+1) * (h (i+1) - h i) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ' (fun i => V i * h i),
        Finset.sum_range_succ (fun i => V (i+1) * h i)]
      ring
    have aux (i j : ℕ) (hj : j < n + 1) : ‖V i * h j‖ ≤ H := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans (hh j hj)
    have hb : ‖∑ i ∈ range n, V (i+1) * (h (i+1) - h i)‖ ≤ n * D := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range n, D := Finset.sum_le_sum fun i hi => by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hv (i+1))).trans
            (hd i (Nat.succ_lt_succ (mem_range.mp hi)))
        _ = _ := by simp
    rw [hsum, Nat.cast_succ]
    exact (norm_add_le _ _).trans (by
      linarith [norm_sub_le (V 0 * h 0) (V (n+1) * h n),
        aux 0 0 (by omega), aux (n+1) n (by omega)])

end TLSJoin
