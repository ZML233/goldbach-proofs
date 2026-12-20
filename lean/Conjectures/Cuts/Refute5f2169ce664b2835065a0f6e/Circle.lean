import Mathlib

namespace Winding
open Real
noncomputable section

def e (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
def twist (ω : ℝ) (k : ℕ) := e (ω*log k)

lemma e_norm (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
lemma e_add (u v : ℝ) : e (u+v) = e u * e v := by
  unfold e
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

lemma e_turn (t : ℝ) (i : ℤ) : e (t+2*π*i) = e t := by
  rw [e_add]
  have h : e (2*π*i) = 1 := by
    unfold e
    convert Complex.exp_int_mul_two_pi_mul_I i using 2
    push_cast
    ring
  rw [h,mul_one]

lemma e_pi (t : ℝ) : e (t+π) = -e t := by
  rw [e_add,show e π = -1 by unfold e; rw [mul_comm,Complex.exp_pi_mul_I]]
  ring

lemma twist_mul (ω : ℝ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    twist ω (m*n) = twist ω m * twist ω n := by
  unfold twist
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_add,e_add]

lemma polar (z : ℂ) : (‖z‖:ℂ) * e (Complex.arg z) = z := by
  unfold e
  rw [mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]

lemma e_arg (t : ℝ) : e (Complex.arg (e t)) = e t := by
  have h := polar (e t)
  rwa [e_norm,Complex.ofReal_one,one_mul] at h

lemma chord (t u : ℝ) : ‖e t-e u‖ = ‖e (t-u)-1‖ := by
  have he : e t-e u = (e (t-u)-1)*e u := by
    rw [sub_mul,one_mul,← e_add,sub_add_cancel]
  rw [he,norm_mul,e_norm,mul_one]

lemma chord_sin (t : ℝ) : ‖e t-1‖ = 2*|sin (t/2)| := by
  unfold e
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma chord_le (t : ℝ) : ‖e t-1‖ ≤ |t| := by
  rw [chord_sin]
  have h := Real.abs_sin_le_abs (x := t/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

lemma e_lip (t u : ℝ) : ‖e t-e u‖ ≤ |t-u| := (chord t u).le.trans (chord_le _)

lemma chord_ge {t : ℝ} (ht : |t| ≤ π) : |t| ≤ 2 * ‖e t-1‖ := by
  rw [chord_sin]
  have hh : |t/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have ha : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  have h := (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (Real.mul_abs_le_abs_sin hh)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

lemma arg_chord (t u : ℝ) : |Complex.arg (e (t-u))| ≤ 2*‖e t-e u‖ := by
  have h := chord_ge (Complex.abs_arg_le_pi (e (t-u)))
  rwa [e_arg,← chord] at h

lemma chord_arg (t u : ℝ) : ‖e t-e u‖ ≤ |Complex.arg (e (t-u))| := by
  have h := chord_le (Complex.arg (e (t-u)))
  rwa [e_arg,← chord] at h

lemma chord_cap (u v : ℝ) : ‖e u-e v‖ ≤ 2 := by
  simpa only [e_norm,one_add_one_eq_two] using norm_sub_le (e u) (e v)

lemma tri (z w v : ℂ) : ‖z-v‖ ≤ ‖z-w‖ + ‖w-v‖ := by
  simpa only [dist_eq_norm] using dist_triangle z w v

lemma polar_loss (z : ℂ) (t : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ‖z‖ * ‖e (Complex.arg z) - e t‖ ≤ 2 * ‖z - (m:ℂ) * e t‖ := by
  have he : ‖z‖ * ‖e (Complex.arg z) - e t‖ = ‖z - (‖z‖:ℂ)*e t‖ := by
    calc
      _ = ‖(‖z‖:ℂ) * (e (Complex.arg z) - e t)‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
      _ = _ := by rw [mul_sub,polar]
  have h := abs_norm_sub_norm_le z ((m:ℂ)*e t)
  rw [norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm] at h
  rw [he]
  apply (tri z ((m:ℂ)*e t) _).trans
  rw [← sub_mul, norm_mul,e_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm]
  linarith

end
end Winding
