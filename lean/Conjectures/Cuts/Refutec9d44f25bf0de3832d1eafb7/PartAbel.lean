import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private lemma abel_ph_add (x y : ℝ) : ph (x + y) = ph x * ph y := by
  unfold ph
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma abel_norm_ph (x : ℝ) : ‖ph x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma abel_ph_step (m : ℕ) (δ : ℝ) :
    ‖ph ((m : ℝ) * δ) - ph (((m + 1 : ℕ) : ℝ) * δ)‖ ≤ 8 * |δ| := by
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, abel_ph_add, norm_sub_rev,
    ← mul_sub_one, norm_mul, abel_norm_ph, one_mul]
  calc
    ‖ph δ - 1‖ ≤ ‖2 * Real.pi * δ‖ := by
      unfold ph
      rw [mul_comm _ Complex.I]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |δ| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ 8 * |δ| :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

private lemma abel_error_step {A m : ℕ} (ham : A ≤ m) (w : ℕ → ℝ) (r δ : ℝ) :
    series (Ioc A (m+1)) w (r+δ) - series (Ioc A (m+1)) w r * ph ((m+1 : ℕ) * δ) =
      (series (Ioc A m) w (r+δ) - series (Ioc A m) w r * ph (m * δ)) +
        series (Ioc A m) w r * (ph (m * δ) - ph ((m+1 : ℕ) * δ)) := by
  unfold series
  rw [sum_Ioc_succ_top ham, sum_Ioc_succ_top ham, mul_add _ r δ, abel_ph_add]
  ring

private lemma abel_error (A : ℕ) (w : ℕ → ℝ) (r δ B : ℝ) (hB : 0 ≤ B)
    (hh : ∀ m ∈ Icc A (4*A), ‖series (Ioc A m) w r‖ ≤ B)
    (m : ℕ) (ham : A ≤ m) (hm : m ≤ 4*A) :
    ‖series (Ioc A m) w (r+δ) - series (Ioc A m) w r * ph (m * δ)‖ ≤
      (m : ℝ) * (B * (8 * |δ|)) := by
  induction m, ham using Nat.le_induction with
  | base =>
    simp only [Ioc_self, series, sum_empty, zero_mul, sub_zero, norm_zero]
    positivity
  | succ m ham ih =>
    have hm' := (Nat.le_succ m).trans hm
    rw [abel_error_step ham]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hstep := mul_le_mul (hh m (mem_Icc.mpr ⟨ham, hm'⟩))
      (abel_ph_step m δ) (norm_nonneg _) hB
    refine (add_le_add (ih hm') hstep).trans ?_
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, le_refl]

theorem abel (A p d : ℕ) (c : ℤ) (t : ℝ) (hd : 0 < d) (hh : ∀ M ∈ Icc A (4*A), ‖series (Ioc A M) (atom p) (c/(d:ℝ))‖ ≤ 2*(d:ℝ)) :
 ‖series (Ioc A (4*A)) (atom p) t‖ ≤ 2*(d:ℝ) + 100 * (A:ℝ) * |d*t - c| := by
  let r : ℝ := c / (d : ℝ)
  let δ := t - r
  let z := series (Ioc A (4*A)) (atom p) r * ph ((4*A : ℕ) * δ)
  have ha : A ≤ 4*A := by omega
  have hz : ‖z‖ ≤ 2 * (d : ℝ) := by
    unfold z
    rw [norm_mul, abel_norm_ph, mul_one]
    exact hh _ (mem_Icc.mpr ⟨ha, le_rfl⟩)
  have herr := abel_error A (atom p) r δ (2 * d) (by positivity) hh (4*A) ha le_rfl
  rw [show r + δ = t from add_sub_cancel _ _] at herr
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hδ : (d : ℝ) * |δ| = |d*t - c| := by
    conv_lhs => rw [← abs_of_pos hd', ← abs_mul]
    unfold δ r
    rw [mul_sub, mul_div_cancel₀ _ hd'.ne']
  calc
    ‖series (Ioc A (4*A)) (atom p) t‖ ≤ ‖series (Ioc A (4*A)) (atom p) t - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (series (Ioc A (4*A)) (atom p) t - z) z
    _ ≤ ((4*A : ℕ) : ℝ) * (2 * d * (8 * |δ|)) + 2 * d := add_le_add herr hz
    _ = 2 * d + 64 * (A : ℝ) * |d*t - c| := by
      rw [← hδ, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      gcongr
      norm_num

end Mx
