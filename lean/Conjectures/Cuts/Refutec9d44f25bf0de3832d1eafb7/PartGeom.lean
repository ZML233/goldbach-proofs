import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private lemma ph_sub_one_lower (u : ℝ) :
    4 * |u - round u| ≤ ‖ph u - 1‖ := by
  have hangle : |(u - round u) * Real.pi| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc
      _ ≤ 1 / 2 * Real.pi :=
        mul_le_mul_of_nonneg_right (abs_sub_round u) Real.pi_pos.le
      _ = _ := by ring
  have hsin := Real.mul_abs_le_abs_sin hangle
  rw [abs_mul, abs_of_pos Real.pi_pos, sub_mul, Real.sin_sub_int_mul_pi,
    abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at hsin
  rw [ph, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 2 * Real.pi * u / 2 = u * Real.pi by ring]
  calc
    4 * |u - round u| = 2 * (2 / Real.pi * (|u - round u| * Real.pi)) := by
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsin zero_le_two

private lemma ph_geom_bound (u : ℝ) (n : ℕ) :
    ‖∑ j ∈ range n, ph u ^ j‖ * ‖ph u - 1‖ ≤ 2 := by
  have hunit : ‖ph u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [← norm_mul, geom_sum_mul]
  calc
    _ ≤ ‖ph u ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hunit, one_pow, norm_one, one_add_one_eq_two]

set_option maxRecDepth 4096 in
theorem geom {Y H J : ℕ} (s : Hsmall Y H J) {t : ℝ} {k : ℕ} (hk : ¬ hit Y J t k) :
 ‖∑ j ∈ range (4*J+1), ph (k*(j*t))‖ ≤ 10 * (J:ℝ) / (Y:ℝ)^224 := by
  have hY : 0 < Y := lt_of_lt_of_le (by decide : 0 < (10 : ℕ)^10) s.1
  have hJ : 0 < J := lt_of_lt_of_le (pow_pos hY 3201) s.2.2.2.1
  unfold hit at hk
  have hfar := not_le.mp (not_exists.mp hk (round ((k : ℝ) * t)))
  have hden : (Y : ℝ)^224 ≤ ‖ph (k * t) - 1‖ * J := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < J)).mp
    exact hfar.le.trans ((le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 4)).trans
      (ph_sub_one_lower _))
  have hpow (j : ℕ) : ph (k * (j * t)) = ph (k * t) ^ j := by
    unfold ph
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp_rw [hpow]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (Y : ℝ)^224)).mpr
  calc
    _ ≤ ‖∑ j ∈ range (4*J+1), ph (k*t) ^ j‖ * (‖ph (k*t) - 1‖ * J) :=
      mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    _ ≤ 2 * (J : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ph_geom_bound _ _) (Nat.cast_nonneg J)
    _ ≤ 10 * (J : ℝ) := by
      gcongr
      norm_num

end Mx
