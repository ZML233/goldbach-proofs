import Conjectures.Erdos.P114.M0703
noncomputable section
namespace EHP
theorem shortArcCutoff_of_parameter_bound (n : ℕ) (hn : 2 ≤ n) (D L t : ℝ)
    (hD : 0 ≤ D) (hsmall : 2 * D ≤ 32 / 625)
    (hchord : D * (1 + (1 / 72 : ℝ)^2) ≤ 2 * t) (ht : t ≤ 1 / 1000)
    (herr : 64 * (n : ℝ)^2 * t +
      8 * (n : ℝ) * Real.sqrt n * t^(1 - (n : ℝ)⁻¹) ≤ L) :
    ShortArcCutoff n D L := by
  refine ⟨hsmall, ?_⟩
  intro τ hτ hangle hdiam
  have hsq := pow_le_pow_left₀ hτ.le hangle 2
  have hτt : τ ≤ t := by
    have h := (div_le_iff₀ (by positivity : 0 < 1 + τ^2)).mp hdiam
    linarith only [h, hchord, mul_le_mul_of_nonneg_left hsq hD]
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have he : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hn').le
  exact ⟨hτt.trans ht, (add_le_add
    (mul_le_mul_of_nonneg_left hτt (by positivity))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le hτt he) (by positivity))).trans herr⟩
theorem ten_short_arc_cutoff : ShortArcCutoff 10 (1/4401) (4/5) := by
  apply shortArcCutoff_of_parameter_bound 10 (by decide) (1/4401) (4/5) (1/8800)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : ((1 / 8800 : ℝ)^(9 / 10 : ℝ))^10 = (1 / 8800 : ℝ)^9 := by
    rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1 / 8800)]
    norm_num [Real.rpow_natCast]
  have hr : (1 / 8800 : ℝ)^(9 / 10 : ℝ) ≤ 141 / 500000 := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by norm_num)
    rw [hp]
    norm_num
  have hs : Real.sqrt 10 ≤ (19 / 6 : ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10), Real.sqrt_nonneg 10]
  have hh := mul_le_mul hs hr (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  norm_num only [Nat.cast_ofNat, show 1 - (10:ℝ)⁻¹ = 9 / 10 by norm_num]
  linarith only [hh]
end EHP
