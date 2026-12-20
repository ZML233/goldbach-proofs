import Conjectures.Erdos.P334.MassBands

/- The threshold for the divisor pool uses only fixed positive gaps
   between the exponents. The bands and their finite estimates are in MassBands. -/
noncomputable section
open Filter
open scoped Classical

namespace PD334

private lemma mass_eventually_scale (C a b : ℝ) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C, eventually_gt_atTop 0] with N hC hN
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc
    _ ≤ (N : ℝ) ^ (b - a) * (N : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [← Real.rpow_add hn, sub_add_cancel]

private lemma mass_eventually_log_sq (a : ℝ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 16 * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ a := by
  have ht := ((isLittleO_log_rpow_rpow_atTop 2 ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (show (0 : ℝ) < 1 / 16 by norm_num)
  filter_upwards [ht] with N h
  change ‖Real.log (N : ℝ) ^ (2 : ℝ)‖ ≤ 1 / 16 * ‖(N : ℝ) ^ a‖ at h
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) a)] at h
  linarith only [h]

private lemma mass_exponent_gap {h : ℕ} (hh : 2 ≤ h) :
    1 / (h : ℝ) * ((h - 1 : ℕ) : ℝ) < 1 - 9 * (1 / (10 * (h : ℝ))) := by
  have hpos : 0 < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  field_simp
  linarith

private lemma mass_endpoint {h N : ℕ} (hh : 2 ≤ h) :
    (N : ℝ) ≤ ((N : ℝ) ^ (1 / (h : ℝ))) ^ (h - 1) * (N : ℝ) ^ (1 / (h : ℝ)) := by
  have hpos : 0 < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : 1 / (h : ℝ) * h = 1 := one_div_mul_cancel hpos.ne'
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg N), he, Real.rpow_one]

/-- Harmonic mass of the admissible divisors for every sufficiently large target. -/
theorem eventually_pool_mass_lower {h : ℕ} {ε : ℝ} (hh : 2 ≤ h) (hε : 2 / (h : ℝ) < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((8 * Real.log (N : ℝ)) ^ (h - 1))⁻¹ ≤
        mass (pool N ⌊(N : ℝ) ^ ε⌋₊ ((N : ℝ) ^ (1 / (h : ℝ)))
          ((N : ℝ) ^ (1 - 9 * (1 / (10 * (h : ℝ)))))) := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hpos : 0 < (h : ℝ) := by linarith
  have ha : 0 < 1 / (h : ℝ) := by positivity
  have ha1 : 1 / (h : ℝ) < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  have hae : 1 / (h : ℝ) < ε :=
    lt_trans (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hpos) hε
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (h : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually_ge_atTop ((10 : ℝ) ^ 16),
    mass_eventually_log_sq _ ha,
    mass_eventually_scale ((4 : ℝ) ^ (h - 1)) _ _ ha1,
    mass_eventually_scale ((4 : ℝ) ^ (h - 1)) _ _ hae,
    mass_eventually_scale (((4 : ℝ) ^ (h - 1)) ^ (h - 1)) _ _ (mass_exponent_gap hh)]
    with N hN hbig hsize htop hy hprod
  rw [Real.rpow_one] at htop
  refine pool_mass_lower_of_bands hN (by omega) hbig hsize htop hy
    (mass_endpoint hh) ?_ ?_
  · rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    exact hprod
  · exact Real.rpow_le_self_of_one_le (by exact_mod_cast hN.le)
      (sub_le_self _ (by positivity))

end PD334
