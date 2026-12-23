import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open Filter Finset
open Real (log exp)

private theorem big_log_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem big_D_top : Tendsto D atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp big_log_top)))

private theorem big_log_bound {n y : ℕ} (hn : 0 ≤ log n) (hy : D n ≤ y)
    (hy2 : 2 ≤ y) (hly : 2 ≤ log y) : log n ≤ (log y)^8 := by
  have hD : exp (√(√(log n))) ≤ (y:ℝ)^2 := by
    have hi : (D n:ℝ) ≤ y := by exact_mod_cast hy
    have he : (2:ℝ) ≤ y := by exact_mod_cast hy2
    refine (Nat.lt_floor_add_one _).le.trans ?_
    change (D n:ℝ) + 1 ≤ (y:ℝ)^2
    nlinarith only [hi, he]
  have hl := Real.log_le_log (Real.exp_pos _) hD
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl
  have hsq : √(√(log n)) ≤ (log y)^2 := by nlinarith only [hl, hly]
  calc
    _ = (√(√(log n)))^4 := by
      rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hn]
    _ ≤ ((log y)^2)^4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq _
    _ = _ := by rw [← pow_mul]

private theorem big_uniform (hm : Strong M) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, D n ≤ y → |M y| ≤ (y:ℝ) / (log n)^k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hm (8*k)).and ((eventually_ge_atTop 2).and (big_log_top.eventually (eventually_ge_atTop 2))))
  filter_upwards [big_D_top.eventually (eventually_ge_atTop N),
    big_log_top.eventually (eventually_gt_atTop 0)] with n hd hn
  intro y hy
  obtain ⟨h, hy2, hly⟩ := hN y (hd.trans hy)
  apply h.trans
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hn k)
  rw [pow_mul]
  exact pow_le_pow_left₀ hn.le (big_log_bound hn.le hy hy2 hly) _

private theorem big_term {n k m : ℕ} (hd : 0 < D n) (hn : 0 ≤ log n)
    (hu : ∀ y : ℕ, D n ≤ y → |M y| ≤ (y:ℝ) / (log n)^k)
    (hm : m ∈ Icc 1 (n / D n)) :
    |lam m * (M (n/m) - M (D n))| ≤ 2 * (n:ℝ) / (log n)^k * (m:ℝ)⁻¹ := by
  obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
  have hdiv : D n ≤ n/m := by
    apply (Nat.le_div_iff_mul_le hm1).mpr
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp hm2
  have hB (y : ℕ) (hy : D n ≤ y) (hl : y ≤ n/m) :
      |M y| ≤ (n:ℝ) / m / (log n)^k := by
    apply (hu y hy).trans
    exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr hl).trans Nat.cast_div_le) (pow_nonneg hn k)
  rw [abs_mul, lam_abs, one_mul]
  calc
    _ ≤ |M (n/m)| + |M (D n)| := abs_sub _ _
    _ ≤ (n:ℝ) / m / (log n)^k + (n:ℝ) / m / (log n)^k :=
      (add_le_add (hB _ hdiv le_rfl) (hB _ le_rfl hdiv))
    _ = _ := by simp only [div_eq_mul_inv]; ring

private theorem big_harmonic (n : ℕ) :
    (∑ m ∈ Icc 1 (n / D n), (m:ℝ)⁻¹) ≤ 1 + log n := by
  calc
    _ ≤ ∑ m ∈ Icc 1 n, (m:ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
      · intro i _ _; positivity
    _ = (harmonic n:ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log n

theorem bound_part2 (hm : Strong M) : Strong part2 := by
  intro k
  filter_upwards [big_uniform hm (k+2), big_D_top.eventually (eventually_gt_atTop 0),
    big_log_top.eventually (eventually_ge_atTop 4)] with n hu hd hn
  change 4 ≤ log n at hn
  have hpos : 0 < log n := by linarith
  unfold part2
  calc
    _ ≤ ∑ m ∈ Icc 1 (n / D n), 2 * (n:ℝ) / (log n)^(k+2) * (m:ℝ)⁻¹ :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m h => big_term hd hpos.le hu h)
    _ ≤ 2 * (n:ℝ) / (log n)^(k+2) * (1 + log n) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (big_harmonic n) (by positivity)
    _ = (n:ℝ) / (log n)^(k+2) * (2 * (1 + log n)) := by ring
    _ ≤ (n:ℝ) / (log n)^(k+2) * (log n)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hn]
    _ = _ := by rw [pow_add]; field_simp

end Band
end
