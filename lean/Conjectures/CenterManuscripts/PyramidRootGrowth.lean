import Mathlib

theorem Conjectures.CenterManuscripts.PyramidRootGrowth : (by
  classical
  exact ∀ A : ℕ → ℝ, Filter.Tendsto (fun n : ℕ => A n / ((n:ℝ)/(Real.exp 1*Real.log n))) Filter.atTop (nhds 1) → Filter.Tendsto A Filter.atTop Filter.atTop) := by
  intro A ha
  have hl : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ) / (n:ℝ)) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop.mpr ?_
  intro b
  have hsmall := hl.const_mul (b * Real.exp 1)
  rw [mul_zero] at hsmall
  filter_upwards [ha.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    Filter.eventually_gt_atTop (1:ℕ)] with n h1 h2 hn
  have hlog := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have hpos : 0 < Real.exp 1 * Real.log n / (n:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hpos
  change 1 / 2 < A n / ((n:ℝ)/(Real.exp 1*Real.log n)) at h1
  rw [div_div_eq_mul_div] at h1
  calc
    b * (Real.exp 1 * Real.log n / (n:ℝ)) = b * Real.exp 1 * (Real.log n / (n:ℝ)) := by ring
    _ ≤ 1/2 := h2.le
    _ ≤ A n * (Real.exp 1 * Real.log n / (n:ℝ)) := by rw [← mul_div_assoc]; exact h1.le
