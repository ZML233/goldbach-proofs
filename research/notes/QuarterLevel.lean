import QuarterFifth
namespace QuarterFifth

/-- A bound on the majorant obtained by adding individual square-root errors.
    This is not a lower bound on the actual, signed remainder. -/
theorem sum_majorant {x σ : ℝ} (hx : 1 ≤ x) (hs : 1/2 ≤ σ) :
    x ≤ x^σ * Real.sqrt x := by
  have hp : 0 < x := by linarith
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]
  exact (Real.rpow_one x).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith))

/-- With the same fifth-root cutoff and s/5 below the available level,
    the normalized coefficient cannot exceed the endpoint value. -/
theorem level_ceiling {s σ : ℝ} (hs : 2 < s) (hd : s/5 ≤ σ) (hl : σ ≤ 1/2) :
    2 * explicitConstant s ≤ 4 * Real.log (3/2) := by
  have hb : s ≤ 5/2 := by linarith
  have hp : 0 < s - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (s-1)/(3/2) by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num)
  have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 5/2 - s by linarith)
  have hsp : 0 < s := by linarith
  unfold explicitConstant
  field_simp
  linarith

end QuarterFifth
#print axioms QuarterFifth.level_ceiling
#print axioms QuarterFifth.sum_majorant
