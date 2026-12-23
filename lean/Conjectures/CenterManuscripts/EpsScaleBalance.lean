import Mathlib

theorem Conjectures.CenterManuscripts.EpsScaleBalance : (by
  classical
  exact ∀ U : ℝ, 1 ≤ U → (U ^ ((3:ℝ)/5)) * U ^ ((-5:ℝ)/8) = U ^ ((-1:ℝ)/40) ∧ U^4 * (U ^ ((3:ℝ)/5)) ^ (-7 : ℤ) = U ^ ((-1:ℝ)/5)) := by
  intro U hU
  have hp : 0 < U := lt_of_lt_of_le zero_lt_one hU
  constructor
  · rw [← Real.rpow_add hp]
    norm_num
  · rw [← Real.rpow_natCast U 4, ← Real.rpow_mul_intCast hp.le ((3 : ℝ) / 5) (-7),
      ← Real.rpow_add hp]
    norm_num
