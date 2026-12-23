import Mathlib

theorem Conjectures.CenterManuscripts.BaysCoordinateRecovery : (by
  classical
  exact ∀ z w v m B : ℤ, 0 < m → z = m*w+v → 0 ≤ v → v < m → |w| ≤ B → |z| < m*(B+1)) := by
  intro z w v m B hm hz hv hvm hw
  rw [hz]
  calc
    |m * w + v| ≤ |m * w| + |v| := abs_add_le _ _
    _ = m * |w| + v := by rw [abs_mul, abs_of_pos hm, abs_of_nonneg hv]
    _ < m * B + m := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hw hm.le) hvm
    _ = m * (B + 1) := by rw [mul_add, mul_one]
