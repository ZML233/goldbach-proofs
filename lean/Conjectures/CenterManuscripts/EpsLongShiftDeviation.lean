import Mathlib

theorem Conjectures.CenterManuscripts.EpsLongShiftDeviation : (by
  classical
  exact ∀ x y U h : ℝ, x-y=h → h/2 ≤ |x-U| ∨ h/2 ≤ |y-U|) := by
  intro x y U h hh
  by_cases hnonpos : h ≤ 0
  · left
    have hx := abs_nonneg (x - U)
    linarith
  · have hpos : 0 < h := lt_of_not_ge hnonpos
    by_contra hnot
    push_neg at hnot
    have hnearx : |x - U| < h / 2 := hnot.1
    have hnearly : |y - U| < h / 2 := hnot.2
    have htri : |x - y| ≤ |x - U| + |y - U| := by
      have haux := abs_add_le (x - U) (U - y)
      have heq : (x - U) + (U - y) = x - y := by ring
      rw [heq] at haux
      simpa [abs_sub_comm U y] using haux
    have hxy : |x - y| = h := by rw [hh, abs_of_pos hpos]
    linarith
