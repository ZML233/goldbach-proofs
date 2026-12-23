import Mathlib

theorem Conjectures.CenterManuscripts.PeriodLegendreValue :
    (by
  classical
  exact ∀ t : ℚ, (t = -1 ∨ t = 1/2 ∨ t = 2) →
    t^2*(1-t)^2 ≠ 0 ∧ 256*(1-t+t^2)^3/(t^2*(1-t)^2) = 1728) := by
  classical
  intro t ht
  rcases ht with rfl | rfl | rfl <;> norm_num
