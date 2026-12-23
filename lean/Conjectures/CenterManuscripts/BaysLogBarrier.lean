import Mathlib

theorem Conjectures.CenterManuscripts.BaysLogBarrier : (by
  classical
  exact ∀ C : ℝ, ∃ B : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ C * Real.log (2+x) → x ≤ B) := by
  intro C
  refine ⟨2 + 4 * |C|^2, ?_⟩
  intro x hx h
  have ht : 0 < 2 + x := by linarith
  have hlog : Real.log (2+x) ≤ 2 * Real.sqrt (2+x) := by
    linarith only [Real.log_sqrt ht.le,
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)]
  have hnonneg : 0 ≤ Real.log (2+x) := Real.log_nonneg (by linarith)
  have hbound := h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hnonneg).trans
    (mul_le_mul_of_nonneg_left hlog (abs_nonneg C)))
  nlinarith only [hbound, Real.sq_sqrt ht.le, sq_nonneg (Real.sqrt (2+x) - 2*|C|)]
