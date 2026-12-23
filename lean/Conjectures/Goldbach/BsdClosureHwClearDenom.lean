import Mathlib

theorem Conjectures.Goldbach.BsdClosureHwClearDenom : (by classical exact ∀ (x y : ℚ), ∃ (u : ℚˣ) (a b : ℤ), u ^ 4 * x = a ∧ u ^ 6 * y = b) := by
  classical
  intro x y
  refine ⟨Units.mk0 (x.den * (y.den : ℚ)) (by positivity),
    x.den ^ 3 * y.den ^ 4 * x.num, x.den ^ 6 * y.den ^ 5 * y.num, ?_, ?_⟩
  all_goals
    rw [Units.val_mk0]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
