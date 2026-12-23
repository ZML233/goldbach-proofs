import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomApproxOneSubZero : (by classical exact ∀ {R : Type*} [Ring R] {a b : R}, (1 - a) * b = 0 ↔ a * b = b) := by
  intro R _ a b
  rw [sub_mul, one_mul, sub_eq_zero, eq_comm]
