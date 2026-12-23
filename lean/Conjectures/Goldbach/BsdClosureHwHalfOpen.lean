import Mathlib

theorem Conjectures.Goldbach.BsdClosureHwHalfOpen : (by classical exact ∀ c : ℝ, IsOpen {s : ℂ | c < s.re}) := by
  intro c
  exact isOpen_lt continuous_const Complex.continuous_re
