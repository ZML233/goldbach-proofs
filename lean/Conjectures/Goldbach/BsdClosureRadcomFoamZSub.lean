import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomFoamZSub : (
by classical exact ∀ {k s t : ℝ}, 0 < 1 + k * s → 0 < 1 + k * t → t / (1 + k * t) - s / (1 + k * s) = (t - s) / ((1 + k * s) * (1 + k * t))) := by
  intro k s t h1 h2
  have h1n : 1 + k * s ≠ 0 := ne_of_gt h1
  have h2n : 1 + t * k ≠ 0 := by nlinarith
  field_simp [h1n, h2n]
  ring
