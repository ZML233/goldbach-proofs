import Mathlib

theorem Conjectures.Goldbach.BsdClosureHwHalfConvex : (by classical exact ∀ c : ℝ, Convex ℝ {s : ℂ | c < s.re}) := by
  intro c
  exact convex_halfSpace_re_gt c
