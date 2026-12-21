import Mathlib

theorem Conjectures.Bsd.SplitShortJFormula : (by classical exact ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsShortNF], W.j = 6912 * W.a₄ ^ 3 / (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by
  intros
  rw [WeierstrassCurve.j_of_isShortNF] <;> ring
